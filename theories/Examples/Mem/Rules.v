(** * Rules for Mem, in its generated logics

    Mem's total-correctness logic is the corner [post_⊥ ⊆] of its bottom
    face: the core language over [option mstate] (faults) with ⊥ added
    for divergence. A triple [tc V P c Q] says that from every state in
    [P], [c] terminates, does not fault, and ends in [Q]. Its rules here
    are the generic rules for that corner ([Core.RulesBot]) at Mem's
    atoms and encoded constructs:

    - [tc_act]: an atom's weakest precondition;
    - [tc_seq], [tc_if], [tc_cons], [tc_skip]: structural rules;
    - [tc_while]: the generic well-founded variant rule, with an integer
      variant that stays nonnegative and decreases;
    - [tc_pointwise]: a triple holds when it holds from each state of
      its precondition;
    - [tc_call]: the procedure rule. A body's specification, proved once
      for every entry state, is reused at a call: the caller learns the
      callee's postcondition and that registers the body does not write
      are unchanged ([kev_frame]).

    [hl_of_tc]: forgetting termination gives the Hoare corner of the
    top face, fault-avoiding partial correctness. *)

From Stdlib Require Import ZArith Zwf List Lia Wellfounded.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot Rules RulesBot.
From LogicTransformers.Examples.Mem Require Import Lang.

Local Open Scope Z_scope.

(** Proper, non-faulting states satisfying [X]. *)
Definition lft (X : mstate -> Prop) (r : option mstate) : Prop :=
  match r with Some s => X s | None => False end.

Section Rules.

Variable N : Z.

Notation Sem := (msem N).

(** ** Total correctness *)

Section Total.

Variable V : VLogic (KLangB Sem) Forward Plain Over.

Definition tc (P : mstate -> Prop) (c : mcmd) (Q : mstate -> Prop) : Prop :=
  provb Sem V (som (lft P)) (enc c) (som (lft Q)).

(** Every entry state [s0] satisfying [P] ends in [Q s0]. *)
Definition spec (c : mcmd) (P : mstate -> Prop)
    (Q : mstate -> mstate -> Prop) : Prop :=
  forall s0, P s0 -> tc (fun s => s = s0) c (Q s0).

Lemma tc_cons : forall (P P' Q Q' : mstate -> Prop) c,
    (forall s, P s -> P' s) -> tc P' c Q' -> (forall s, Q' s -> Q s) ->
    tc P c Q.
Proof.
  intros P P' Q Q' c HP H HQ. unfold tc in *.
  eapply hlb_cons; [| exact H |].
  - intros [[s |] |] Hs; simpl in *; auto.
  - intros [[s |] |] Hs; simpl in *; auto.
Qed.

Lemma tc_skip : forall P, tc P MSkip P.
Proof. intros P. apply hlb_skip. Qed.

Lemma tc_act : forall (Q : mstate -> Prop) a,
    tc (fun s => forall r', Sem a (Some s) r' -> lft Q r') (MAct a) Q.
Proof.
  intros Q a. unfold tc. simpl.
  eapply hlb_cons; [| apply hlb_act | intros o H; exact H].
  intros [[s |] |] Hs; simpl in *; try contradiction.
  intros r' H. exact (Hs r' H).
Qed.

Lemma tc_seq : forall P R Q c1 c2,
    tc P c1 R -> tc R c2 Q -> tc P (MSeq c1 c2) Q.
Proof. intros. unfold tc in *. simpl. eapply hlb_seq; eassumption. Qed.

Lemma tc_assume : forall (Q : mstate -> Prop) (B : option mstate -> Prop),
    provb Sem V (som (lft (fun s => B (Some s) -> Q s))) (KAssume B)
      (som (lft Q)).
Proof.
  intros Q B. eapply hlb_cons; [| apply hlb_assume | intros o H; exact H].
  intros [[s |] |] Hs; simpl in *; auto.
Qed.

Lemma tc_if : forall P Q b c1 c2,
    tc (fun s => P s /\ beval (rg s) b) c1 Q ->
    tc (fun s => P s /\ ~ beval (rg s) b) c2 Q ->
    tc P (MIf b c1 c2) Q.
Proof.
  intros P Q b c1 c2 H1 H2. unfold tc in *. simpl.
  apply hlb_choice; (eapply hlb_seq; [| eassumption]);
    (eapply hlb_cons; [| apply tc_assume | intros o H; exact H]);
    intros [[s |] |] Hs; simpl in *; auto.
Qed.

Lemma tc_while : forall (Inv : mstate -> Prop) (var : mstate -> Z) b c,
    (forall w, tc (fun s => Inv s /\ beval (rg s) b /\ var s = w) c
                  (fun s => Inv s /\ 0 <= var s < w)) ->
    tc Inv (MWhile b c) (fun s => Inv s /\ ~ beval (rg s) b).
Proof.
  intros Inv var b c H. unfold tc. simpl.
  set (mu := fun r : option mstate =>
              match r with Some s => var s | None => 0 end).
  assert (Hwf : well_founded (fun x y : Z => 0 <= x < y)).
  { eapply wf_incl; [| apply (Zwf_well_founded 0)].
    intros x y Hxy. unfold Zwf. lia. }
  eapply hlb_cons; [| eapply (hlb_while_total Sem V Z _ Hwf mu (lft Inv))
                   |].
  - intros o Ho. exact Ho.
  - intros w. eapply hlb_cons; [| exact (H w) |].
    + intros [[s |] |] Hs; simpl in *; tauto.
    + intros [[s |] |] Hs; simpl in *; tauto.
  - intros [[s |] |] Hs; simpl in *; tauto.
Qed.

(** A triple holds when it holds from each state of its precondition. *)
Lemma tc_pointwise : forall (P Q : mstate -> Prop) c,
    (forall t, P t -> tc (fun s => s = t) c Q) -> tc P c Q.
Proof.
  intros P Q c H. unfold tc. apply hlb_iff.
  intros [[s |] |] o' Hs Hk; simpl in Hs; try contradiction.
  exact (proj1 (hlb_iff Sem V _ _ _) (H s Hs) (Some (Some s)) o' eq_refl Hk).
Qed.

Lemma tc_call : forall c (P : mstate -> Prop) (Q : mstate -> mstate -> Prop)
    (R : mstate -> Prop),
    spec c P Q ->
    tc (fun s => P s /\ forall s', Q s s' -> rframe (wr c) s s' -> R s')
       (MCall c) R.
Proof.
  intros c P Q R H. unfold tc. apply hlb_iff.
  intros [[s |] |] o' Hs Hk; simpl in Hs; try contradiction.
  destruct Hs as [HP HR].
  pose proof (proj1 (hlb_iff Sem V _ _ _) (H s HP)) as Hc.
  specialize (Hc (Some (Some s)) o' eq_refl Hk).
  destruct o' as [[s' |] |]; simpl in *; try contradiction.
  apply HR; [exact Hc | eapply kev_frame; exact Hk].
Qed.

End Total.

(** ** Forgetting termination *)

Definition hl (V : VLogic (KLang Sem) Forward Plain Over)
    (P : mstate -> Prop) (c : mcmd) (Q : mstate -> Prop) : Prop :=
  prov Sem V (lft P) (enc c) (lft Q).

Theorem hl_of_tc : forall (VB : VLogic (KLangB Sem) Forward Plain Over)
    (V : VLogic (KLang Sem) Forward Plain Over) P c Q,
    tc VB P c Q -> hl V P c Q.
Proof.
  intros VB V P c Q H. unfold hl. apply hl_iff.
  unfold tc in H. rewrite hlb_iff in H.
  intros [s |] r' HP Hk; simpl in HP; try contradiction.
  exact (H (Some (Some s)) (Some r') HP Hk).
Qed.

End Rules.
