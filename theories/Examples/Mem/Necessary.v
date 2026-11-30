(** * Necessary conditions for faults, in the generated NC logic

    Mem's necessary-condition logic is the corner [pre ⊆] of the top
    face: [nc P c Q] says every state from which [c] can reach [Q]
    satisfies [P]. With [Q] the fault, [P] is a necessary condition for
    faulting: outside [P], [c] cannot fault.

    - [npre_sound]: the exact pre-image of an assertion through a
      loop-free command (loops are given the trivial condition),
      derived with the generic NC rules.
    - [bug_fault_necessary]: the off-by-one binary search of
      [Mem.Bug] can fault only if [b < 0] or [b + len >= N], that is,
      only if the cell just past the segment is outside memory. Derived
      with the NC rules, the loop by a backward invariant over [star].
      With [bug_faults] (incorrectness logic: it does fault when
      [b + len = N] and the key exceeds every element), this brackets
      the bug from both sides.
    - [nc_of_hl]: any Hoare triple gives the complemented NC triple, by
      the generic complement edge and the Galois edge between the
      forward dual corner and NC ([vl_transport_compl],
      [vl_transport_same]); nothing is re-proved.
    - [bsearch_fault_necessary]: so the correct search can fault only
      from states that violate its precondition, transported from its
      total-correctness specification. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Transformers Require Import Complement.
From LogicTransformers.Core Require Import Kernel KernelBot Rules.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude BSearch Bug.

Local Open Scope Z_scope.

Section NC.

Variable N : Z.
Variable VN : VLogic (KLang (msem N)) Backward Plain Over.

Notation nc := (prov (msem N) VN).

(** ** Pre-images through loop-free code *)

Fixpoint npre (c : mcmd) (Q : option mstate -> Prop) : option mstate -> Prop :=
  match c with
  | MSkip => Q
  | MAct a => fun r => exists r', msem N a r r' /\ Q r'
  | MSeq c1 c2 => npre c1 (npre c2 Q)
  | MIf b c1 c2 => fun r =>
      (test b r /\ npre c1 Q r) \/ (~ test b r /\ npre c2 Q r)
  | MWhile _ _ => fun _ => True
  | MCall c => npre c Q
  end.

Theorem npre_sound : forall c Q, nc (npre c Q) (enc c) Q.
Proof.
  induction c as [| a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b c IH | c IH];
    intros Q; simpl.
  - apply nc_skip.
  - apply nc_act.
  - eapply nc_seq; [apply IH1 | apply IH2].
  - apply nc_choice;
      (eapply nc_cons; [| eapply nc_seq; [apply nc_assume | ]
                        | intros r H; exact H]).
    + intros r H. left. exact H.
    + apply IH1.
    + intros r H. right. exact H.
    + apply IH2.
  - unfold kwhile.
    eapply nc_seq; [| apply nc_assume].
    eapply nc_cons; [| apply (nc_star (msem N) VN (fun _ => True)) |].
    + intros r _. exact I.
    + eapply nc_cons; [| eapply nc_seq;
                         [apply nc_assume | apply (IH (fun _ => True))]
                     | intros r H; exact H].
      intros r _. exact I.
    + intros r _. exact I.
  - apply IH.
Qed.

(** ** The off-by-one search faults only past the end of memory *)

(** States from which no read of the search can leave memory. *)
Definition good (s : mstate) : Prop :=
  0 <= rg s rB /\ rg s rB + rg s rLen < N /\
  0 <= rg s rLo /\ rg s rHi <= rg s rLen.

Definition bad (r : option mstate) : Prop :=
  match r with Some s => ~ good s | None => True end.

Ltac msem_inv :=
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  | H : Some _ = Some _ |- _ => injection H as <-
  | H : None = Some _ |- _ => discriminate H
  | H : Some _ = None |- _ => discriminate H
  end; subst.

(** One iteration from a good state stays good. *)
Lemma body_bad : forall r,
    test (BLe (AReg rLo) (AReg rHi)) r /\ npre bug_body bad r -> bad r.
Proof.
  intros [s |] [Hb H]; [| exact I]. intros Hg.
  destruct Hg as (G1 & G2 & G3 & G4). simpl in Hb, H.
  assert (Hm : rg s rLo <= (rg s rLo + rg s rHi) / 2 <= rg s rHi).
  { split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia. }
  destruct H as [r1 [H1 H]]. simpl in H1. subst r1.
  destruct H as [r2 [H2 H]]. simpl in H2. cbn [setr rg mm upd Nat.eqb] in H2.
  destruct H2 as [[Hin ->] | [Hout ->]].
  - simpl in H. cbn [setr rg mm upd Nat.eqb] in H.
    destruct H as [[_ [r3 [E H]]] | [_ [r3 [E H]]]]; subst r3; apply H;
      unfold good; cbn [setr rg mm upd Nat.eqb]; lia.
  - apply Hout. unfold inb. lia.
Qed.

(** After the loop, the tail cannot fault from a good state. *)
Lemma tail_bad : forall r,
    ~ test (BLe (AReg rLo) (AReg rHi)) r /\ npre bug_tail (only None) r ->
    bad r.
Proof.
  intros [s |] [_ H]; [| exact I]. intros (G1 & G2 & G3 & G4).
  simpl in H. unfold only in H.
  destruct H as [[Hl [r1 [H1 H]]] | [_ [r1 [E H]]]].
  - simpl in H1. cbn [setr rg mm upd Nat.eqb] in H1.
    destruct H1 as [[_ ->] | [Hout ->]].
    + simpl in H. destruct H as [[_ [r3 [E H]]] | [_ [r3 [E H]]]];
        subst; discriminate.
    + apply Hout. unfold inb. lia.
  - subst. discriminate.
Qed.

Theorem bug_fault_necessary :
  nc (fun r => match r with
               | Some s => ~ (0 <= rg s rB /\ rg s rB + rg s rLen < N)
               | None => True
               end)
     (enc bsearch_bug) (only None).
Proof.
  unfold bsearch_bug. simpl enc at 1.
  eapply nc_cons; [| eapply nc_seq; [apply (npre_sound (MAct _)) |
                     eapply (nc_seq (msem N) VN _ bad);
                       [apply (npre_sound (MAct _)) |
                        eapply nc_seq; [| apply (npre_sound bug_tail)]]]
                   | intros r H; exact H].
  - (* entry: after [lo := 0; hi := len], good is the claim *)
    intros [s |] H; [| exact I]. intros [G1 G2].
    destruct H as [r1 [H1 [r2 [H2 H]]]]. simpl in H1. subst r1.
    simpl in H2. subst r2. apply H. unfold good.
    cbn [setr rg mm upd Nat.eqb]. lia.
  - (* the loop: [bad] is a backward invariant *)
    unfold kwhile. eapply nc_seq; [| apply nc_assume].
    eapply nc_cons; [| apply (nc_star (msem N) VN bad) |].
    + intros r H. exact H.
    + eapply nc_cons; [| eapply nc_seq;
                         [apply nc_assume | apply (npre_sound bug_body bad)]
                     | intros r H; exact H].
      apply body_bad.
    + apply tail_bad.
Qed.

(** ** From Hoare logic, by transformers *)

Theorem nc_of_hl : forall (VH : VLogic (KLang (msem N)) Forward Plain Over)
    P c Q, hl N VH P c Q ->
    nc (fun r => ~ lft P r) (enc c) (fun r => ~ lft Q r).
Proof.
  intros VH P c Q H. unfold hl, prov in *.
  apply (proj2 (vl_transport_same VN (vcomplement_FPO VH)
                  galois_pre_dimg _)).
  exact (proj1 (vl_transport_compl VH (vcomplement_FPO VH) _) H).
Qed.

Theorem bsearch_fault_necessary :
  forall (VB : VLogic (KLangB (msem N)) Forward Plain Over)
         (VH : VLogic (KLang (msem N)) Forward Plain Over),
  nc (fun r => match r with
               | Some s => ~ bsearch_pre N s
               | None => True
               end)
     (enc bsearch) (only None).
Proof.
  intros VB VH.
  assert (Ht : tc N VB (bsearch_pre N) bsearch (fun _ => True)).
  { apply tc_pointwise. intros t Hp.
    eapply tc_cons; [intros s Hs; exact Hs | apply (bsearch_spec N VB t Hp)
                    | intros s _; exact I]. }
  eapply nc_cons; [| apply (nc_of_hl VH _ _ _ (hl_of_tc N VB VH _ _ _ Ht)) |].
  - intros [s |] H; [exact H | exact I].
  - intros r E. unfold only in E. subst. simpl. tauto.
Qed.

End NC.
