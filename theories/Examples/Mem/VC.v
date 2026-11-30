(** * Decorated programs and a verified VC generator for Mem

    A decorated program is a Mem program whose loops carry an invariant
    and a variant, and whose calls carry the callee's specification.
    Annotations are relations to a *reference state* [g]: the state at
    the start of the current iteration of the enclosing loop, or the
    procedure's entry state at top level. So an inner loop's invariant
    can speak of the values the outer loop started its iteration with
    (its variant, say), and a decorated procedure is a closed term
    whose code is [erase] of it: the program is written once.

    [wp g c Q] is the weakest precondition of [c] for [Q] computed
    through the annotations, and [vc g c Q] collects the side
    conditions: from each state [t] where a loop's invariant and guard
    hold, its body re-establishes the invariant with a smaller variant
    (the body's annotations are relative to [t]); loops exit into what
    follows; callees meet their specifications.

    - [vc_sound]: the generator is sound for every generated
      total-correctness logic of Mem. The proof is by structure of
      the program, and each case applies one rule of [Mem.Rules], so a
      proof by [vc_sound] is a derivation in the generated logic.
    - [spec_of_vc]: a procedure meets its specification when, at
      every entry state, the precondition gives the weakest
      precondition and the side conditions hold. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import Lang Rules.

Local Open Scope Z_scope.

Inductive dcmd : Type :=
  | DSkip
  | DAct (a : mact)
  | DSeq (c1 c2 : dcmd)
  | DIf (b : bexp) (c1 c2 : dcmd)
  | DWhile (b : bexp) (inv : mstate -> mstate -> Prop)
      (var : mstate -> mstate -> Z) (c : dcmd)
  | DCall (c : mcmd) (P : mstate -> Prop) (Q : mstate -> mstate -> Prop).

Fixpoint erase (c : dcmd) : mcmd :=
  match c with
  | DSkip => MSkip
  | DAct a => MAct a
  | DSeq c1 c2 => MSeq (erase c1) (erase c2)
  | DIf b c1 c2 => MIf b (erase c1) (erase c2)
  | DWhile b _ _ c => MWhile b (erase c)
  | DCall c _ _ => MCall c
  end.

Section VC.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Definition awp (a : mact) (Q : mstate -> Prop) (s : mstate) : Prop :=
  match a with
  | MAsgn x e => Q (setr s x (aeval (rg s) e))
  | MLoad x e =>
      inb N (aeval (rg s) e) /\ Q (setr s x (mm s (aeval (rg s) e)))
  | MStore e1 e2 =>
      inb N (aeval (rg s) e1) /\
      Q (setm s (aeval (rg s) e1) (aeval (rg s) e2))
  | MAssert b => beval (rg s) b /\ Q s
  | MHavoc x => forall v, Q (setr s x v)
  end.

Fixpoint wp (s0 : mstate) (c : dcmd) (Q : mstate -> Prop) : mstate -> Prop :=
  match c with
  | DSkip => Q
  | DAct a => awp a Q
  | DSeq c1 c2 => wp s0 c1 (wp s0 c2 Q)
  | DIf b c1 c2 => fun s =>
      (beval (rg s) b -> wp s0 c1 Q s) /\ (~ beval (rg s) b -> wp s0 c2 Q s)
  | DWhile _ J _ _ => J s0
  | DCall c P R => fun s =>
      P s /\ forall s', R s s' -> rframe (wr c) s s' -> Q s'
  end.

Fixpoint vc (s0 : mstate) (c : dcmd) (Q : mstate -> Prop) : Prop :=
  match c with
  | DSkip | DAct _ => True
  | DSeq c1 c2 => vc s0 c1 (wp s0 c2 Q) /\ vc s0 c2 Q
  | DIf _ c1 c2 => vc s0 c1 Q /\ vc s0 c2 Q
  | DWhile b J v c =>
      (forall t, J s0 t -> beval (rg t) b ->
         let Q' := fun s => J s0 s /\ 0 <= v s0 s < v s0 t in
         wp t c Q' t /\ vc t c Q') /\
      (forall s, J s0 s -> ~ beval (rg s) b -> Q s)
  | DCall c P R => spec N V c P R
  end.

Lemma awp_sound : forall a Q s, awp a Q s ->
    forall r', msem N a (Some s) r' -> lft Q r'.
Proof.
  intros a Q s H r' Hr. destruct a; simpl in *;
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end; subst; simpl; try tauto.
  match goal with H : forall v, _ |- _ => apply H end.
Qed.

Theorem vc_sound : forall s0 c Q, vc s0 c Q ->
    tc N V (wp s0 c Q) (erase c) Q.
Proof.
  intros s0 c. revert s0.
  induction c as [| a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2
                 | b J v c IH | c P R]; intros s0 Q H; simpl in *.
  - apply tc_skip.
  - eapply tc_cons; [| apply tc_act | intros s Hs; exact Hs].
    exact (awp_sound a Q).
  - destruct H as [H1 H2]. eapply tc_seq; [apply IH1 | apply IH2]; auto.
  - destruct H as [H1 H2]. apply tc_if.
    + eapply tc_cons; [| apply IH1, H1 | intros s Hs; exact Hs].
      intros s [Hs Hb]. apply Hs, Hb.
    + eapply tc_cons; [| apply IH2, H2 | intros s Hs; exact Hs].
      intros s [Hs Hb]. apply Hs, Hb.
  - destruct H as [Hb Hx].
    eapply tc_cons; [intros s Hs; exact Hs | apply (tc_while N V _ (v s0)) |].
    + intros w. apply tc_pointwise. intros t [HI [HB Ew]].
      destruct (Hb t HI HB) as [Hw Hv].
      eapply tc_cons; [| apply IH, Hv |].
      * intros s ->. exact Hw.
      * intros s [Hs Hl]. subst w. auto.
    + intros s [HI HB]. apply Hx; assumption.
  - apply tc_call, H.
Qed.

Theorem spec_of_vc : forall c (P : mstate -> Prop) Q,
    (forall s0, P s0 -> wp s0 c (Q s0) s0 /\ vc s0 c (Q s0)) ->
    spec N V (erase c) P Q.
Proof.
  intros c P Q H s0 HP. destruct (H s0 HP) as [Hw Hv].
  eapply tc_cons; [| apply vc_sound, Hv | intros s Hs; exact Hs].
  intros s ->. exact Hw.
Qed.

End VC.

(** Computing the weakest precondition and the side conditions of a
    decorated program, leaving updates of the memory symbolic. *)
Ltac vcgen :=
  cbn [wp vc awp aeval beval setr setm rg mm upd Nat.eqb] in *.
