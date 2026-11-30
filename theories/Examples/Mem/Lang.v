(** * Mem: an imperative language over one global memory

    A RAM-machine language: local registers and one flat memory of [N]
    integer cells, shared by every procedure.

<<
      e ::= n | r | e + e | e - e | e * e | e / e
      b ::= true | e = e | e < e | e <= e | ~ b | b && b | b || b
      a ::= r := e | r := M[e] | M[e] := e | assert b | havoc r
      c ::= skip | a | c ; c | if b then c else c | while b do c
          | call c
>>

    Expressions are pure: memory is read and written only by the load
    and store atoms. Touching a cell outside [0, N) or failing an
    [assert] is a fault, the state [None]; faults are final.

    The language is an instance of the core ([Core.Kernel]): its atoms
    are the four actions above, and [if], [while] and [call] are encoded
    with tests, choice and star. So all sixteen of its logics are
    generated with no special treatment. [call c] runs the procedure
    body [c]; procedures are not recursive, so a call is its body, and
    what makes it a call is the procedure rule ([Mem.Rules]): a body's
    specification, proved once, is reused at every call site.

    - [kev_frame]: a run changes only the registers the command writes
      ([wr]), a syntactic fact proved once by induction on runs. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import Language.
From LogicTransformers.Core Require Import Kernel.
Import ListNotations.

Local Open Scope Z_scope.

(** ** States *)

(** Registers are named by numbers; programs give them names. *)
Definition reg := nat.

Record mstate := MS { rg : reg -> Z; mm : Z -> Z }.

Definition upd (f : reg -> Z) (x : reg) (v : Z) : reg -> Z :=
  fun y => if Nat.eqb y x then v else f y.

Definition updm (m : Z -> Z) (l v : Z) : Z -> Z :=
  fun k => if Z.eqb k l then v else m k.

Definition setr (s : mstate) (x : reg) (v : Z) : mstate :=
  MS (upd (rg s) x v) (mm s).

Definition setm (s : mstate) (l v : Z) : mstate :=
  MS (rg s) (updm (mm s) l v).

Lemma upd_eq : forall f x v, upd f x v x = v.
Proof. intros. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_ne : forall f x v y, y <> x -> upd f x v y = f y.
Proof.
  intros. unfold upd. destruct (Nat.eqb_spec y x); [contradiction | auto].
Qed.

Lemma updm_eq : forall m l v, updm m l v l = v.
Proof. intros. unfold updm. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma updm_ne : forall m l v k, k <> l -> updm m l v k = m k.
Proof.
  intros. unfold updm. destruct (Z.eqb_spec k l); [contradiction | auto].
Qed.

(** ** Expressions *)

Inductive aexp : Type :=
  | ANum (n : Z)
  | AReg (x : reg)
  | APlus (a1 a2 : aexp)
  | AMinus (a1 a2 : aexp)
  | AMult (a1 a2 : aexp)
  | ADiv (a1 a2 : aexp).

Inductive bexp : Type :=
  | BTrue
  | BEq (a1 a2 : aexp)
  | BLt (a1 a2 : aexp)
  | BLe (a1 a2 : aexp)
  | BNot (b : bexp)
  | BAnd (b1 b2 : bexp)
  | BOr (b1 b2 : bexp).

Fixpoint aeval (r : reg -> Z) (a : aexp) : Z :=
  match a with
  | ANum n => n
  | AReg x => r x
  | APlus a1 a2 => aeval r a1 + aeval r a2
  | AMinus a1 a2 => aeval r a1 - aeval r a2
  | AMult a1 a2 => aeval r a1 * aeval r a2
  | ADiv a1 a2 => aeval r a1 / aeval r a2
  end.

Fixpoint beval (r : reg -> Z) (b : bexp) : Prop :=
  match b with
  | BTrue => True
  | BEq a1 a2 => aeval r a1 = aeval r a2
  | BLt a1 a2 => aeval r a1 < aeval r a2
  | BLe a1 a2 => aeval r a1 <= aeval r a2
  | BNot b => ~ beval r b
  | BAnd b1 b2 => beval r b1 /\ beval r b2
  | BOr b1 b2 => beval r b1 \/ beval r b2
  end.

(** ** Atoms *)

Inductive mact : Type :=
  | MAsgn (x : reg) (e : aexp)
  | MLoad (x : reg) (e : aexp)
  | MStore (e1 e2 : aexp)
  | MAssert (b : bexp)
  | MHavoc (x : reg).

Section Semantics.

(** The size of memory. *)
Variable N : Z.

Definition inb (l : Z) : Prop := 0 <= l < N.

Definition msem (a : mact) (r r' : option mstate) : Prop :=
  match r with
  | None => r' = None
  | Some s =>
      match a with
      | MAsgn x e => r' = Some (setr s x (aeval (rg s) e))
      | MLoad x e =>
          let l := aeval (rg s) e in
          (inb l /\ r' = Some (setr s x (mm s l))) \/
          (~ inb l /\ r' = None)
      | MStore e1 e2 =>
          let l := aeval (rg s) e1 in
          (inb l /\ r' = Some (setm s l (aeval (rg s) e2))) \/
          (~ inb l /\ r' = None)
      | MAssert b =>
          (beval (rg s) b /\ r' = Some s) \/
          (~ beval (rg s) b /\ r' = None)
      | MHavoc x => exists v, r' = Some (setr s x v)
      end
  end.

End Semantics.

(** ** Commands *)

Inductive mcmd : Type :=
  | MSkip
  | MAct (a : mact)
  | MSeq (c1 c2 : mcmd)
  | MIf (b : bexp) (c1 c2 : mcmd)
  | MWhile (b : bexp) (c : mcmd)
  | MCall (c : mcmd).

(** A test holds of proper states only: a fault leaves a loop and
    takes the [else] branch, and stays a fault. *)
Definition test (b : bexp) (r : option mstate) : Prop :=
  match r with Some s => beval (rg s) b | None => False end.

Fixpoint enc (c : mcmd) : kcom (option mstate) mact :=
  match c with
  | MSkip => KSkip
  | MAct a => KAct a
  | MSeq c1 c2 => KSeq (enc c1) (enc c2)
  | MIf b c1 c2 =>
      KChoice (KSeq (KAssume (test b)) (enc c1))
              (KSeq (KAssume (fun r => ~ test b r)) (enc c2))
  | MWhile b c => kwhile (test b) (enc c)
  | MCall c => enc c
  end.

(** ** Registers a command writes *)

Definition awr (a : mact) : list reg :=
  match a with
  | MAsgn x _ | MLoad x _ | MHavoc x => [x]
  | MStore _ _ | MAssert _ => []
  end.

Fixpoint wr (c : mcmd) : list reg :=
  match c with
  | MSkip => []
  | MAct a => awr a
  | MSeq c1 c2 | MIf _ c1 c2 => wr c1 ++ wr c2
  | MWhile _ c | MCall c => wr c
  end.

(** [rframe W s s']: [s'] agrees with [s] on every register outside
    [W]. *)
Definition rframe (W : list reg) (s s' : mstate) : Prop :=
  forall x, ~ In x W -> rg s' x = rg s x.

Inductive kwr (W : list reg) : kcom (option mstate) mact -> Prop :=
  | KW_Skip : kwr W KSkip
  | KW_Act : forall a, incl (awr a) W -> kwr W (KAct a)
  | KW_Assume : forall B, kwr W (KAssume B)
  | KW_Seq : forall c1 c2, kwr W c1 -> kwr W c2 -> kwr W (KSeq c1 c2)
  | KW_Choice : forall c1 c2, kwr W c1 -> kwr W c2 -> kwr W (KChoice c1 c2)
  | KW_Star : forall c, kwr W c -> kwr W (KStar c).

Lemma kwr_mono : forall W W' k, incl W W' -> kwr W k -> kwr W' k.
Proof.
  intros W W' k Hi H. induction H; constructor; auto.
  eapply incl_tran; eassumption.
Qed.

Lemma kwr_enc : forall c, kwr (wr c) (enc c).
Proof.
  induction c; simpl; repeat constructor;
    try (eapply kwr_mono; [| eassumption]);
    try apply incl_refl; auto using incl_appl, incl_appr, incl_refl.
Qed.

Definition sframe (W : list reg) (r r' : option mstate) : Prop :=
  match r, r' with
  | Some s, Some s' => rframe W s s'
  | _, _ => True
  end.

Lemma msem_frame : forall N a r r', msem N a r r' ->
    sframe (awr a) r r'.
Proof.
  intros N a [s |] r' H; [| exact I]. simpl in H.
  destruct a; simpl in *;
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end; subst; simpl; try exact I; intros y Hy; simpl;
    try reflexivity; apply upd_ne; intros E; apply Hy; left; auto.
Qed.

Lemma sframe_trans : forall W r1 r2 r3, sframe W r1 r2 -> sframe W r2 r3 ->
    (r2 = None -> r3 = None) -> sframe W r1 r3.
Proof.
  intros W [s1 |] [s2 |] [s3 |] H1 H2 H3; simpl in *; auto;
    try (intros x Hx; rewrite H2, H1; auto);
    try (specialize (H3 eq_refl); discriminate).
Qed.

Lemma kev_none : forall N k r r', kev (msem N) k r r' -> r = None ->
    r' = None.
Proof.
  intros N k r r' H. induction H; intros E; subst; auto.
Qed.

Lemma kev_kwr_frame : forall N W k r r', kev (msem N) k r r' -> kwr W k ->
    sframe W r r'.
Proof.
  intros N W k r r' H. induction H; intros Hw; inversion Hw; subst.
  - destruct s; simpl; [intros ? ?; reflexivity | exact I].
  - apply msem_frame in H. destruct s, s'; simpl in *; auto.
    intros y Hy. apply H. intros Hi. apply Hy. auto.
  - destruct s; simpl; [intros ? ?; reflexivity | exact I].
  - eapply sframe_trans; eauto. intros E. eapply kev_none; eauto.
  - auto.
  - auto.
  - destruct s; simpl; [intros ? ?; reflexivity | exact I].
  - eapply sframe_trans; eauto. intros E. eapply kev_none; eauto.
Qed.

Theorem kev_frame : forall N c s s',
    kev (msem N) (enc c) (Some s) (Some s') -> rframe (wr c) s s'.
Proof.
  intros N c s s' H. exact (kev_kwr_frame N _ _ _ _ H (kwr_enc c)).
Qed.

(** Faults are final. *)
Lemma kev_fault : forall N c r, kev (msem N) (enc c) None r -> r = None.
Proof. intros N c r H. eapply kev_none; eauto. Qed.
