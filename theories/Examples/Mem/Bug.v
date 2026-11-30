(** * An off-by-one, found in the generated incorrectness logic

    The classic binary-search bug: the loop runs while [lo <= hi]
    instead of [lo < hi].

<<
      lo := 0; hi := len;
      while lo <= hi do
        mid := (lo + hi) / 2; x := M[b + mid];
        if x < key then lo := mid + 1 else hi := mid
      done;
      if lo < len then ... else res := 0
>>

    When every element is smaller than the key, [lo] climbs to [len]
    while [hi] stays there; the loop then runs once more and reads
    [M[b + len]], one past the segment. If the segment ends at the end
    of memory, that read faults.

    [bug_faults]: from *every* such state the fault is reachable. This
    is a true-positive bug report in Mem's generated incorrectness
    logic, the corner [post ⊇]: the fault state is in the post of the
    entry state. The proof follows the run with the rules for a single
    state ([il_act_pt], [il_assume_pt]), sequencing, choice, and
    O'Hearn's iteration-indexed loop rule ([il_while]). The number of
    iterations depends on [len], so the loop's assertion is indexed by
    the iteration count.

    By contrast the correct search can never fault ([bsearch_spec]
    excludes faults from its postcondition). *)

From Stdlib Require Import ZArith List Lia Arith.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel Rules.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude BSearch.

Local Open Scope Z_scope.

Definition bug_body : mcmd :=
  MSeq (MAct (MAsgn rMid (ADiv (APlus (AReg rLo) (AReg rHi)) (ANum 2))))
  (MSeq (MAct (MLoad rX (APlus (AReg rB) (AReg rMid))))
  (MIf (BLt (AReg rX) (AReg rKey))
       (MAct (MAsgn rLo (APlus (AReg rMid) (ANum 1))))
       (MAct (MAsgn rHi (AReg rMid))))).

Definition bug_tail : mcmd :=
  MIf (BLt (AReg rLo) (AReg rLen))
      (MSeq (MAct (MLoad rX (APlus (AReg rB) (AReg rLo))))
            (MIf (BEq (AReg rX) (AReg rKey))
                 (MAct (MAsgn rRes (ANum 1)))
                 (MAct (MAsgn rRes (ANum 0)))))
      (MAct (MAsgn rRes (ANum 0))).

Definition bsearch_bug : mcmd :=
  MSeq (MAct (MAsgn rLo (ANum 0)))
  (MSeq (MAct (MAsgn rHi (AReg rLen)))
  (MSeq (MWhile (BLe (AReg rLo) (AReg rHi)) bug_body) bug_tail)).

(** The states the run goes through *)

(** One iteration that moves [lo] up. *)
Definition bstep (s : mstate) : mstate :=
  let s1 := setr s rMid ((rg s rLo + rg s rHi) / 2) in
  let s2 := setr s1 rX (mm s1 (rg s1 rB + rg s1 rMid)) in
  setr s2 rLo (rg s2 rMid + 1).

Definition biter (n : nat) (s : mstate) : mstate := Nat.iter n bstep s.

(** [lo] after [n] such iterations, with [hi = len]. *)
Definition gf (len lo : Z) : Z := (lo + len) / 2 + 1.
Definition giter (len : Z) (n : nat) (lo : Z) : Z := Nat.iter n (gf len) lo.

Lemma biter_regs : forall n s, rg s rHi = rg s rLen ->
    rg (biter n s) rLo = giter (rg s rLen) n (rg s rLo) /\
    rg (biter n s) rHi = rg s rLen /\ rg (biter n s) rLen = rg s rLen /\
    rg (biter n s) rB = rg s rB /\ rg (biter n s) rKey = rg s rKey /\
    mm (biter n s) = mm s.
Proof.
  intros n s Hh. induction n as [| n IH]; [simpl; intuition |].
  unfold biter, giter in *. rewrite !Nat.iter_succ.
  destruct IH as (H1 & H2 & H3 & H4 & H5 & H6).
  set (t := Nat.iter n bstep s) in *.
  unfold bstep. cbn [setr rg mm upd Nat.eqb].
  rewrite H1, H2, H3, H4, H5, H6. unfold gf. intuition.
Qed.

Lemma giter_nonneg : forall len n lo, 0 <= len -> 0 <= lo ->
    0 <= giter len n lo.
Proof.
  intros len n lo Hl Hlo. induction n as [| n IH]; [exact Hlo |].
  unfold giter in *. rewrite Nat.iter_succ. unfold gf at 1.
  assert (0 <= (Nat.iter n (gf len) lo + len) / 2)
    by (apply Z.div_pos; lia). lia.
Qed.

(** [lo] reaches [len] exactly, staying below it until then. *)
Lemma giter_reaches : forall len d lo, 0 <= lo <= len ->
    (Z.to_nat (len - lo) <= d)%nat ->
    exists n, giter len n lo = len /\
      forall k, (k < n)%nat -> giter len k lo < len.
Proof.
  intros len d. induction d as [| d IH]; intros lo Hlo Hd.
  - exists O. split; [simpl; lia | intros k Hk; lia].
  - destruct (Z.eq_dec lo len) as [-> | Hne].
    + exists O. split; [reflexivity | intros k Hk; lia].
    + assert (Hf : lo < (lo + len) / 2 + 1 <= len).
      { split; [| assert ((lo + len) / 2 < len)
                    by (apply Z.div_lt_upper_bound; lia); lia].
        assert (lo <= (lo + len) / 2) by (apply Z.div_le_lower_bound; lia).
        lia. }
      destruct (IH ((lo + len) / 2 + 1)) as [n [Hn Hk]]; [lia | lia |].
      exists (S n). unfold giter in *. rewrite Nat.iter_succ_r.
      split; [exact Hn |].
      intros [| k] Hlt; [simpl; lia | rewrite Nat.iter_succ_r].
      apply Hk. lia.
Qed.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLang (msem N)) Forward Plain Under.

Notation il := (prov (msem N) V).

(** The inputs that trigger the fault. *)
Definition bug_pre (s : mstate) : Prop :=
  0 <= rg s rB /\ 0 <= rg s rLen /\ rg s rB + rg s rLen = N /\
  forall k, rg s rB <= k < rg s rB + rg s rLen -> mm s k < rg s rKey.

Lemma il_atom : forall a r r', msem N a r r' ->
    il (only r) (KAct a) (only r').
Proof. intros. apply il_act_pt. assumption. Qed.

(** After a fault, the [else] branch of a conditional runs and keeps
    the fault. *)
Lemma il_if_fault : forall b k1 a,
    il (only None)
       (KChoice (KSeq (KAssume (test b)) k1)
                (KSeq (KAssume (fun r => ~ test b r)) (KAct a)))
       (only None).
Proof.
  intros b k1 a. apply il_choice_r.
  eapply il_seq; [apply il_assume_pt; simpl; tauto |].
  apply il_atom. reflexivity.
Qed.

Theorem bug_faults : forall s0, bug_pre s0 ->
    il (only (Some s0)) (enc bsearch_bug) (only None).
Proof.
  intros s0 (Hb & Hn & HN & Hk).
  set (s2 := setr (setr s0 rLo 0) rHi (rg s0 rLen)).
  set (len := rg s0 rLen) in *.
  destruct (giter_reaches len (Z.to_nat len) 0) as [n0 [Hn0 Hlt0]];
    [lia | lia |].
  set (X := fun n : nat =>
              if Nat.leb n n0 then only (Some (biter n s2))
              else if Nat.eqb n (S n0) then only None
              else fun _ : option mstate => False).
  unfold bsearch_bug. simpl enc at 1.
  eapply il_seq; [apply il_atom; reflexivity |].
  eapply il_seq; [apply il_atom; reflexivity |].
  eapply il_seq; [| apply il_if_fault].
  (* the loop, iteration by iteration *)
  eapply il_cons; [| apply (il_while (msem N) V X) |].
  - intros r Hr. unfold X. simpl. exact Hr.
  - intros n. destruct (biter_regs n s2) as (Hlo & Hhi & Hl & Hb' & Hk' & Hm);
      [reflexivity |].
    assert (E1 : rg s2 rLen = len) by reflexivity.
    assert (E2 : rg s2 rLo = 0) by reflexivity.
    assert (E3 : rg s2 rB = rg s0 rB) by reflexivity.
    assert (E4 : rg s2 rKey = rg s0 rKey) by reflexivity.
    assert (E5 : mm s2 = mm s0) by reflexivity.
    rewrite E1, E2, E3, E4, E5 in *.
    unfold X. destruct (Nat.leb_spec n n0) as [Hle |].
    + destruct (Nat.eq_dec n n0) as [-> | Hne].
      * (* the last iteration reads one past the segment *)
        assert (Hs : Nat.leb (S n0) n0 = false) by (apply Nat.leb_gt; lia).
        rewrite Hs, Nat.eqb_refl.
        eapply il_cons with (P' := only (Some (biter n0 s2)));
          [intros r ->; split; [reflexivity |] | | intros r Hr; exact Hr].
        { simpl. rewrite Hlo, Hhi, Hn0. lia. }
        unfold bug_body. simpl enc.
        eapply il_seq; [apply il_atom; reflexivity |].
        eapply il_seq; [apply il_atom | apply il_if_fault].
        simpl. cbn [upd Nat.eqb]. right. split; [| reflexivity].
        unfold inb. rewrite Hb', Hlo, Hhi, Hn0.
        replace ((len + len) / 2) with len; [lia |].
        replace (len + len) with (len * 2) by lia.
        rewrite Z.div_mul; lia.
      * (* an iteration that moves [lo] up *)
        assert (Hs : Nat.leb (S n) n0 = true) by (apply Nat.leb_le; lia).
        rewrite Hs. specialize (Hlt0 n ltac:(lia)).
        assert (Hm1 : 0 <= (giter len n 0 + len) / 2 < len).
        { assert (0 <= giter len n 0) by (apply giter_nonneg; lia).
          split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
        eapply il_cons with (P' := only (Some (biter n s2)));
          [intros r ->; split; [reflexivity |] | | intros r Hr; exact Hr].
        { simpl. rewrite Hlo, Hhi. lia. }
        unfold bug_body. simpl enc.
        replace (biter (S n) s2) with (bstep (biter n s2))
          by (unfold biter; rewrite Nat.iter_succ; reflexivity).
        eapply il_seq; [apply il_atom; reflexivity |].
        eapply il_seq; [apply il_atom; simpl; cbn [upd Nat.eqb]; left;
                        split; [| reflexivity] |].
        { unfold inb. rewrite Hb', Hlo, Hhi. lia. }
        apply il_choice_l. eapply il_seq.
        -- apply il_assume_pt. simpl. cbn [upd Nat.eqb].
           rewrite Hm, Hb', Hlo, Hhi, Hk'.
           apply Hk. lia.
        -- apply il_atom. reflexivity.
    + (* past the fault: nothing more is reached *)
      assert (Hs : Nat.leb (S n) n0 = false) by (apply Nat.leb_gt; lia).
      rewrite Hs. destruct (Nat.eqb_spec n (S n0)) as [-> |].
      * eapply il_cons; [intros r Hr; exact Hr | apply il_false |].
        destruct (Nat.eqb_spec (S (S n0)) (S n0)); [lia |].
        intros r [].
      * eapply il_cons; [intros r Hr; exact Hr | apply il_false |].
        destruct (Nat.eqb_spec (S n) (S n0)); [lia |].
        intros r [].
  - intros r ->. exists (S n0). unfold X.
    assert (Hs : Nat.leb (S n0) n0 = false) by (apply Nat.leb_gt; lia).
    rewrite Hs, Nat.eqb_refl. split; [reflexivity | simpl; tauto].
Qed.

End Proof.
