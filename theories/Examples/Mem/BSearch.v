(** * Binary search over a sorted segment

<<
      lo := 0; hi := len;
      while lo < hi do
        mid := (lo + hi) / 2; x := M[b + mid];
        if x < key then lo := mid + 1 else hi := mid
      done;
      if lo < len then
        x := M[b + lo];
        if x = key then res := 1 else res := 0
      else res := 0
>>

    [bsearch_spec]: on a sorted segment [[b, b + len)] in bounds, the
    procedure terminates without faulting, sets [res] to 1 if [key]
    occurs in the segment and to 0 otherwise, and leaves memory as it
    was. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude.

Local Open Scope Z_scope.

Definition bsearch_pre (N : Z) (s : mstate) : Prop :=
  0 <= rg s rB /\ 0 <= rg s rLen /\ rg s rB + rg s rLen <= N /\
  sorted (mm s) (rg s rB) (rg s rB + rg s rLen).

Definition bsearch_post (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  (rg s rRes = 1 <-> elem (mm s0) b (b + n) (rg s0 rKey)) /\
  (rg s rRes = 0 \/ rg s rRes = 1) /\ mm s = mm s0.

(** Everything below [lo] is smaller than the key; nothing from [hi]
    on is. *)
Definition bsearch_inv (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in let key := rg s0 rKey in
  let lo := rg s rLo in let hi := rg s rHi in
  rg s rB = b /\ rg s rLen = n /\ rg s rKey = key /\ mm s = mm s0 /\
  0 <= lo <= hi /\ hi <= n /\
  (forall k, b <= k < b + lo -> mm s0 k < key) /\
  (forall k, b + hi <= k < b + n -> key <= mm s0 k).

Local Open Scope mem_scope.

Definition bsearch_d : dcmd :=
  rLo ::= #0 ;; rHi ::= `rLen ;;
  WHILE `rLo < `rHi
  INV bsearch_inv
  VAR (fun _ s => (rg s rHi - rg s rLo)%Z)
  DO
    rMid ::= (`rLo + `rHi) / #2 ;; rX ::= M[`rB + `rMid] ;;
    IF `rX < `rKey THEN rLo ::= `rMid + #1 ELSE rHi ::= `rMid END
  END ;;
  IF `rLo < `rLen THEN
    rX ::= M[`rB + `rLo] ;;
    IF `rX == `rKey THEN rRes ::= #1 ELSE rRes ::= #0 END
  ELSE rRes ::= #0 END.

Local Close Scope mem_scope.

Definition bsearch : mcmd := erase bsearch_d.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Theorem bsearch_spec : spec N V bsearch (bsearch_pre N) bsearch_post.
Proof.
  unfold bsearch. apply spec_of_vc. intros s0 (Hb & Hn & HN & Hs0).
  unfold bsearch_d. vcgen.
  refine (conj _ (conj I (conj I (conj (conj _ _) (conj (conj I (conj I I))
                                                         I))))).
  - (* entry *)
    unfold bsearch_inv. vcgen. repeat split; try lia; intros k Hk; lia.
  - (* body *)
    intros t Ht Hlt. unfold bsearch_inv in Ht. vcgen.
    destruct Ht as (Eb & En & Ek & Em & Hlo & Hhi & Hl & Hh).
    rewrite Eb, Ek, Em in *.
    set (b := rg s0 rB) in *. set (lo := rg t rLo) in *.
    set (hi := rg t rHi) in *.
    assert (Hm : lo <= (lo + hi) / 2 < hi).
    { split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound];
        lia. }
    split; [| repeat split]. split; [unfold inb; lia |]. split.
    + intros Hx. split; [| lia]. unfold bsearch_inv. vcgen.
      rewrite ?Eb, ?Ek, ?Em, ?En. fold b lo hi.
      repeat split; try lia; try assumption.
      intros k Hk. destruct (Z_lt_le_dec k (b + lo)); [apply Hl; lia |].
      apply Z.le_lt_trans with (mm s0 (b + (lo + hi) / 2));
        [apply Hs0; lia | exact Hx].
    + intros Hx. split; [| lia]. unfold bsearch_inv. vcgen.
      rewrite ?Eb, ?Ek, ?Em, ?En. fold b lo hi.
      repeat split; try lia; try assumption.
      intros k Hk.
      destruct (Z_lt_le_dec k (b + hi)); [| apply Hh; lia].
      apply Z.le_trans with (mm s0 (b + (lo + hi) / 2));
        [lia | apply Hs0; lia].
  - (* exit *)
    intros s Hs Hge. unfold bsearch_inv in Hs. vcgen.
    destruct Hs as (Eb & En & Ek & Em & Hlo & Hhi & Hl & Hh).
    rewrite Eb, Ek, Em, En in *.
    assert (Elh : rg s rLo = rg s rHi) by lia.
    split.
    + intros Hlt. split; [unfold inb; lia |]. split.
      * intros Heq. unfold bsearch_post. vcgen. rewrite Em.
        repeat split; auto.
        exists (rg s0 rB + rg s rLo). split; [lia | exact Heq].
      * intros Hne. unfold bsearch_post. vcgen. rewrite Em.
        repeat split; auto; try lia.
        intros [k [Hk E]].
        assert (Hk0 : rg s0 rKey <= mm s0 (rg s0 rB + rg s rLo))
          by (apply Hh; lia).
        destruct (Z_lt_le_dec k (rg s0 rB + rg s rLo)) as [Hlt' | Hle'].
        -- specialize (Hl k ltac:(lia)). lia.
        -- assert (mm s0 (rg s0 rB + rg s rLo) <= mm s0 k)
             by (apply Hs0; lia). lia.
    + intros Hge'. unfold bsearch_post. vcgen. rewrite Em.
      repeat split; auto; try lia.
      intros [k [Hk E]]. specialize (Hl k ltac:(lia)). lia.
Qed.

End Proof.
