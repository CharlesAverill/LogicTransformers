(** * Insertion sort over global memory

<<
      i := 1;
      while i < len do
        j := i; c := 1;
        while c = 1 do
          x := M[b + j - 1]; y := M[b + j];
          if y < x then
            M[b + j - 1] := y; M[b + j] := x; j := j - 1;
            if 0 < j then c := 1 else c := 0
          else c := 0
        done;
        i := i + 1
      done
>>

    [sort_spec]: from any memory with [[b, b + len)] in bounds, the
    procedure terminates without faulting, and afterwards the segment
    is sorted, is a permutation of what it was, and nothing outside it
    has changed. The proof is [spec_of_vc]: a derivation in Mem's
    generated total-correctness logic, whose side conditions are facts
    about segments ([Mem.Segments]). *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude.

Local Open Scope Z_scope.

Definition sort_pre (N : Z) (s : mstate) : Prop :=
  0 <= rg s rB /\ 0 <= rg s rLen /\ rg s rB + rg s rLen <= N.

Definition sort_post (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  sorted (mm s) b (b + n) /\ perm (mm s0) (mm s) b (b + n) /\
  unch (mm s0) (mm s) b (b + n).

(** The outer loop: [[b, b + i)] is sorted. *)
Definition outer_inv (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  rg s rB = b /\ rg s rLen = n /\ 1 <= rg s rI <= Z.max 1 n /\
  sorted (mm s) b (b + Z.min (rg s rI) n) /\
  perm (mm s0) (mm s) b (b + n) /\ unch (mm s0) (mm s) b (b + n).

(** The inner loop, relative to the state [t] the outer iteration
    started in: the new element sits at [j], and the rest of
    [[b, b + i]] is sorted around it. *)
Definition inner_inv (t s : mstate) : Prop :=
  let b := rg t rB in let n := rg t rLen in let i := rg t rI in
  let j := rg s rJ in let c := rg s rC in let m := mm s in
  rg s rB = b /\ rg s rLen = n /\ rg s rI = i /\ 1 <= i < n /\
  0 <= j <= i /\ (c = 0 \/ c = 1) /\ (c = 1 -> 0 < j) /\
  (c = 0 -> j = 0 \/ m (b + j - 1) <= m (b + j)) /\
  sorted m b (b + j) /\ sorted m (b + j) (b + i + 1) /\ cross m b j i /\
  perm (mm t) m b (b + n) /\ unch (mm t) m b (b + n).

Local Open Scope mem_scope.

Definition sort_d : dcmd :=
  rI ::= #1 ;;
  WHILE `rI < `rLen
  INV outer_inv
  VAR (fun s0 s => (rg s0 rLen - rg s rI)%Z)
  DO
    rJ ::= `rI ;; rC ::= #1 ;;
    WHILE `rC == #1
    INV inner_inv
    VAR (fun _ s => (2 * rg s rJ + rg s rC)%Z)
    DO
      rX ::= M[`rB + `rJ - #1] ;; rY ::= M[`rB + `rJ] ;;
      IF `rY < `rX THEN
        M[`rB + `rJ - #1] ::= `rY ;; M[`rB + `rJ] ::= `rX ;;
        rJ ::= `rJ - #1 ;;
        IF #0 < `rJ THEN rC ::= #1 ELSE rC ::= #0 END
      ELSE rC ::= #0 END
    END ;;
    rI ::= `rI + #1
  END.

Local Close Scope mem_scope.

Definition sort : mcmd := erase sort_d.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Theorem sort_spec : spec N V sort (sort_pre N) sort_post.
Proof.
  unfold sort. apply spec_of_vc. intros s0 [Hb [Hn HN]].
  unfold sort_d. vcgen.
  split; [| split; [exact I | split]].
  - (* entry *)
    unfold outer_inv. vcgen. repeat split; triv.
  - (* outer body *)
    intros t Ht Hlt. unfold outer_inv in Ht. vcgen.
    destruct Ht as (Eb & En & Hi & Hs & Hp & Hu).
    split; [| split; [exact I | split; [exact I | split; [split | exact I]]]].
    + unfold inner_inv. vcgen. repeat split; try triv.
      rewrite Z.min_l in Hs by lia. rewrite Eb. exact Hs.
    + (* inner body *)
      intros s Hs' Hc1'. unfold inner_inv in Hs'. vcgen.
      destruct Hs' as (Eb' & En' & Ei' & Hin & Hj & Hc & Hc1 & Hc0 &
                       S1 & S2 & Cr & P & U).
      specialize (Hc1 Hc1'). rewrite Eb'.
      split; [| repeat split].
      split; [unfold inb; lia |]. split; [unfold inb; lia |]. split.
      * intros Hlt'. split; [unfold inb; lia |]. split; [unfold inb; lia |].
        assert (Hj' : 0 < rg s rJ <= rg t rI) by lia.
        destruct (ins_swap (mm s) (rg t rB) (rg s rJ) (rg t rI) Hj' S1 S2 Cr
                    Hlt') as (T1 & T2 & T3).
        unfold swap in T1, T2, T3.
        split; intros Hj1; (split; [| lia]); unfold inner_inv; vcgen;
          rewrite ?Eb', ?En', ?Ei'; repeat split; try lia;
          try assumption.
        all: try (eapply perm_trans; [exact P | apply perm_swap; lia]).
        all: try (apply unch_updm; [lia |]; apply unch_updm; [lia | exact U]).
      * intros Hge. split; [| lia]. unfold inner_inv. vcgen.
        rewrite ?Eb', ?En', ?Ei'. repeat split; try lia; assumption.
    + (* inner exit *)
      intros s Hs' Hne. unfold inner_inv in Hs'. vcgen.
      destruct Hs' as (Eb' & En' & Ei' & Hin & Hj & Hc & Hc1 & Hc0 &
                       S1 & S2 & Cr & P & U).
      assert (Hc' : rg s rC = 0) by lia. specialize (Hc0 Hc').
      split; [| lia]. unfold outer_inv. vcgen.
      repeat split; try lia.
      * rewrite Z.min_l by lia. rewrite Eb in *.
        replace (rg s0 rB + (rg s rI + 1)) with (rg s0 rB + rg t rI + 1)
          by lia.
        eapply ins_done; eauto; lia.
      * rewrite Eb, En in *. eapply perm_trans; eassumption.
      * rewrite Eb, En in *. eapply unch_trans; eassumption.
  - (* outer exit *)
    intros s Hs Hge. unfold outer_inv in Hs. unfold sort_post. vcgen.
    destruct Hs as (Eb & En & Hi & Hs & Hp & Hu).
    rewrite Z.min_r in Hs by lia. auto.
Qed.
End Proof.
