(** * A sorted set and a batch of membership queries

<<
      call sort; call dedup; len := n;
      k := 0;
      while k < qlen do
        key := M[q + k]; call bsearch; M[o + k] := res;
        k := k + 1
      done
>>

    The data segment [[b, b + len)] is turned into a sorted set in
    place, then each query [M[q + k]] is looked up in it and the answer
    written to [M[o + k]]. The three procedures are verified once
    ([sort_spec], [dedup_spec], [bsearch_spec]) and their
    specifications are used at the calls.

    [main_spec]: when the three segments are in bounds and pairwise
    disjoint, the program terminates without faulting. Afterwards
    [[b, b + len)] is a strictly sorted set of exactly the values the
    data segment held, each answer is 1 if its query occurs in the
    original data and 0 otherwise, and only the data and answer
    segments have changed.

    [main_partial]: the same in the generated Hoare logic, by forgetting
    termination. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude Sort Dedup BSearch.

Local Open Scope Z_scope.

Definition disjoint (a n c l : Z) : Prop := a + n <= c \/ c + l <= a.

Definition main_pre (N : Z) (s : mstate) : Prop :=
  let b := rg s rB in let n := rg s rLen in
  let q := rg s rQ in let l := rg s rQLen in let o := rg s rO in
  0 <= b /\ 0 <= n /\ b + n <= N /\ 0 <= q /\ 0 <= l /\ q + l <= N /\
  0 <= o /\ o + l <= N /\
  disjoint b n q l /\ disjoint b n o l /\ disjoint q l o l.

(** The answer to query [i] is correct. *)
Definition answered (m0 m : Z -> Z) (b n q o i : Z) : Prop :=
  (m (o + i) = 1 <-> elem m0 b (b + n) (m0 (q + i))) /\
  (m (o + i) = 0 \/ m (o + i) = 1).

Definition main_post (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  let q := rg s0 rQ in let l := rg s0 rQLen in let o := rg s0 rO in
  let m0 := mm s0 in let m := mm s in let n' := rg s rLen in
  ssorted m b (b + n') /\
  (forall v, elem m0 b (b + n) v <-> elem m b (b + n') v) /\
  (forall i, 0 <= i < l -> answered m0 m b n q o i) /\
  (forall k, ~ (b <= k < b + n) -> ~ (o <= k < o + l) -> m k = m0 k).

Definition main_inv (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  let q := rg s0 rQ in let l := rg s0 rQLen in let o := rg s0 rO in
  let m0 := mm s0 in let m := mm s in let n' := rg s rLen in
  let k := rg s rK in
  rg s rB = b /\ rg s rQ = q /\ rg s rQLen = l /\ rg s rO = o /\
  0 <= n' <= n /\ 0 <= k <= l /\
  ssorted m b (b + n') /\
  (forall v, elem m0 b (b + n) v <-> elem m b (b + n') v) /\
  (forall i, q <= i < q + l -> m i = m0 i) /\
  (forall i, 0 <= i < k -> answered m0 m b n q o i) /\
  (forall i, ~ (b <= i < b + n) -> ~ (o <= i < o + l) -> m i = m0 i).

Local Open Scope mem_scope.

Definition main_d (N : Z) : dcmd :=
  CALL sort SPEC (sort_pre N) sort_post ;;
  CALL dedup SPEC (dedup_pre N) dedup_post ;;
  rLen ::= `rN ;;
  rK ::= #0 ;;
  WHILE `rK < `rQLen
  INV main_inv
  VAR (fun s0 s => (rg s0 rQLen - rg s rK)%Z)
  DO
    rKey ::= M[`rQ + `rK] ;;
    CALL bsearch SPEC (bsearch_pre N) bsearch_post ;;
    M[`rO + `rK] ::= `rRes ;;
    rK ::= `rK + #1
  END.

Local Close Scope mem_scope.

(** The code does not depend on the size of memory, which only the
    specifications at the calls mention. *)
Definition main : mcmd := erase (main_d 0).

Lemma main_code : forall N, erase (main_d N) = main.
Proof. reflexivity. Qed.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Theorem main_spec : spec N V main (main_pre N) main_post.
Proof.
  rewrite <- (main_code N). apply spec_of_vc.
  intros s0 (Hb & Hn & HN & Hq & Hl & HqN & Ho & HoN & D1 & D2 & D3).
  unfold main_d. vcgen. unfold disjoint in *.
  refine (conj (conj _ _) (conj (sort_spec N V) (conj (dedup_spec N V)
            (conj I (conj I (conj _ _)))))).
  - (* sort's precondition *)
    unfold sort_pre. lia.
  - (* after sort and dedup *)
    intros s1 Hs1 F1. unfold sort_post in Hs1.
    destruct Hs1 as (S1 & P1 & U1).
    frame_reg F1 constr:(rB). frame_reg F1 constr:(rLen).
    frame_reg F1 constr:(rQ).
    frame_reg F1 constr:(rQLen). frame_reg F1 constr:(rO).
    split; [unfold dedup_pre; rewrite ?E, ?E0; splits; try lia; exact S1 |].
    intros s2 Hs2 F2. unfold dedup_post in Hs2.
    destruct Hs2 as (Hd & Ss & El & U2).
    frame_reg F2 constr:(rB). frame_reg F2 constr:(rLen).
    frame_reg F2 constr:(rQ).
    frame_reg F2 constr:(rQLen). frame_reg F2 constr:(rO).
    rewrite E, E0 in *.
    unfold main_inv. vcgen. splits; try lia.
    + exact Ss.
    + intros v. rewrite (perm_elem _ _ _ _ v P1). apply El.
    + intros i Hi. rewrite U2, U1; [reflexivity | lia | lia].
    + intros i H1 H2. rewrite U2, U1; [reflexivity | lia | lia].
  - (* a query *)
    intros t Ht Hlt. unfold main_inv in Ht. vcgen.
    destruct Ht as (Eb & Eq & El & Eo & Hn' & Hk & Ss & Hel & Hqu & Hans
                    & Hout).
    splits.
    + unfold inb. lia.
    + unfold bsearch_pre. vcgen. splits; try lia.
      apply ssorted_sorted. rewrite Eb. exact Ss.
    + intros s' Hs' F. unfold bsearch_post in Hs'. vcgen.
      destruct Hs' as (Hr & H01 & Hm).
      frame_reg F constr:(rB). frame_reg F constr:(rLen).
      frame_reg F constr:(rQ).
      frame_reg F constr:(rQLen). frame_reg F constr:(rO).
      frame_reg F constr:(rK).
      rewrite ?E, ?E0, ?E1, ?E2, ?E3, ?E4, ?Eb, ?Eq, ?El, ?Eo, ?Hm in *.
      split; [unfold inb; lia | split; [| lia]].
      unfold main_inv. vcgen.
      rewrite ?E, ?E0, ?E1, ?E2, ?E3, ?E4, ?Eb, ?Eq, ?El, ?Eo, ?Hm.
      splits; try lia.
      * eapply ssorted_ext; [| exact Ss]. intros k Hk'.
        apply updm_ne. lia.
      * intros v. rewrite elem_updm_out by lia. apply Hel.
      * intros i Hi. rewrite updm_ne by lia. apply Hqu. exact Hi.
      * intros i Hi. destruct (Z.eq_dec i (rg t rK)) as [-> | Hne].
        -- unfold answered. rewrite updm_eq. rewrite Hqu in Hr by lia.
           rewrite Hel. split; [exact Hr | exact H01].
        -- unfold answered. rewrite updm_ne by lia. apply Hans. lia.
      * intros i H1 H2. rewrite updm_ne by lia. apply Hout; assumption.
    + exact I.
    + apply bsearch_spec.
    + exact I.
    + exact I.
  - (* exit *)
    intros s Hs Hge. unfold main_inv in Hs. unfold main_post. vcgen.
    destruct Hs as (Eb & Eq & El & Eo & Hn' & Hk & Ss & Hel & Hqu & Hans
                    & Hout).
    splits; try assumption. intros i Hi. apply Hans. lia.
Qed.

(** The same in the generated Hoare logic: fault-avoiding partial
    correctness. *)
Corollary main_partial :
  forall (VH : VLogic (KLang (msem N)) Forward Plain Over) s0,
    main_pre N s0 -> hl N VH (fun s => s = s0) main (main_post s0).
Proof.
  intros VH s0 H. eapply hl_of_tc. apply main_spec, H.
Qed.

End Proof.
