(** * Removing duplicates from a sorted segment, in place

<<
      if len = 0 then n := 0
      else
        w := 1; r := 1;
        while r < len do
          x := M[b + r]; y := M[b + w - 1];
          if x = y then skip else M[b + w] := x; w := w + 1;
          r := r + 1
        done;
        n := w
>>

    [dedup_spec]: on a sorted segment [[b, b + len)] in bounds, the
    procedure terminates without faulting; afterwards [[b, b + n)] is
    strictly sorted and holds exactly the values the segment held, and
    nothing outside the segment has changed. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude.

Local Open Scope Z_scope.

Definition dedup_pre (N : Z) (s : mstate) : Prop :=
  0 <= rg s rB /\ 0 <= rg s rLen /\ rg s rB + rg s rLen <= N /\
  sorted (mm s) (rg s rB) (rg s rB + rg s rLen).

Definition dedup_post (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in let n' := rg s rN in
  0 <= n' <= n /\ ssorted (mm s) b (b + n') /\
  (forall v, elem (mm s0) b (b + n) v <-> elem (mm s) b (b + n') v) /\
  unch (mm s0) (mm s) b (b + n).

(** [[b, b + w)] holds the distinct values of [[b, b + r)], ending with
    the last of them; the rest of the segment is still unread. *)
Definition dedup_inv (s0 s : mstate) : Prop :=
  let b := rg s0 rB in let n := rg s0 rLen in
  let w := rg s rW in let r := rg s rR in let m := mm s in
  rg s rB = b /\ rg s rLen = n /\ 1 <= w <= r /\ r <= n /\
  ssorted m b (b + w) /\ m (b + w - 1) = mm s0 (b + r - 1) /\
  (forall v, elem m b (b + w) v <-> elem (mm s0) b (b + r) v) /\
  (forall k, b + r <= k < b + n -> m k = mm s0 k) /\
  unch (mm s0) m b (b + n).

Local Open Scope mem_scope.

Definition dedup_d : dcmd :=
  IF `rLen == #0 THEN rN ::= #0
  ELSE
    rW ::= #1 ;; rR ::= #1 ;;
    WHILE `rR < `rLen
    INV dedup_inv
    VAR (fun s0 s => (rg s0 rLen - rg s rR)%Z)
    DO
      rX ::= M[`rB + `rR] ;; rY ::= M[`rB + `rW - #1] ;;
      IF `rX == `rY THEN DSkip
      ELSE M[`rB + `rW] ::= `rX ;; rW ::= `rW + #1 END ;;
      rR ::= `rR + #1
    END ;;
    rN ::= `rW
  END.

Local Close Scope mem_scope.

Definition dedup : mcmd := erase dedup_d.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Theorem dedup_spec : spec N V dedup (dedup_pre N) dedup_post.
Proof.
  unfold dedup. apply spec_of_vc. intros s0 (Hb & Hn & HN & Hs0).
  unfold dedup_d. vcgen.
  refine (conj (conj _ _) (conj I (conj I (conj I (conj (conj _ _) I))))).
  - (* empty segment *)
    intros H0. unfold dedup_post. vcgen. rewrite H0.
    repeat split; try triv; intros Hv; exfalso;
      (eapply elem_empty; [| exact Hv]); lia.
  - (* entry *)
    intros H0. unfold dedup_inv. vcgen. repeat split; try triv; auto.
  - (* body *)
    intros t Ht Hlt. unfold dedup_inv in Ht. vcgen.
    destruct Ht as (Eb & En & Hw & Hr & Hss & Hlast & Hel & Hfr & Hu).
    rewrite Eb in *. rewrite En in Hlt.
    set (b := rg s0 rB) in *. set (w := rg t rW) in *.
    set (r := rg t rR) in *.
    assert (Hx : mm t (b + r) = mm s0 (b + r)) by (apply Hfr; lia).
    assert (Hle : mm s0 (b + r - 1) <= mm s0 (b + r)) by (apply Hs0; lia).
    split; [| repeat split]. split; [unfold inb; lia |].
    split; [unfold inb; lia |]. split.
    + intros Heq. split; [| lia]. unfold dedup_inv. vcgen.
      rewrite ?Eb, ?En. fold b w r. repeat split; try lia; try assumption.
      * replace (b + (r + 1) - 1) with (b + r) by lia. congruence.
      * intros Hv. apply Hel in Hv.
        replace (b + (r + 1)) with (b + r + 1) by lia.
        apply elem_snoc; [lia |]. left. exact Hv.
      * intros Hv. replace (b + (r + 1)) with (b + r + 1) in Hv by lia.
        apply elem_snoc in Hv; [| lia]. destruct Hv as [Hv | Hv].
        -- apply Hel. exact Hv.
        -- exists (b + w - 1). split; [lia | congruence].
      * intros k Hk. apply Hfr. lia.
    + intros Hne. split; [unfold inb; lia |]. split; [| lia].
      unfold dedup_inv. vcgen. rewrite ?Eb, ?En. fold b w r.
      repeat split; try lia.
      * replace (b + (w + 1)) with (b + w + 1) by lia.
        apply ssorted_snoc; [lia | |].
        -- eapply ssorted_ext; [| exact Hss].
           intros k Hk. apply updm_ne. lia.
        -- rewrite updm_eq, updm_ne by lia. lia.
      * replace (b + (w + 1) - 1) with (b + w) by lia.
        replace (b + (r + 1) - 1) with (b + r) by lia.
        rewrite updm_eq. exact Hx.
      * intros Hv. replace (b + (w + 1)) with (b + w + 1) in Hv by lia.
        replace (b + (r + 1)) with (b + r + 1) by lia.
        apply elem_snoc in Hv; [| lia]. apply elem_snoc; [lia |].
        rewrite updm_eq, elem_updm_out in Hv by lia.
        destruct Hv as [Hv | Hv]; [left; apply Hel, Hv | right; congruence].
      * intros Hv. replace (b + (w + 1)) with (b + w + 1) by lia.
        replace (b + (r + 1)) with (b + r + 1) in Hv by lia.
        apply elem_snoc in Hv; [| lia]. apply elem_snoc; [lia |].
        rewrite updm_eq, elem_updm_out by lia.
        destruct Hv as [Hv | Hv]; [left; apply Hel, Hv | right; congruence].
      * intros k Hk. rewrite updm_ne by lia. apply Hfr. lia.
      * apply unch_updm; [lia | exact Hu].
  - (* exit *)
    intros s Hs Hge. unfold dedup_inv in Hs. unfold dedup_post. vcgen.
    destruct Hs as (Eb & En & Hw & Hr & Hss & Hlast & Hel & Hfr & Hu).
    replace (rg s rR) with (rg s0 rLen) in Hel by lia.
    repeat split; try lia; try assumption; intros Hv; apply Hel, Hv.
Qed.

End Proof.
