(** * Binary search, proved rule by rule, with no annotations

    [BSearch.bsearch_spec] proves the search through the VC generator,
    which reads the loop invariant and variant off the decorated
    program. Here the program is the plain [bsearch], and the proof
    applies the generated total-correctness rules one by one:

    - [tc_asg] and [tc_load]: assignment and memory read, in the form
      [{Q[e/x]} x := e {Q}] (from [tc_act] and [tc_cons]);
    - [tc_if_wp]: the conditional (from [tc_if] and [tc_cons]);
    - [tc_seq], [tc_cons], and the variant rule [tc_while], which is
      given the invariant and the variant as arguments.

    [bsearch_spec_rules]: the same specification as [bsearch_spec],
    stated as a total-correctness triple from each starting state. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot.
From LogicTransformers.Examples.Mem Require Import
  Lang Rules VC Segments Prelude BSearch.

Local Open Scope Z_scope.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Notation tc := (tc N V).

(** ** Rules in weakest-precondition form *)

Lemma tc_asg : forall (Q : mstate -> Prop) x e,
    tc (fun s => Q (setr s x (aeval (rg s) e))) (MAct (MAsgn x e)) Q.
Proof.
  intros Q x e. eapply tc_cons; [| apply tc_act | intros s H; exact H].
  intros s H r' Hr. simpl in Hr. subst. exact H.
Qed.

Lemma tc_load : forall (Q : mstate -> Prop) x e,
    tc (fun s => inb N (aeval (rg s) e) /\
                 Q (setr s x (mm s (aeval (rg s) e))))
       (MAct (MLoad x e)) Q.
Proof.
  intros Q x e. eapply tc_cons; [| apply tc_act | intros s H; exact H].
  intros s [Hi HQ] r' Hr. simpl in Hr.
  destruct Hr as [[_ ->] | [Hn _]]; [exact HQ | contradiction].
Qed.

Lemma tc_if_wp : forall P1 P2 Q b c1 c2,
    tc P1 c1 Q -> tc P2 c2 Q ->
    tc (fun s => (beval (rg s) b -> P1 s) /\ (~ beval (rg s) b -> P2 s))
       (MIf b c1 c2) Q.
Proof.
  intros P1 P2 Q b c1 c2 H1 H2. apply tc_if.
  - eapply tc_cons; [| exact H1 | intros s H; exact H].
    intros s [[H _] Hb]. auto.
  - eapply tc_cons; [| exact H2 | intros s H; exact H].
    intros s [[_ H] Hb]. auto.
Qed.

(** ** The proof *)

(** A total-correctness triple from each starting state [s0]. The
    postcondition mentions [s0] because the answer is about the original
    memory. This is [spec N V bsearch (bsearch_pre N) bsearch_post],
    unfolded. *)
Theorem bsearch_spec_rules : forall s0, bsearch_pre N s0 ->
    tc (fun s => s = s0) bsearch (bsearch_post s0).
Proof.
  intros s0 (Hb & Hn & HN & Hs0).
  unfold bsearch, bsearch_d. cbn [erase].
  eapply tc_cons;
    [| eapply tc_seq; [apply tc_asg |];
       eapply tc_seq; [apply tc_asg |];
       eapply tc_seq;
         [ apply (tc_while N V (bsearch_inv s0)
                    (fun s => rg s rHi - rg s rLo))
         | eapply tc_cons;
             [| apply tc_if_wp;
                  [ eapply tc_seq;
                      [apply tc_load | apply tc_if_wp; apply tc_asg]
                  | apply tc_asg ]
              | intros s H; exact H ] ]
     | intros s H; exact H].
  - (* entry: lo := 0; hi := len establishes the invariant *)
    intros s ->. unfold bsearch_inv. vcgen.
    repeat split; try lia; intros k Hk; lia.
  - (* one iteration keeps the invariant and shrinks hi - lo *)
    intros w. eapply tc_cons;
      [| eapply tc_seq; [apply tc_asg |];
         eapply tc_seq; [apply tc_load |];
         apply tc_if_wp; apply tc_asg
       | intros s H; exact H].
    intros t (Ht & Hlt & Ew). subst w. unfold bsearch_inv in Ht. vcgen.
    destruct Ht as (Eb & En & Ek & Em & Hlo & Hhi & Hl & Hh).
    rewrite Eb, Ek, Em in *.
    set (b := rg s0 rB) in *. set (lo := rg t rLo) in *.
    set (hi := rg t rHi) in *.
    assert (Hm : lo <= (lo + hi) / 2 < hi).
    { split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound];
        lia. }
    split; [unfold inb; lia |]. split.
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
  - (* exit: the invariant and lo = hi give the answer *)
    intros s (Hs & Hge). unfold bsearch_inv in Hs. vcgen.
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

(** ** The same, as one triple, still rule by rule

    The search changes neither memory nor [b], [len], [key], so the
    invariant and the answer can be stated about the current state
    alone, and the per-state quantifier disappears. *)

Section Plain.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Over.

Notation tc := (tc N V).

(** The answer, about the final state. *)
Definition found (s : mstate) : Prop :=
  rg s rRes = 1 <-> elem (mm s) (rg s rB) (rg s rB + rg s rLen) (rg s rKey).

(** The invariant, about the current state: the key, if present, is in
    [[b + lo, b + hi)]. *)
Definition window (s : mstate) : Prop :=
  let b := rg s rB in let n := rg s rLen in let key := rg s rKey in
  let lo := rg s rLo in let hi := rg s rHi in let m := mm s in
  0 <= b /\ 0 <= n /\ b + n <= N /\ sorted m b (b + n) /\
  0 <= lo <= hi /\ hi <= n /\
  (forall k, b <= k < b + lo -> m k < key) /\
  (forall k, b + hi <= k < b + n -> key <= m k).

Theorem bsearch_total : tc (bsearch_pre N) bsearch found.
Proof.
  unfold bsearch, bsearch_d. cbn [erase].
  eapply tc_cons;
    [| eapply tc_seq; [apply tc_asg |];
       eapply tc_seq; [apply tc_asg |];
       eapply tc_seq;
         [ apply (tc_while N V window (fun s => rg s rHi - rg s rLo))
         | eapply tc_cons;
             [| apply tc_if_wp;
                  [ eapply tc_seq;
                      [apply tc_load | apply tc_if_wp; apply tc_asg]
                  | apply tc_asg ]
              | intros s H; exact H ] ]
     | intros s H; exact H].
  - (* entry *)
    intros s (Hb & Hn & HN & Hs). unfold window. vcgen.
    repeat split; try lia; try assumption; intros k Hk; lia.
  - (* one iteration *)
    intros w. eapply tc_cons;
      [| eapply tc_seq; [apply tc_asg |];
         eapply tc_seq; [apply tc_load |];
         apply tc_if_wp; apply tc_asg
       | intros s H; exact H].
    intros t (Ht & Hlt & Ew). subst w. unfold window in Ht. vcgen.
    destruct Ht as (Hb & Hn & HN & Hs & Hlo & Hhi & Hl & Hh).
    set (b := rg t rB) in *. set (lo := rg t rLo) in *.
    set (hi := rg t rHi) in *.
    assert (Hm : lo <= (lo + hi) / 2 < hi).
    { split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound];
        lia. }
    split; [unfold inb; lia |]. split.
    + intros Hx. split; [| lia]. unfold window. vcgen. fold b lo hi.
      repeat split; try lia; try assumption.
      intros k Hk. destruct (Z_lt_le_dec k (b + lo)); [apply Hl; lia |].
      apply Z.le_lt_trans with (mm t (b + (lo + hi) / 2));
        [apply Hs; lia | exact Hx].
    + intros Hx. split; [| lia]. unfold window. vcgen. fold b lo hi.
      repeat split; try lia; try assumption.
      intros k Hk.
      destruct (Z_lt_le_dec k (b + hi)); [| apply Hh; lia].
      apply Z.le_trans with (mm t (b + (lo + hi) / 2));
        [lia | apply Hs; lia].
  - (* exit *)
    intros s (Hw & Hge). unfold window in Hw. vcgen.
    destruct Hw as (Hb & Hn & HN & Hs & Hlo & Hhi & Hl & Hh).
    assert (Elh : rg s rLo = rg s rHi) by lia.
    split.
    + intros Hlt. split; [unfold inb; lia |]. split.
      * intros Heq. unfold found. vcgen. split; [intros _ | reflexivity].
        exists (rg s rB + rg s rLo). split; [lia | exact Heq].
      * intros Hne. unfold found. vcgen. split; [lia |].
        intros [k [Hk E]].
        assert (Hk0 : rg s rKey <= mm s (rg s rB + rg s rLo))
          by (apply Hh; lia).
        destruct (Z_lt_le_dec k (rg s rB + rg s rLo)) as [Hlt' | Hle'].
        -- specialize (Hl k ltac:(lia)). lia.
        -- assert (mm s (rg s rB + rg s rLo) <= mm s k)
             by (apply Hs; lia). lia.
    + intros Hge'. unfold found. vcgen. split; [lia |].
      intros [k [Hk E]]. specialize (Hl k ltac:(lia)). lia.
Qed.

End Plain.
