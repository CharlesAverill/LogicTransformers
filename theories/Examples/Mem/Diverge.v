(** * The off-by-one search can also loop forever

    The buggy binary search of [Mem.Bug] has a second bug. When the key
    is at most every element, the search keeps taking the [else] branch,
    [hi := mid], with [lo = 0]. Once [lo = hi] it reads [M[b + lo]], sets
    [hi := lo] again, and never leaves the loop: the guard is [lo <= hi]
    rather than [lo < hi].

    [bug_diverges]: from every state where the segment (and the cell
    after it) is in memory and the key is at most every element there,
    divergence is reachable. This is a triple of Mem's generated
    incorrectness logic on the nontermination face (IL⊥), whose
    postcondition is ⊥. The proof uses the IL⊥ rules for single states
    ([ilb_act], [ilb_assume], [ilb_seq], [ilb_choice_l], [ilb_choice_r],
    [ilb_cons]) and the coinvariant rule [ilb_diverge]: a set of states
    in which the guard holds and from which one iteration can always
    stay. *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Verified.
From LogicTransformers.Core Require Import Kernel KernelBot RulesBot.
From LogicTransformers.Examples.Mem Require Import Lang Prelude Bug.

Local Open Scope Z_scope.

Section Proof.

Variable N : Z.
Variable V : VLogic (KLangB (msem N)) Forward Plain Under.

Notation ilb := (provb (msem N) V).

(** ** IL⊥ rules for single states *)

Lemma ilb_act_pt : forall a s s', msem N a s s' ->
    ilb (fun o => o = Some s) (KAct a) (fun o => o = Some s').
Proof.
  intros a s s' H. eapply ilb_cons; [intros o Ho; exact Ho | apply ilb_act |].
  intros o ->. exists s. auto.
Qed.

Lemma ilb_assume_pt : forall (B : option mstate -> Prop) s, B s ->
    ilb (fun o => o = Some s) (KAssume B) (fun o => o = Some s).
Proof.
  intros B s H. eapply ilb_cons; [intros o Ho; exact Ho | apply ilb_assume |].
  intros o ->. auto.
Qed.

(** ⊥ stays ⊥: atoms and tests. *)
Lemma ilb_act_bot : forall a,
    ilb (fun o => o = None) (KAct a) (fun o => o = None).
Proof.
  intros a. eapply ilb_cons; [intros o Ho; exact Ho | apply ilb_act |].
  intros o ->. reflexivity.
Qed.

Lemma ilb_assume_bot : forall B,
    ilb (fun o => o = None) (KAssume B) (fun o => o = None).
Proof.
  intros B. eapply ilb_cons; [intros o Ho; exact Ho | apply ilb_assume |].
  intros o ->. reflexivity.
Qed.

(** ** The loop's coinvariant *)

(** [lo = 0], [hi] within the segment, the reads in bounds, and the key
    at most every element. *)
Definition stuck (s : mstate) : Prop :=
  rg s rLo = 0 /\ 0 <= rg s rHi <= rg s rLen /\
  0 <= rg s rB /\ rg s rB + rg s rLen < N /\
  forall k, rg s rB <= k <= rg s rB + rg s rLen -> rg s rKey <= mm s k.

Definition J (r : option mstate) : Prop :=
  match r with Some s => stuck s | None => False end.

(** One iteration from a stuck state: [hi := (0 + hi) / 2]. *)
Definition next (s : mstate) : mstate :=
  let m := (rg s rLo + rg s rHi) / 2 in
  setr (setr (setr s rMid m) rX (mm s (rg s rB + m))) rHi m.

Lemma body_step : forall s, stuck s ->
    ilb (fun o => o = Some (Some s)) (enc bug_body)
        (fun o => o = Some (Some (next s))).
Proof.
  intros s (Hlo & Hhi & Hb & HN & Hk).
  assert (Hm : 0 <= (rg s rLo + rg s rHi) / 2 <= rg s rHi).
  { rewrite Hlo. split; [apply Z.div_pos | apply Z.div_le_upper_bound];
      lia. }
  unfold bug_body. simpl enc.
  eapply ilb_seq; [apply ilb_act_pt; reflexivity |].
  eapply ilb_seq.
  - apply ilb_act_pt. simpl. cbn [upd Nat.eqb]. left.
    split; [unfold inb; lia | reflexivity].
  - apply ilb_choice_r. eapply ilb_seq.
    + apply ilb_assume_pt. simpl. cbn [upd Nat.eqb].
      specialize (Hk (rg s rB + (rg s rLo + rg s rHi) / 2) ltac:(lia)).
      lia.
    + apply ilb_act_pt. reflexivity.
Qed.

Lemma next_stuck : forall s, stuck s -> stuck (next s).
Proof.
  intros s (Hlo & Hhi & Hb & HN & Hk). unfold stuck, next.
  cbn [setr rg mm upd Nat.eqb]. rewrite Hlo in *.
  assert (0 <= (0 + rg s rHi) / 2 <= rg s rHi)
    by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
  repeat split; try lia. exact Hk.
Qed.

(** ** The whole program *)

Definition div_pre (s : mstate) : Prop :=
  0 <= rg s rB /\ 0 <= rg s rLen /\ rg s rB + rg s rLen < N /\
  forall k, rg s rB <= k <= rg s rB + rg s rLen -> rg s rKey <= mm s k.

Theorem bug_diverges : forall s0, div_pre s0 ->
    ilb (fun o => o = Some (Some s0)) (enc bsearch_bug) (fun o => o = None).
Proof.
  intros s0 (Hb & Hn & HN & Hk).
  set (s2 := setr (setr s0 rLo 0) rHi (rg s0 rLen)).
  unfold bsearch_bug. simpl enc at 1.
  (* lo := 0; hi := len *)
  eapply ilb_seq; [apply ilb_act_pt; reflexivity |].
  eapply ilb_seq; [apply ilb_act_pt; reflexivity |].
  eapply ilb_seq.
  - (* the loop diverges: [J] is a coinvariant containing [s2] *)
    apply (ilb_diverge (msem N) V J _ _ (Some s2)).
    + unfold J, stuck, s2. cbn [setr rg mm upd Nat.eqb].
      repeat split; try lia. exact Hk.
    + intros [s |] Hs; [| contradiction]. split.
      * destruct Hs as (Hlo & Hhi & _). simpl. lia.
      * exists (Some (next s)). split; [apply next_stuck, Hs |].
        apply body_step, Hs.
  - (* the tail keeps ⊥ *)
    unfold bug_tail. simpl enc. apply ilb_choice_r.
    eapply ilb_seq; [apply ilb_assume_bot | apply ilb_act_bot].
Qed.

End Proof.

(** ** The same, as one triple of sufficient incorrectness logic

    The theorem above needs one IL⊥ triple per starting state, because
    an IL precondition is existential: [ilb P c Q] only says each state
    of [Q] is reached from SOME state of [P]. The claim "every state of
    [div_pre] can loop forever" is what sufficient incorrectness logic
    with nontermination (SIL⊥, the corner [pre⊥ ⊇]) states directly:
    [P ⊆ pre⊥(Q)], every state of [P] has a run reaching [Q]. So here it
    is one plain triple, proved with the SIL⊥ rules and the coinvariant
    rule [silb_diverge]. *)

Section SIL.

Variable N : Z.
Variable VS : VLogic (KLangB (msem N)) Backward Plain Under.

Notation silb := (provb (msem N) VS).

(** [div_pre] on proper states. *)
Definition divP (o : option (option mstate)) : Prop :=
  match o with Some (Some s) => div_pre N s | _ => False end.

Theorem bug_diverges_sil :
  silb divP (enc bsearch_bug) (fun o => o = None).
Proof.
  unfold bsearch_bug. simpl enc at 1.
  eapply silb_cons;
    [| eapply silb_seq; [apply silb_act |];
       eapply silb_seq; [apply silb_act |];
       eapply silb_seq;
         [ apply (silb_diverge (msem N) VS (J N))
         | apply silb_bot ]
     | intros o H; exact H].
  - (* entry: lo := 0; hi := len reach a stuck state *)
    intros [[s |] |] Hs; simpl in Hs; try contradiction.
    destruct Hs as (Hb & Hn & HN & Hk).
    eexists. split; [reflexivity |].
    eexists. split; [reflexivity |].
    cbn [som J]. unfold stuck. cbn [setr rg mm upd Nat.eqb aeval].
    repeat split; try lia. exact Hk.
  - (* one iteration from a stuck state can stay stuck *)
    eapply silb_cons;
      [| eapply silb_seq; [apply silb_act |];
         eapply silb_seq; [apply silb_act |];
         apply silb_choice_r; eapply silb_seq;
           [apply silb_assume | apply silb_act]
       | intros o H; exact H].
    intros [[s |] |] Hs; simpl in Hs; try contradiction.
    pose proof Hs as (Hlo & Hhi & Hb & HN & Hk).
    assert (Hm : 0 <= (rg s rLo + rg s rHi) / 2 <= rg s rHi).
    { rewrite Hlo. split; [apply Z.div_pos | apply Z.div_le_upper_bound];
        lia. }
    eexists. split; [reflexivity |].
    eexists. split.
    + simpl. cbn [upd Nat.eqb aeval]. left.
      split; [unfold inb; lia | reflexivity].
    + simpl. cbn [upd Nat.eqb aeval]. split.
      * specialize (Hk (rg s rB + (rg s rLo + rg s rHi) / 2) ltac:(lia)).
        lia.
      * eexists. split; [reflexivity |]. exact (next_stuck N s Hs).
  - (* the guard holds in every stuck state *)
    intros [s |] Hs; [| contradiction].
    destruct Hs as (Hlo & Hhi & _). simpl. lia.
Qed.

End SIL.
