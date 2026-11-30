(** * Segments of memory

    Facts about a memory [m : Z -> Z] on a range [[lo, hi)]: sorted and
    strictly sorted segments, the segment as a list ([seg]) and
    permutations of it, membership ([elem]), and agreement outside a
    range ([unch]). These are facts about functions on integers; the
    program logic is not involved. *)

From Stdlib Require Import ZArith List Lia Permutation FinFun.
From LogicTransformers.Examples.Mem Require Import Lang.
Import ListNotations.

Local Open Scope Z_scope.

Definition sorted (m : Z -> Z) (lo hi : Z) : Prop :=
  forall k l, lo <= k <= l -> l < hi -> m k <= m l.

Definition ssorted (m : Z -> Z) (lo hi : Z) : Prop :=
  forall k l, lo <= k < l -> l < hi -> m k < m l.

Definition elem (m : Z -> Z) (lo hi v : Z) : Prop :=
  exists k, lo <= k < hi /\ m k = v.

(** [m'] agrees with [m] outside [[lo, hi)]. *)
Definition unch (m m' : Z -> Z) (lo hi : Z) : Prop :=
  forall k, ~ (lo <= k < hi) -> m' k = m k.

Definition zrange (lo hi : Z) : list Z :=
  map (fun i => lo + Z.of_nat i) (seq 0 (Z.to_nat (hi - lo))).

Definition seg (m : Z -> Z) (lo hi : Z) : list Z := map m (zrange lo hi).

Definition perm (m m' : Z -> Z) (lo hi : Z) : Prop :=
  Permutation (seg m lo hi) (seg m' lo hi).

(** ** Ranges *)

Lemma in_zrange : forall lo hi k, In k (zrange lo hi) <-> lo <= k < hi.
Proof.
  intros lo hi k. unfold zrange. rewrite in_map_iff. split.
  - intros [i [<- Hi]]. apply in_seq in Hi. lia.
  - intros H. exists (Z.to_nat (k - lo)). split; [lia |].
    apply in_seq. lia.
Qed.

Lemma nodup_zrange : forall lo hi, NoDup (zrange lo hi).
Proof.
  intros lo hi. unfold zrange. apply Injective_map_NoDup; [| apply seq_NoDup].
  intros i j E. lia.
Qed.

(** ** Permutations *)

Lemma perm_refl : forall m lo hi, perm m m lo hi.
Proof. intros. apply Permutation_refl. Qed.

Lemma perm_trans : forall m1 m2 m3 lo hi,
    perm m1 m2 lo hi -> perm m2 m3 lo hi -> perm m1 m3 lo hi.
Proof. intros. eapply Permutation_trans; eassumption. Qed.

Lemma seg_ext : forall m m' lo hi,
    (forall k, lo <= k < hi -> m k = m' k) -> seg m lo hi = seg m' lo hi.
Proof.
  intros m m' lo hi H. unfold seg. apply map_ext_in.
  intros k Hk. apply H, in_zrange, Hk.
Qed.

Lemma perm_ext : forall m m' lo hi,
    (forall k, lo <= k < hi -> m k = m' k) -> perm m m' lo hi.
Proof.
  intros m m' lo hi H. unfold perm. rewrite (seg_ext m m' lo hi H).
  apply Permutation_refl.
Qed.

Definition swap (m : Z -> Z) (p q : Z) : Z -> Z :=
  updm (updm m p (m q)) q (m p).

Lemma perm_swap : forall m lo hi p q, lo <= p < hi -> lo <= q < hi ->
    perm m (swap m p q) lo hi.
Proof.
  intros m lo hi p q Hp Hq.
  set (t := fun k => if Z.eqb k q then p else if Z.eqb k p then q else k).
  assert (Ht : forall k, swap m p q k = m (t k)).
  { intros k. unfold swap, updm, t.
    destruct (Z.eqb_spec k q), (Z.eqb_spec k p); subst; reflexivity. }
  assert (Hinv : forall k, t (t k) = k).
  { intros k. unfold t.
    destruct (Z.eqb_spec k q), (Z.eqb_spec k p); subst;
      repeat (rewrite Z.eqb_refl || match goal with
        | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
        end); lia. }
  assert (Hin : forall k, lo <= k < hi -> lo <= t k < hi).
  { intros k Hk. unfold t.
    destruct (Z.eqb_spec k q), (Z.eqb_spec k p); lia. }
  unfold perm, seg.
  replace (map (swap m p q) (zrange lo hi))
    with (map m (map t (zrange lo hi))).
  2:{ rewrite map_map. apply map_ext. intros k. symmetry. apply Ht. }
  apply Permutation_map, Permutation_sym, NoDup_Permutation.
  - apply Injective_map_NoDup; [| apply nodup_zrange].
    intros x y E. rewrite <- (Hinv x), <- (Hinv y), E. reflexivity.
  - apply nodup_zrange.
  - intros k. split.
    + intros Hk. apply in_map_iff in Hk as [x [<- Hx]].
      apply in_zrange in Hx. apply in_zrange, Hin, Hx.
    + intros Hk. apply in_map_iff. exists (t k). rewrite Hinv.
      split; [reflexivity |]. apply in_zrange in Hk. apply in_zrange, Hin, Hk.
Qed.

Lemma elem_seg : forall m lo hi v, elem m lo hi v <-> In v (seg m lo hi).
Proof.
  intros m lo hi v. unfold elem, seg. rewrite in_map_iff. split.
  - intros [k [Hk E]]. exists k. split; [exact E | apply in_zrange, Hk].
  - intros [k [E Hk]]. exists k. split; [apply in_zrange, Hk | exact E].
Qed.

Lemma perm_elem : forall m m' lo hi v, perm m m' lo hi ->
    elem m lo hi v <-> elem m' lo hi v.
Proof.
  intros m m' lo hi v H. rewrite !elem_seg. split; intros Hv.
  - eapply Permutation_in; eassumption.
  - eapply Permutation_in; [apply Permutation_sym |]; eassumption.
Qed.

(** ** Agreement outside a range *)

Lemma unch_refl : forall m lo hi, unch m m lo hi.
Proof. intros m lo hi k _. reflexivity. Qed.

Lemma unch_trans : forall m1 m2 m3 lo hi,
    unch m1 m2 lo hi -> unch m2 m3 lo hi -> unch m1 m3 lo hi.
Proof. intros m1 m2 m3 lo hi H1 H2 k Hk. rewrite H2, H1; auto. Qed.

Lemma unch_updm : forall m m' lo hi l v, lo <= l < hi ->
    unch m m' lo hi -> unch m (updm m' l v) lo hi.
Proof.
  intros m m' lo hi l v Hl H k Hk. rewrite updm_ne by lia. apply H, Hk.
Qed.

(** ** Insertion *)

(** Every element before position [j] is at most every element after
    it, up to [i]. *)
Definition cross (m : Z -> Z) (b j i : Z) : Prop :=
  forall k l, b <= k < b + j -> b + j < l <= b + i -> m k <= m l.

Lemma ins_swap : forall m b j i,
    0 < j <= i -> sorted m b (b + j) -> sorted m (b + j) (b + i + 1) ->
    cross m b j i -> m (b + j) < m (b + j - 1) ->
    let m' := swap m (b + j - 1) (b + j) in
    sorted m' b (b + (j - 1)) /\ sorted m' (b + (j - 1)) (b + i + 1) /\
    cross m' b (j - 1) i.
Proof.
  intros m b j i Hj Hs1 Hs2 Hc Hlt m'.
  assert (E : forall k, m' k =
    if Z.eqb k (b + j) then m (b + j - 1)
    else if Z.eqb k (b + j - 1) then m (b + j) else m k).
  { intros k. reflexivity. }
  split; [| split]; intros k l Hk Hl; rewrite !E;
    destruct (Z.eqb_spec k (b + j)), (Z.eqb_spec k (b + j - 1)),
             (Z.eqb_spec l (b + j)), (Z.eqb_spec l (b + j - 1));
    first [ lia | apply Hs1; lia | apply Hs2; lia | apply Hc; lia ].
Qed.

Lemma ins_done : forall m b j i,
    0 <= j <= i -> sorted m b (b + j) -> sorted m (b + j) (b + i + 1) ->
    cross m b j i -> (j = 0 \/ m (b + j - 1) <= m (b + j)) ->
    sorted m b (b + i + 1).
Proof.
  intros m b j i Hj Hs1 Hs2 Hc Hd k l Hk Hl.
  destruct (Z_lt_le_dec k (b + j)), (Z_lt_le_dec l (b + j)).
  - apply Hs1; lia.
  - destruct (Z.eq_dec l (b + j)) as [-> |].
    + destruct Hd as [Hd | Hd]; [lia |].
      transitivity (m (b + j - 1)); [apply Hs1; lia | exact Hd].
    + apply Hc; lia.
  - lia.
  - apply Hs2; lia.
Qed.

Lemma sorted_sub : forall m lo hi lo' hi', lo <= lo' -> hi' <= hi ->
    sorted m lo hi -> sorted m lo' hi'.
Proof. intros m lo hi lo' hi' H1 H2 H k l Hk Hl. apply H; lia. Qed.

Lemma sorted_ext : forall m m' lo hi,
    (forall k, lo <= k < hi -> m' k = m k) -> sorted m lo hi ->
    sorted m' lo hi.
Proof.
  intros m m' lo hi E H k l Hk Hl. rewrite !E by lia. apply H; lia.
Qed.

(** ** Membership *)

Lemma elem_empty : forall m lo hi v, hi <= lo -> ~ elem m lo hi v.
Proof. intros m lo hi v H [k [Hk _]]. lia. Qed.

Lemma elem_snoc : forall m lo hi v, lo <= hi ->
    elem m lo (hi + 1) v <-> elem m lo hi v \/ m hi = v.
Proof.
  intros m lo hi v H. split.
  - intros [k [Hk E]]. destruct (Z.eq_dec k hi) as [-> | Hne]; [auto |].
    left. exists k. split; [lia | exact E].
  - intros [[k [Hk E]] | E]; [exists k | exists hi]; split; auto; lia.
Qed.

Lemma elem_ext : forall m m' lo hi v,
    (forall k, lo <= k < hi -> m' k = m k) ->
    elem m lo hi v <-> elem m' lo hi v.
Proof.
  intros m m' lo hi v E. split; intros [k [Hk Ev]]; exists k;
    split; auto; [rewrite E | rewrite <- E]; auto.
Qed.

Lemma ssorted_snoc : forall m lo hi, lo < hi -> ssorted m lo hi ->
    m (hi - 1) < m hi -> ssorted m lo (hi + 1).
Proof.
  intros m lo hi H Hs Hl k l Hk Hl'.
  destruct (Z.eq_dec l hi) as [-> |]; [| apply Hs; lia].
  destruct (Z.eq_dec k (hi - 1)) as [-> | ]; [exact Hl |].
  transitivity (m (hi - 1)); [apply Hs; lia | exact Hl].
Qed.

Lemma ssorted_ext : forall m m' lo hi,
    (forall k, lo <= k < hi -> m' k = m k) -> ssorted m lo hi ->
    ssorted m' lo hi.
Proof.
  intros m m' lo hi E H k l Hk Hl. rewrite !E by lia. apply H; lia.
Qed.

(** Closing the trivial side conditions of the Mem proofs. *)
Ltac triv :=
  first [ lia | apply perm_refl | apply unch_refl
        | intros ? ? ? ?; lia
        | let k := fresh in let l := fresh in
          intros k l ? ?; assert (k = l) by lia; subst; lia ].

Lemma elem_updm_out : forall m lo hi l x v, ~ (lo <= l < hi) ->
    elem (updm m l x) lo hi v <-> elem m lo hi v.
Proof.
  intros m lo hi l x v H. symmetry. apply elem_ext. intros k Hk.
  apply updm_ne. lia.
Qed.

Lemma ssorted_sorted : forall m lo hi, ssorted m lo hi -> sorted m lo hi.
Proof.
  intros m lo hi H k l Hk Hl. destruct (Z.eq_dec k l) as [-> | ]; [lia |].
  apply Z.lt_le_incl, H; lia.
Qed.
