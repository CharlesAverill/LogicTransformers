(** * Unreachability, proved in a generated logic

    The program doubles: [x := 2 * x] on naturals. Every odd number is
    unreachable: no input produces it. Verscht and Kaminski's angelic
    strongest liberal post [aslp] and demonic strongest post [dsp] talk
    about exactly such states, and [Framework.Taxonomy] places their
    logics on the ⊥ face of the inverse program, with ⊥ read as
    "unreachable" ([RU]).

    Here the inverse-with-unreachability relation is the one atom of a
    core language, so the sixteen logics for it are generated as for any
    language, and the two triples below are derived with that logic's
    rules (the atom rule and consequence). [taxonomy_in_cube] then turns
    each derivation into their statement:

    - [aslp_example]: from [x ≤ 3], every final state is unreachable or
      at most 6: aslp(x ≤ 3) ⊆ (odd ∨ ≤ 6). Derived at the
      necessary-condition corner.
    - [dsp_example]: every even state up to 6 is reachable, and only
      from [x ≤ 3]: (even ∧ ≤ 6) ⊆ dsp(x ≤ 3). Derived at the Hoare
      corner.

    The necessary-condition record is built by complement, and the [dsp]
    correspondence needs "some predecessor exists" from "not
    unreachable", so both use [classic]. *)

From Stdlib Require Import Arith Lia.
From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Relational Verified Taxonomy.
From LogicTransformers.Core Require Import Kernel Rules.
From LogicTransformers.Examples Require Import Common.

(** ** The program and its inverse with unreachability *)

Definition dbl (s t : nat) : Prop := t = 2 * s.

(** The atom of the inverse language: [RU] for [dbl]. *)
Definition ru_sem (_ : unit) : option nat -> option nat -> Prop := RU dbl.

Notation prog := (KAct tt : kcom (option nat) unit).

Lemma kev_ru : forall o o', kev ru_sem prog o o' <-> RU dbl o o'.
Proof.
  intros o o'. split; [intros H; inversion H; subst; assumption |].
  intros H. apply KE_Act. exact H.
Qed.

Lemma unreachable_odd : forall t, ~ (exists s, dbl s t) -> Nat.Odd t.
Proof.
  intros t H. destruct (Nat.Even_or_Odd t) as [[m E] | O]; [| exact O].
  exfalso. apply H. exists m. exact E.
Qed.

Definition small (s : nat) : Prop := s <= 3.

(** ** aslp: every final state is unreachable or at most 6 *)

Definition oddOrSmall (t : nat) : Prop := Nat.Odd t \/ t <= 6.

Theorem aslp_derived :
  prov ru_sem (NCv ru_sem) (lift oddOrSmall True) prog (lift small True).
Proof.
  eapply nc_cons; [| apply nc_act | intros o H; exact H].
  intros [t |] [o' [Hr Hb]]; simpl in *; [| exact I].
  destruct o' as [s |]; simpl in *.
  - right. unfold dbl, small in *. lia.
  - left. apply unreachable_odd, Hr.
Qed.

(** The last four parts of [taxonomy_in_cube]: the inverse program. *)
Lemma inverse_corners : forall b c,
    (sub c (dsp dbl b) <->
       cvr (lift c False) (lift b False) Forward Plain Over (RU dbl)) /\
    (sub (aslp dbl b) c <->
       cvr (lift c True) (lift b True) Backward Plain Over (RU dbl)).
Proof.
  intros b c.
  destruct (taxonomy_in_cube dbl (fun _ => False) b c)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hdsp [_ [_ Haslp]]]]]]]]]]]]]]].
  split; assumption.
Qed.

Theorem aslp_example : sub (aslp dbl small) oddOrSmall.
Proof.
  apply (proj2 (inverse_corners small oddOrSmall)).
  pose proof (proj1 (nc_iff ru_sem (NCv ru_sem) _ _ _) aslp_derived) as V.
  intros o o' Hr Hq. apply (V o o'); [apply kev_ru, Hr | exact Hq].
Qed.

(** ** dsp: every even state up to 6 is reachable, and only from x <= 3 *)

Definition evenSmall (t : nat) : Prop := Nat.Even t /\ t <= 6.

Theorem dsp_derived :
  prov ru_sem (HLv ru_sem) (lift evenSmall False) prog (lift small False).
Proof.
  eapply hl_cons; [| apply hl_act | intros o H; exact H].
  intros [t |] Ht; simpl in *; [| contradiction].
  destruct Ht as [[m E] Hle].
  intros [s |] Hr; simpl in *.
  - unfold dbl, small in *. lia.
  - apply Hr. exists m. exact E.
Qed.

Theorem dsp_example : sub evenSmall (dsp dbl small).
Proof.
  apply (proj1 (inverse_corners small evenSmall)).
  pose proof (proj1 (hl_iff ru_sem (HLv ru_sem) _ _ _) dsp_derived) as V.
  intros o o' Hp Hr. apply (V o o' Hp), kev_ru, Hr.
Qed.
