(** * Verified translations into the core language

    A language enters the core through a translation [enc] of its
    programs into core programs over the same states. What has to be
    proved depends on which face of the cube the translation is used on:

    - [Translation]: the ordinary face. [tr_runs]: a program and its
      translation have the same terminating runs. Then every cube
      validity transfers ([tr_cvalid]).
    - [BotTranslation]: the nontermination face. It also needs
      [btr_div]: a program can diverge iff its translation can. Then
      every validity on the ⊥ face transfers ([btr_cvalid]).

    The core's atoms always terminate: divergence comes only from star.
    So a translation that hides a possibly-divergent loop inside an atom
    satisfies [tr_runs] but cannot prove [btr_div], and the ⊥ face is
    out of reach for it. Using the ⊥ face requires a [BotTranslation];
    the types enforce it.

    [withBot run div] builds a language's ⊥-face relation from its
    terminating runs and its divergence, with ⊥ absorbing, as
    [KernelBot.semKB] does for the core. *)

From LogicTransformers.Framework Require Import
  Language ProgramLogic Cube Relational.
From LogicTransformers.Core Require Import Kernel KernelBot.

Section Translation.

Context {Σ Act : Type} (act_sem : Act -> Σ -> Σ -> Prop).

(** A source language over the core's states: its programs, terminating
    runs, and divergence. *)
Variable prog : Type.
Variable run : prog -> Σ -> Σ -> Prop.
Variable div : prog -> Σ -> Prop.

(** The source language on the ordinary face. *)
Definition srcLang : Language := mkLanguage prog Σ run.

(** Terminating runs and divergence as one relation over [option Σ]. *)
Definition withBot (c : prog) (o o' : option Σ) : Prop :=
  match o, o' with
  | None, None => True
  | None, Some _ => False
  | Some s, Some s' => run c s s'
  | Some s, None => div c s
  end.

(** The source language on the ⊥ face. *)
Definition srcLangB : Language := mkLanguage prog (option Σ) withBot.

Record Translation := mkTranslation {
  tr_enc : prog -> kcom Σ Act;
  tr_runs : forall c s s', run c s s' <-> kev act_sem (tr_enc c) s s'
}.

Record BotTranslation := mkBotTranslation {
  btr : Translation;
  btr_div : forall c s, div c s <-> kdiv act_sem (tr_enc btr c) s
}.

(** The ordinary face: every validity transfers. *)
Theorem tr_cvalid : forall (T : Translation) d p a (P Q : Σ -> Prop) c,
    cvalid d p a (@mkTriple srcLang P c Q) <->
    cvalid d p a (@mkTriple (KLang act_sem) P (tr_enc T c) Q).
Proof.
  intros T d p a P Q c. rewrite !cvalid_cvr. simpl.
  split; apply cvr_transfer; intros s s'; rewrite (tr_runs T); tauto.
Qed.

(** The whole ⊥-face relation is preserved. *)
Lemma btr_semB : forall (T : BotTranslation) c o o',
    withBot c o o' <-> semKB act_sem (tr_enc (btr T) c) o o'.
Proof.
  intros T c [s |] [s' |]; simpl;
    [apply (tr_runs (btr T)) | apply (btr_div T) | tauto | tauto].
Qed.

(** The ⊥ face: every validity transfers, given divergence is
    preserved. *)
Theorem btr_cvalid : forall (T : BotTranslation) d p a
    (P Q : option Σ -> Prop) c,
    cvalid d p a (@mkTriple srcLangB P c Q) <->
    cvalid d p a (@mkTriple (KLangB act_sem) P (tr_enc (btr T) c) Q).
Proof.
  intros T d p a P Q c. rewrite !cvalid_cvr. simpl.
  split; apply cvr_transfer; intros o o'; rewrite (btr_semB T); tauto.
Qed.

End Translation.

Arguments srcLang {Σ} prog run.
Arguments srcLangB {Σ} prog run div.
Arguments withBot {Σ prog} run div.
Arguments Translation {Σ Act} act_sem prog run.
Arguments BotTranslation {Σ Act} act_sem prog run div.
Arguments mkTranslation {Σ Act act_sem prog run}.
Arguments mkBotTranslation {Σ Act act_sem prog run div}.
Arguments tr_enc {Σ Act act_sem prog run}.
Arguments btr {Σ Act act_sem prog run div}.
