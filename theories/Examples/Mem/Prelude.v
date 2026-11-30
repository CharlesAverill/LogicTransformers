(** * Register names and concrete syntax for the Mem programs *)

From Stdlib Require Import ZArith List Lia.
From LogicTransformers.Examples.Mem Require Import Lang VC.
Import ListNotations.

(** Arguments and results *)
Notation rB := 0%nat (only parsing).     (* base of the data segment *)
Notation rLen := 1%nat (only parsing).   (* its length *)
Notation rN := 2%nat (only parsing).     (* dedup: the new length *)
Notation rKey := 3%nat (only parsing).   (* bsearch: the key *)
Notation rRes := 4%nat (only parsing).   (* bsearch: 1 if found, else 0 *)
Notation rQ := 16%nat (only parsing).    (* main: base of the queries *)
Notation rQLen := 18%nat (only parsing). (* main: number of queries *)
Notation rO := 17%nat (only parsing).    (* main: base of the answers *)

(** Locals *)
Notation rI := 5%nat (only parsing).
Notation rJ := 6%nat (only parsing).
Notation rX := 7%nat (only parsing).
Notation rY := 8%nat (only parsing).
Notation rC := 9%nat (only parsing).
Notation rW := 10%nat (only parsing).
Notation rR := 11%nat (only parsing).
Notation rLo := 12%nat (only parsing).
Notation rHi := 13%nat (only parsing).
Notation rMid := 14%nat (only parsing).
Notation rK := 15%nat (only parsing).

Declare Scope mem_scope.
Delimit Scope mem_scope with mem.

Notation "` x" := (AReg x) (at level 0, x at level 0) : mem_scope.
Notation "# n" := (ANum n%Z) (at level 0, n at level 0) : mem_scope.
Infix "+" := APlus : mem_scope.
Infix "-" := AMinus : mem_scope.
Infix "/" := ADiv : mem_scope.
Infix "==" := BEq (at level 70) : mem_scope.
Infix "<" := BLt : mem_scope.
Infix "<=" := BLe : mem_scope.

Notation "x ::= e" := (DAct (MAsgn x e)) (at level 75) : mem_scope.
Notation "x ::= 'M[' e ]" := (DAct (MLoad x e)) (at level 75) : mem_scope.
Notation "'M[' e ] ::= e'" := (DAct (MStore e e')) (at level 75)
  : mem_scope.
Notation "c1 ;; c2" := (DSeq c1 c2) (at level 80, right associativity)
  : mem_scope.
Notation "'IF' b 'THEN' c1 'ELSE' c2 'END'" := (DIf b c1 c2)
  (at level 85) : mem_scope.
Notation "'WHILE' b 'INV' I 'VAR' v 'DO' c 'END'" := (DWhile b I v c)
  (at level 85) : mem_scope.
Notation "'CALL' c 'SPEC' P Q" := (DCall c P Q) (at level 85, P at level 0,
  Q at level 0) : mem_scope.

(** A register outside a procedure's writes is unchanged by a call. *)
Ltac frame_reg H x :=
  let E := fresh "E" in
  assert (E := H x ltac:(cbv; intuition discriminate));
  cbn [setr rg upd Nat.eqb] in E.

(** Split conjunctions only, not equivalences. *)
Ltac splits := repeat match goal with |- _ /\ _ => split end.
