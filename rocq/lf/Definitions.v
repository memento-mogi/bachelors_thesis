From Stdlib Require Import Nat List FunctionalExtensionality Relations.
From LF Require Export Maps syntax unscoped.

Declare Scope lf_scope.
Open Scope lf_scope.
Notation "n =? m" := (Nat.eqb n m) : lf_scope.

Declare Custom Entry lf_ki.
Declare Custom Entry lf_ty.
Declare Custom Entry lf_tm.

(* Kinds *)
Notation "<{| K |}>" := K (K custom lf_ki at level 99) : lf_scope.

Notation "x" := x (in custom lf_ki at level 0, x constr at level 0) : lf_scope.
Notation "( K )" := K (in custom lf_ki at level 0, K custom lf_ki at level 99) : lf_scope.
Notation "{ K }" := K (in custom lf_ki at level 0, K constr at level 99, only parsing) : lf_scope.
Notation "*" := KiStar (in custom lf_ki at level 0) : lf_scope.
Notation "'Pi' T ',' K" := (KiPi T K) (in custom lf_ki at level 90, T custom lf_ty at level 99, K custom lf_ki at level 99) : lf_scope.

(* Types *)
Notation "<{{ T }}>" := T (T custom lf_ty at level 99) : lf_scope.

Notation "x" := x (in custom lf_ty at level 0, x constr at level 0) : lf_scope.
Notation "( T )" := T (in custom lf_ty at level 0, T custom lf_ty at level 99) : lf_scope.
Notation "{ T }" := T (in custom lf_ty at level 0, T constr at level 99, only parsing) : lf_scope.
Notation "||: T ',' S" := (TyPi T S) (in custom lf_ty at level 90, T custom lf_ty at level 99, S custom lf_ty at level 99) : lf_scope.
Notation "\: T ',' S" := (TyAbs T S) (in custom lf_ty at level 90, T custom lf_ty at level 99, S custom lf_ty at level 99) : lf_scope.
Notation "T t" := (TyTmApp T t) (in custom lf_ty at level 11, left associativity, t custom lf_tm at level 0) : lf_scope.
Notation "'Unit'" := TyUnit (in custom lf_ty at level 0) : lf_scope.

(* Terms *)
Notation "<{ t }>" := t (t custom lf_tm at level 99) : lf_scope.

Notation "x" := x (in custom lf_tm at level 0, x constr at level 0) : lf_scope.
Notation "( t )" := t (in custom lf_tm at level 0, t custom lf_tm at level 99) : lf_scope.
Notation "{ t }" := t (in custom lf_tm at level 0, t constr at level 99, only parsing) : lf_scope.
Notation "\: T ',' t" := (TmAbs T t) (in custom lf_tm at level 90, T custom lf_ty at level 99, t custom lf_tm at level 90) : lf_scope.
Notation "t1 t2" := (TmApp t1 t2) (in custom lf_tm at level 11, left associativity) : lf_scope.
Notation "'unit'" := TmUnit (in custom lf_tm at level 0) : lf_scope.

Coercion TyVar : nat >-> Ty.
Coercion TmVar : nat >-> Tm.

Definition ren_Ki (xi : nat -> nat) (K : Ki) : Ki :=
  subst_Ki (core.funcomp TmVar xi) K.

Definition sigma_tm_empty : nat -> Tm := fun n => TmVar n.
Definition sigma_tm_one (x: nat) (s: Tm) : nat -> Tm :=
  fun n => if n=?x then s else TmVar n.

Notation "'(' x '\->' s ')'" := (sigma_tm_one x s) (in custom lf_tm, x constr, s custom lf_tm, only parsing) : lf_scope.
Notation "'[' x ':=' s ']' K" := (subst_Ki (sigma_tm_one x s) K)
    (in custom lf_ki at level 5, K custom lf_ki at next level, right associativity) : lf_scope.
Notation "'[' x ':=' s ']' T" := (subst_Ty (sigma_tm_one x s) T)
    (in custom lf_ty at level 5, T custom lf_ty at next level, right associativity) : lf_scope.
Notation "'[' x ':=' s ']' t" := (subst_Tm (sigma_tm_one x s) t)
    (in custom lf_tm at level 5, t custom lf_tm at next level, right associativity) : lf_scope.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{\:T, t1}>
  | v_unit :
      value <{unit}>
.

Definition tm_tm_betared (t v : Tm) : Tm :=
  subst_Tm (scons v TmVar) t.

Inductive step : Tm -> Tm -> Prop :=
  | ST_AppAbs : forall T t v,
         value v ->
         <{(\:T, t) v}> --> tm_tm_betared t v
  | ST_App1 : forall t1 t1' t2,
         t1 --> t1' ->
         <{t1 t2}> --> <{t1' t2}>
  | ST_App2 : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{v1 t2}> --> <{v1  t2'}>

where "t '-->' t'" := (step t t').

Definition ty_tm_betared (T : Ty) (t : Tm) : Ty :=
  subst_Ty (scons t TmVar) T.

Reserved Notation "t1 ==>tm t2" (at level 97).
Reserved Notation "T1 ==>ty T2" (at level 97).

Inductive tm_eval_step : Tm -> Tm -> Prop :=
  | TMST_Var : forall (x : nat),
      <{x}> ==>tm <{x}>
  | TMST_Unit :
      <{unit}> ==>tm <{unit}>
  | TMST_Abs : forall T1 T2 t1 t1',
      T1 ==>ty T2 ->
      t1 ==>tm t1' ->
      <{\:T1, t1}> ==>tm <{\:T2, t1'}>
  | TMST_App : forall t1 t1' t2 t2',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      <{t1 t2}> ==>tm <{t1' t2'}>
  | TMST_Red : forall T t1 t1' t2 t2' t',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      t' = tm_tm_betared t1' t2' ->
      <{(\:T, t1) t2}> ==>tm t'

with ty_eval_step : Ty -> Ty -> Prop :=
  | TST_Var : forall (X : nat),
      <{{X}}> ==>ty <{{X}}>
  | TST_Unit :
      <{{Unit}}> ==>ty <{{Unit}}>
  | TST_Pi : forall T1 S1 T2 S2,
      T1 ==>ty T2 ->
      S1 ==>ty S2 ->
      <{{||:T1, S1}}> ==>ty <{{||:T2, S2}}>
  | TST_Abs : forall T1 S1 T2 S2,
      T1 ==>ty T2 ->
      S1 ==>ty S2 ->
      <{{\:T1, S1}}> ==>ty <{{\:T2, S2}}>
  | TST_App : forall T1 S1 t t',
      T1 ==>ty S1 ->
      t ==>tm t' ->
      <{{T1 t}}> ==>ty <{{S1 t'}}>
  | TST_Red : forall T S1 S2 t t' S,
      S1 ==>ty S2 ->
      t ==>tm t' ->
      S = ty_tm_betared S2 t' ->
      <{{(\:T, S1) t}}> ==>ty S

where "t1 ==>tm t2" := (tm_eval_step t1 t2) : lf_scope
and " T1 ==>ty T2 " := (ty_eval_step T1 T2) : lf_scope.

Scheme tm_eval_step_mut := Induction for tm_eval_step Sort Prop
with ty_eval_step_mut := Induction for ty_eval_step Sort Prop.

Combined Scheme tm_ty_eval_step_mutind from tm_eval_step_mut, ty_eval_step_mut.

(* multi-step evaluation: the reflexive-transitive closure of one-step evaluation *)
Notation "t1 ==>*tm t2" := (clos_refl_trans_1n Tm tm_eval_step t1 t2) (at level 97) : lf_scope.
Notation "T1 ==>*ty T2" := (clos_refl_trans_1n Ty ty_eval_step T1 T2) (at level 97) : lf_scope.

(* conversion: the equivalence closure of one-step evaluation *)
Definition tm_eq t1 t2 := clos_refl_sym_trans_1n Tm tm_eval_step t1 t2.
Definition ty_eq T1 T2 := clos_refl_sym_trans_1n Ty ty_eval_step T1 T2.

Notation "t1 ===tm t2" := (tm_eq t1 t2) (at level 99) : lf_scope.
Notation "T1 ===ty T2" := (ty_eq T1 T2) (at level 99) : lf_scope.

Reserved Notation "K1 ==>ki K2" (at level 97).

Inductive ki_eval_step : Ki -> Ki -> Prop :=
  | KST_Star :
      <{| * |}> ==>ki <{| * |}>
  | KST_Pi : forall T1 K1 T2 K2,
      T1 ==>ty T2 ->
      K1 ==>ki K2 ->
      <{| Pi T1, K1 |}> ==>ki <{| Pi T2, K2 |}>

where "K1 ==>ki K2" := (ki_eval_step K1 K2) : lf_scope.

Notation "K1 ==>*ki K2" := (clos_refl_trans_1n Ki ki_eval_step K1 K2) (at level 97) : lf_scope.

Definition ki_eq := clos_refl_sym_trans_1n Ki ki_eval_step.

Notation "K1 ===ki K2" := (ki_eq K1 K2) (at level 99) : lf_scope.

Definition ki_tm_betared (K : Ki) (t : Tm) : Ki :=
  subst_Ki (scons t TmVar) K.

(* shifting type variables by one  *)
Fixpoint tyshift_Ty (T : Ty) {struct T} : Ty :=
  match T with
  | TyVar X => TyVar (Datatypes.S X)
  | TyPi T1 T2 => TyPi (tyshift_Ty T1) (tyshift_Ty T2)
  | TyAbs T1 T2 => TyAbs (tyshift_Ty T1) (tyshift_Ty T2)
  | TyTmApp T1 t => TyTmApp (tyshift_Ty T1) (tyshift_Tm t)
  | TyUnit => TyUnit
  end
with tyshift_Tm (t : Tm) {struct t} : Tm :=
  match t with
  | TmVar x => TmVar x
  | TmAbs T t1 => TmAbs (tyshift_Ty T) (tyshift_Tm t1)
  | TmApp t1 t2 => TmApp (tyshift_Tm t1) (tyshift_Tm t2)
  | TmUnit => TmUnit
  end.

Fixpoint tyshift_Ki (K : Ki) : Ki :=
  match K with
  | KiStar => KiStar
  | KiPi T K' => KiPi (tyshift_Ty T) (tyshift_Ki K')
  end.

Inductive decl : Type :=
  | DTy (K : Ki)
  | DTm (T : Ty).

Definition context := list decl.

Definition tmshift_decl (d : decl) : decl :=
  match d with
  | DTy K => DTy (ren_Ki Datatypes.S K)
  | DTm T => DTm (ren_Ty Datatypes.S T)
  end.

Definition tyshift_decl (d : decl) : decl :=
  match d with
  | DTy K => DTy (tyshift_Ki K)
  | DTm T => DTm (tyshift_Ty T)
  end.

(* looking up a term variable: count the term declarations only *)
Fixpoint tm_lookup (G : context) (x : nat) : option Ty :=
  match G with
  | nil => None
  | DTm T :: G' =>
      match x with
      | 0 => Some T
      | Datatypes.S x' => tm_lookup G' x'
      end
  | DTy _ :: G' => tm_lookup G' x
  end.

(* looking up a type variable: count the type declarations only *)
Fixpoint ty_lookup (G : context) (X : nat) : option Ki :=
  match G with
  | nil => None
  | DTy K :: G' =>
      match X with
      | 0 => Some K
      | Datatypes.S X' => ty_lookup G' X'
      end
  | DTm _ :: G' => ty_lookup G' X
  end.

(* extending a context with a term declaration *)
Definition push_tm (T : Ty) (G : context) : context :=
  DTm (ren_Ty Datatypes.S T) :: map tmshift_decl G.

(* extending a context with a type declaration *)
Definition push_ty (K : Ki) (G : context) : context :=
  DTy (tyshift_Ki K) :: map tyshift_decl G.

Notation "G ',:' T" := (push_tm T G)
  (at level 50, left associativity, T custom lf_ty at level 99, format "G  ,:  T") : lf_scope.
Notation "G ',::' K" := (push_ty K G)
  (at level 50, left associativity, K custom lf_ki at level 99, format "G  ,::  K") : lf_scope.

Reserved Notation "<[[ Gamma '|--' T '\in' K ]]>" (at level 0, Gamma at level 99, T custom lf_ty, K custom lf_ki).
Reserved Notation "<[ Gamma '|--' t '\in' T ]>" (at level 0, Gamma at level 99, t custom lf_tm, T custom lf_ty).

Inductive has_kind : context -> Ty -> Ki -> Prop :=
  | K_Var : forall Gamma X K,
      ty_lookup Gamma X = Some K ->
      <[[ Gamma |-- X \in K ]]>
  | K_Pi : forall Gamma GammaS T S,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      <[[ GammaS |-- S \in * ]]> ->
      <[[ Gamma |-- ||:T, S \in * ]]>
  | K_Abs : forall Gamma GammaS T S K,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      <[[ GammaS |-- S \in K ]]> ->
      <[[ Gamma |-- \:T, S \in {KiPi T K} ]]>
  | K_App : forall Gamma S T t K K',
      <[[ Gamma |-- S \in {KiPi T K} ]]> ->
      <[ Gamma |-- t \in T ]> ->
      K' = ki_tm_betared K t ->
      <[[ Gamma |-- S t \in K' ]]>
  | K_Conv : forall Gamma T K J,
      <[[ Gamma |-- T \in K ]]> ->
      K ===ki J ->
      wf_kind Gamma J ->
      <[[ Gamma |-- T \in J ]]>
  | K_Unit : forall Gamma,
      <[[ Gamma |-- Unit \in * ]]>

with has_type : context -> Tm -> Ty -> Prop :=
  | T_Var : forall Gamma x T,
      tm_lookup Gamma x = Some T ->
      <[ Gamma |-- x \in T ]>
  | T_Abs : forall Gamma GammaS T S t1,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      <[ GammaS |-- t1 \in S ]> ->
      <[ Gamma |-- \:T, t1 \in ||:T, S ]>
  | T_App : forall Gamma t1 t2 T S S',
      <[ Gamma |-- t1 \in ||:T, S ]> ->
      <[ Gamma |-- t2 \in T ]> ->
      S' = ty_tm_betared S t2 ->
      <[ Gamma |-- t1 t2 \in S' ]>
  | T_Conv : forall Gamma t T S,
      <[ Gamma |-- t \in T ]> ->
      T ===ty S ->
      <[[ Gamma |-- S \in * ]]> ->
      <[ Gamma |-- t \in S ]>
  | T_Unit : forall Gamma,
      <[ Gamma |-- unit \in Unit ]>

(* well-formed kinds *)
with wf_kind : context -> Ki -> Prop :=
  | WfK_Star : forall Gamma,
      wf_kind Gamma KiStar
  | WfK_Pi : forall Gamma GammaS T K,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      wf_kind GammaS K ->
      wf_kind Gamma (KiPi T K)

    where "<[ Gamma '|--' t '\in' T ]>" := (has_type Gamma t T) : lf_scope
    and "<[[ Gamma '|--' T '\in' K ]]>" := (has_kind Gamma T K) : lf_scope.

Scheme has_kind_mut := Induction for has_kind Sort Prop
with has_type_mut := Induction for has_type Sort Prop
with wf_kind_mut := Induction for wf_kind Sort Prop.

Combined Scheme has_kind_has_type_wf_kind_mutind from has_kind_mut, has_type_mut, wf_kind_mut.

(* well-formed contexts: each declaration is checked in the context before it *)
Inductive wf_ctx : context -> Prop :=
  | WfC_Nil :
      wf_ctx nil
  | WfC_Ty : forall Gamma K,
      wf_ctx Gamma ->
      wf_kind Gamma K ->
      wf_ctx (Gamma ,:: K)
  | WfC_Tm : forall Gamma T,
      wf_ctx Gamma ->
      <[[ Gamma |-- T \in * ]]> ->
      wf_ctx (Gamma ,: T).

Ltac aunfold := unfold core.funcomp, unscoped.scons, unscoped.shift, unscoped.id.
Ltac asolve := simpl; asimpl; aunfold; simpl; try auto.
Ltac dauto := try (intros _x; destruct _x; auto).
