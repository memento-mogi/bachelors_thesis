From Stdlib Require Import List FunctionalExtensionality Relations.
From LF Require Export syntax unscoped.

Declare Scope lf_scope.
Open Scope lf_scope.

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
Notation "T1 -> T2" := (TyPi T1 (ren_Ty Datatypes.S T2)) (in custom lf_ty at level 50, right associativity) : lf_scope.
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

Definition ren_Ki (xi_Tm : nat -> nat) (K : Ki) : Ki :=
  subst_Ki (core.funcomp TmVar xi_Tm) K.


(* mutual induction principle for Ty and Tm *)
Scheme Ty_mut := Induction for Ty Sort Prop
with Tm_mut := Induction for Tm Sort Prop.

Combined Scheme Ty_Tm_mutind from Ty_mut, Tm_mut.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{ \:T, t1 }>
  | v_unit :
      value <{ unit }>
.

Definition tm_tm_betared (t v : Tm) : Tm :=
  subst_Tm (scons v TmVar) t.

Inductive eval : Tm -> Tm -> Prop :=
  | EV_AppAbs : forall T t v,
         value v ->
         <{ (\:T, t) v }> --> tm_tm_betared t v
  | EV_App1 : forall t1 t1' t2,
         t1 --> t1' ->
         <{ t1 t2 }> --> <{ t1' t2 }>
  | EV_App2 : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{ v1 t2 }> --> <{ v1  t2' }>

where "t '-->' t'" := (eval t t').

Definition ty_tm_betared (T : Ty) (t : Tm) : Ty :=
  subst_Ty (scons t TmVar) T.

Reserved Notation "t ==>tm t'" (at level 97).
Reserved Notation "T ==>ty T'" (at level 97).

Inductive tm_par : Tm -> Tm -> Prop :=
  | TMPAR_Var : forall (x : nat),
      <{ x }> ==>tm <{ x }>
  | TMPAR_Unit :
      <{ unit }> ==>tm <{ unit }>
  | TMPAR_Abs : forall T1 T1' t2 t2',
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      <{ \:T1, t2 }> ==>tm <{ \:T1', t2' }>
  | TMPAR_App : forall t1 t1' t2 t2',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      <{ t1 t2 }> ==>tm <{ t1' t2' }>
  | TMPAR_Red : forall T t1 t1' t2 t2' t',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      t' = tm_tm_betared t1' t2' ->
      <{ (\:T, t1) t2 }> ==>tm t'

with ty_par : Ty -> Ty -> Prop :=
  | TYPAR_Var : forall (X : nat),
      <{{ X }}> ==>ty <{{ X }}>
  | TYPAR_Unit :
      <{{ Unit }}> ==>ty <{{ Unit }}>
  | TYPAR_Pi : forall T1 T2 T1' T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ ||:T1, T2 }}> ==>ty <{{ ||:T1', T2' }}>
  | TYPAR_Abs : forall T1 T2 T1' T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ \:T1, T2 }}> ==>ty <{{ \:T1', T2' }}>
  | TYPAR_App : forall T1 T1' t2 t2',
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      <{{ T1 t2 }}> ==>ty <{{ T1' t2' }}>
  | TYPAR_Red : forall T T1 T1' t2 t2' S,
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      S = ty_tm_betared T1' t2' ->
      <{{ (\:T, T1) t2 }}> ==>ty S

where "t ==>tm t'" := (tm_par t t') : lf_scope
and " T ==>ty T' " := (ty_par T T') : lf_scope.

(* mutual induction principle for tm_par and ty_par *)
Scheme tm_par_mut := Minimality for tm_par Sort Prop
with ty_par_mut := Minimality for ty_par Sort Prop.

Combined Scheme tm_ty_par_mutind from tm_par_mut, ty_par_mut.

(* multi-step parallel reduction *)
Notation "t ==>*tm t'" := (clos_refl_trans_1n Tm tm_par t t') (at level 97) : lf_scope.
Notation "T ==>*ty T'" := (clos_refl_trans_1n Ty ty_par T T') (at level 97) : lf_scope.

(* equivalence *)
Definition tm_eq t1 t2 := clos_refl_sym_trans_1n Tm tm_par t1 t2.
Definition ty_eq T1 T2 := clos_refl_sym_trans_1n Ty ty_par T1 T2.

Notation "t1 ===tm t2" := (tm_eq t1 t2) (at level 99) : lf_scope.
Notation "T1 ===ty T2" := (ty_eq T1 T2) (at level 99) : lf_scope.

Reserved Notation "K ==>ki K'" (at level 97).

Inductive ki_par : Ki -> Ki -> Prop :=
  | KIPAR_Star :
      <{| * |}> ==>ki <{| * |}>
  | KIPAR_Pi : forall T1 K2 T1' K2',
      T1 ==>ty T1' ->
      K2 ==>ki K2' ->
      <{| Pi T1, K2 |}> ==>ki <{| Pi T1', K2' |}>

where "K ==>ki K'" := (ki_par K K') : lf_scope.

Notation "K ==>*ki K'" := (clos_refl_trans_1n Ki ki_par K K') (at level 97) : lf_scope.

Definition ki_eq := clos_refl_sym_trans_1n Ki ki_par.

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
  (at level 50, left associativity, T custom lf_ty at level 49, format "G  ,:  T") : lf_scope.
Notation "G ',::' K" := (push_ty K G)
  (at level 50, left associativity, K custom lf_ki at level 99, format "G  ,::  K") : lf_scope.

(* outermost type constructor *)
Inductive ty_form : Type :=
  | FPi
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ ||: _, _ }}> => Some FPi
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FPi
  | <{ unit }> => Some FUnit
  | _ => None
  end.

Reserved Notation "<[| Gamma '|--' K |]>" (at level 0, Gamma at level 99, K custom lf_ki).
Reserved Notation "<[[ Gamma '|--' T '\in' K ]]>" (at level 0, Gamma at level 99, T custom lf_ty, K custom lf_ki).
Reserved Notation "<[ Gamma '|--' t '\in' T ]>" (at level 0, Gamma at level 99, t custom lf_tm, T custom lf_ty).

(* well-formed kinds *)
Inductive wf_kind : context -> Ki -> Prop :=
  | WfK_Star : forall Gamma,
      <[| Gamma |-- * |]>
  | WfK_Pi : forall Gamma GammaS T K,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      <[| GammaS |-- K |]> ->
      <[| Gamma |-- Pi T, K |]>

with kinding : context -> Ty -> Ki -> Prop :=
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
      <[[ Gamma |-- \:T, S \in Pi T, K ]]>
  | K_App : forall Gamma S T t K K',
      <[[ Gamma |-- S \in Pi T, K ]]> ->
      <[ Gamma |-- t \in T ]> ->
      K' = ki_tm_betared K t ->
      <[[ Gamma |-- S t \in K' ]]>
  | K_Conv : forall Gamma T K J,
      <[[ Gamma |-- T \in K ]]> ->
      K ===ki J ->
      <[| Gamma |-- J |]> ->
      <[[ Gamma |-- T \in J ]]>
  | K_Unit : forall Gamma,
      <[[ Gamma |-- Unit \in * ]]>

with typing : context -> Tm -> Ty -> Prop :=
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

    where "<[| Gamma '|--' K |]>" := (wf_kind Gamma K) : lf_scope
    and "<[[ Gamma '|--' T '\in' K ]]>" := (kinding Gamma T K) : lf_scope
    and "<[ Gamma '|--' t '\in' T ]>" := (typing Gamma t T) : lf_scope.

(* mutual induction principle for wf_kind, kinding and typing *)
Scheme wf_kind_mut := Minimality for wf_kind Sort Prop
with kinding_mut := Minimality for kinding Sort Prop
with typing_mut := Minimality for typing Sort Prop.

Combined Scheme wf_kind_kinding_typing_mutind from wf_kind_mut, kinding_mut, typing_mut.

(* well-formed contexts: each declaration is checked in the context before it *)
Inductive wf_ctx : context -> Prop :=
  | WfC_Nil :
      wf_ctx nil
  | WfC_Ty : forall Gamma K,
      wf_ctx Gamma ->
      <[| Gamma |-- K |]> ->
      wf_ctx (Gamma ,:: K)
  | WfC_Tm : forall Gamma T,
      wf_ctx Gamma ->
      <[[ Gamma |-- T \in * ]]> ->
      wf_ctx (Gamma ,: T).

Ltac aunfold := unfold core.funcomp, unscoped.scons, unscoped.shift, unscoped.id.
Ltac asolve := simpl; asimpl; aunfold; simpl; try auto.
Ltac dauto := try (intros _x; destruct _x; auto).
