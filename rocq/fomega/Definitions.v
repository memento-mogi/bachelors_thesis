From Stdlib Require Import List Relations.
From Fomega Require Export Syntax.
Require Import core unscoped.

Declare Scope fomega_scope.
Open Scope fomega_scope.

Declare Custom Entry fomega_ki.
Declare Custom Entry fomega_ty.
Declare Custom Entry fomega_tm.

(* Kinds *)
Notation "<{| K |}>" := K (K custom fomega_ki at level 99) : fomega_scope.

Notation "x" := x (in custom fomega_ki at level 0, x constr at level 0) : fomega_scope.
Notation "( K )" := K (in custom fomega_ki at level 0, K custom fomega_ki at level 99) : fomega_scope.
Notation "{ K }" := K (in custom fomega_ki at level 0, K constr at level 99, only parsing) : fomega_scope.
Notation "*" := KiStar (in custom fomega_ki at level 0) : fomega_scope.
Notation "K1 '~>' K2" := (KiArr K1 K2) (in custom fomega_ki at level 50, right associativity) : fomega_scope.

(* Types *)
Notation "<{{ T }}>" := T (T custom fomega_ty at level 99) : fomega_scope.

Notation "x" := x (in custom fomega_ty at level 0, x constr at level 0) : fomega_scope.
Notation "( T )" := T (in custom fomega_ty at level 0, T custom fomega_ty at level 99) : fomega_scope.
Notation "{ T }" := T (in custom fomega_ty at level 0, T constr at level 99, only parsing) : fomega_scope.
Notation "\:: K ',' T" := (TyAbs K T) (in custom fomega_ty at level 90, K custom fomega_ki at level 99, T custom fomega_ty at level 99) : fomega_scope.
Notation "T1 T2" := (TyApp T1 T2) (in custom fomega_ty at level 11, left associativity) : fomega_scope.
Notation "T1 -> T2" := (TyFun T1 T2) (in custom fomega_ty at level 50, right associativity) : fomega_scope.
Notation "-/:: K ',' T" := (TyForall K T) (in custom fomega_ty at level 90, K custom fomega_ki at level 99, T custom fomega_ty at level 99) : fomega_scope.
Notation "'Unit'" := TyUnit (in custom fomega_ty at level 0) : fomega_scope.

(* Terms *)
Notation "<{ t }>" := t (t custom fomega_tm at level 99) : fomega_scope.

Notation "x" := x (in custom fomega_tm at level 0, x constr at level 0) : fomega_scope.
Notation "( t )" := t (in custom fomega_tm at level 0, t custom fomega_tm at level 99) : fomega_scope.
Notation "{ t }" := t (in custom fomega_tm at level 0, t constr at level 99, only parsing) : fomega_scope.
Notation "\: T ',' t" := (TmAbs T t) (in custom fomega_tm at level 90, T custom fomega_ty at level 99, t custom fomega_tm at level 90) : fomega_scope.
Notation "t1 t2" := (TmApp t1 t2) (in custom fomega_tm at level 11, left associativity) : fomega_scope.
Notation "t [ T ]" := (TmTApp t T) (in custom fomega_tm at level 11, left associativity, T custom fomega_ty at level 0) : fomega_scope.
Notation "\:: K ',' t" := (TmTAbs K t) (in custom fomega_tm at level 90, K custom fomega_ki at level 99, t custom fomega_tm at level 90) : fomega_scope.
Notation "'unit'" := TmUnit (in custom fomega_tm at level 0) : fomega_scope.

Coercion TyVar : nat >-> Ty.
Coercion TmVar : nat >-> Tm.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{ \:T, t1 }>
  | v_tyabs : forall K t1,
      value <{ \::K , t1 }>
  | v_unit :
      value <{ unit }>
.

Definition tm_tm_betared (t v : Tm) : Tm :=
  subst_Tm TyVar (scons v TmVar) t.

Definition tm_ty_betared (t : Tm) (T : Ty) : Tm :=
  subst_Tm (scons T TyVar) TmVar t.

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
  | EV_TAppAbs : forall K t1 T,
      <{ (\::K, t1) [T] }> --> tm_ty_betared t1 T
  | EV_TApp : forall t1 t1' T,
         t1 --> t1' ->
         <{ t1[T] }> --> <{ t1'[T] }>

where "t '-->' t'" := (eval t t').

Inductive decl : Type :=
  | DTy (K : Ki)
  | DTm (T : Ty).

Definition context := list decl.

Definition tyshift_decl (d : decl) : decl :=
  match d with
  | DTy K => DTy K
  | DTm T => DTm (ren_Ty Datatypes.S T)
  end.

(* looking up a term variable *)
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

(* looking up a type variable *)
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

Definition push_tm (T : Ty) (G : context) : context :=
  DTm T :: G.

Definition push_ty (K : Ki) (G : context) : context :=
  DTy K :: map tyshift_decl G.

Notation "G ',:' T" := (push_tm T G)
  (at level 50, left associativity, T custom fomega_ty at level 49, format "G  ,:  T") : fomega_scope.
Notation "G ',::' K" := (push_ty K G)
  (at level 50, left associativity, K custom fomega_ki at level 99, format "G  ,::  K") : fomega_scope.

Reserved Notation "<[[ Gamma '|--' T '\in' K ]]>" (at level 0, Gamma at level 99, T custom fomega_ty, K custom fomega_ki).

Inductive kinding : context -> Ty -> Ki -> Prop :=
  | K_TVar : forall Gamma X K1,
      ty_lookup Gamma X = Some K1 ->
      <[[ Gamma |-- X \in K1 ]]>
  | K_Abs : forall Gamma T1 K1 K2,
      <[[ Gamma ,:: K1 |-- T1 \in K2 ]]> ->
      <[[ Gamma |-- \::K1, T1 \in K1 ~> K2 ]]>
  | K_App : forall Gamma T1 T2 K1 K2,
      <[[ Gamma |-- T1 \in K2 ~> K1 ]]> ->
      <[[ Gamma |-- T2 \in K2 ]]> ->
      <[[ Gamma |-- T1 T2 \in K1 ]]>
  | K_Arr : forall Gamma T1 T2,
      <[[ Gamma |-- T1 \in * ]]> ->
      <[[ Gamma |-- T2 \in * ]]> ->
      <[[ Gamma |-- T1 -> T2 \in * ]]>
  | K_All : forall Gamma T1 K1,
      <[[ Gamma ,:: K1 |-- T1 \in * ]]> ->
      <[[ Gamma |-- -/::K1, T1 \in * ]]>
  | K_Unit : forall Gamma,
      <[[ Gamma |-- Unit \in * ]]>
    where "<[[ Gamma '|--' T '\in' K ]]>" := (kinding Gamma T K) : fomega_scope.

Definition ty_ty_betared (T1 T2 : Ty) : Ty :=
  subst_Ty (scons T2 TyVar) T1.

Reserved Notation "T ==> T'" (at level 97).

Inductive type_par : Ty -> Ty -> Prop :=
  | TYPAR_Var : forall (X : nat),
      <{{ X }}> ==> <{{ X }}>
  | TYPAR_Unit :
      <{{ Unit }}> ==> <{{ Unit }}>
  | TYPAR_Abs : forall K1 T2 T2',
      T2 ==> T2' ->
      <{{ \::K1, T2 }}> ==> <{{ \::K1, T2' }}>
  | TYPAR_App : forall T1 T1' T2 T2',
      T1 ==> T1' ->
      T2 ==> T2' ->
      <{{ T1 T2 }}> ==> <{{ T1' T2' }}>
  | TYPAR_Red : forall K T1 T1' T2 T2' S,
      T1 ==> T1' ->
      T2 ==> T2' ->
      S = ty_ty_betared T1' T2' ->
      <{{ (\::K, T1) T2 }}> ==> S
  | TYPAR_Arr : forall T1 T1' T2 T2',
      T1 ==> T1' ->
      T2 ==> T2' ->
      <{{ T1 -> T2 }}> ==> <{{ T1' -> T2' }}>
  | TYPAR_All : forall K1 T2 T2',
      T2 ==> T2' ->
      <{{ -/::K1, T2 }}> ==> <{{ -/::K1, T2' }}>
where " T ==> T' " := (type_par T T') : fomega_scope.

(* multi-step parallel reduction *)
Notation "T ==>* T'" := (clos_refl_trans_1n Ty type_par T T') (at level 97) : fomega_scope.

Definition type_eq T1 T2 := clos_refl_sym_trans_1n Ty type_par T1 T2.

Notation "T1 === T2" := (type_eq T1 T2) (at level 99).

(* outermost type constructor *)
Inductive ty_form : Type :=
  | FFun
  | FAll (K : Ki)
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ _ -> _ }}> => Some FFun
  | <{{ -/::K, _ }}> => Some (FAll K)
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FFun
  | <{ \::K, _ }> => Some (FAll K)
  | <{ unit }> => Some FUnit
  | _ => None
  end.

Reserved Notation "<[ Gamma '|--' t '\in' T ]>" (at level 0, Gamma at level 99, t custom fomega_tm, T custom fomega_ty).

Inductive typing : context -> Tm -> Ty -> Prop :=
  | T_Var : forall Gamma x T1,
      tm_lookup Gamma x = Some T1 ->
      <[ Gamma |-- x \in T1 ]>
  | T_Abs : forall Gamma T1 T2 t1,
      <[[ Gamma |-- T1 \in * ]]> ->
      <[ Gamma ,: T1 |-- t1 \in T2 ]> ->
      <[ Gamma |-- \:T1, t1 \in T1 -> T2 ]>
  | T_App : forall Gamma t1 t2 T1 T2,
      <[ Gamma |-- t1 \in T1 -> T2 ]> ->
      <[ Gamma |-- t2 \in T1 ]> ->
      <[ Gamma |-- t1 t2 \in T2 ]>
  | T_TAbs : forall Gamma GammaS t1 K T1,
      <[ GammaS |-- t1 \in T1 ]> ->
      GammaS = Gamma ,:: K ->
      <[ Gamma |-- \::K, t1 \in -/::K, T1 ]>
  | T_TApp : forall Gamma t1 K T1 S T1', 
      <[ Gamma |-- t1 \in -/::K, T1 ]> ->
      T1' = ty_ty_betared T1 S ->
      <[[ Gamma |-- S \in K ]]> ->
      <[ Gamma |-- t1 [S] \in T1' ]>
  | T_Conv : forall Gamma t T1 T2,
      <[ Gamma |-- t \in T1 ]> ->
      T1 === T2 ->
      <[[ Gamma |-- T2 \in * ]]> ->
      <[ Gamma |-- t \in T2 ]>
  | T_Unit : forall Gamma,
      <[ Gamma |-- unit \in Unit ]>

    where "<[ Gamma '|--' t '\in' T ]>" := (typing Gamma t T) : fomega_scope.

Definition wf (Gamma : context) :=
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.

Ltac aunfold := unfold core.funcomp, unscoped.scons, unscoped.shift, unscoped.id.
Ltac asolve := simpl; asimpl; aunfold; simpl; try auto.
Ltac dauto := try (intros _x; destruct _x; auto). 
