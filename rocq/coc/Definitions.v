From Stdlib Require Import List FunctionalExtensionality Relations.
From CoC Require Export syntax unscoped.

Declare Scope coc_scope.
Open Scope coc_scope.

Declare Custom Entry coc_ki.
Declare Custom Entry coc_ty.
Declare Custom Entry coc_tm.

(* Kinds *)
Notation "<{| K |}>" := K (K custom coc_ki at level 99) : coc_scope.

Notation "x" := x (in custom coc_ki at level 0, x constr at level 0) : coc_scope.
Notation "( K )" := K (in custom coc_ki at level 0, K custom coc_ki at level 99) : coc_scope.
Notation "{ K }" := K (in custom coc_ki at level 0, K constr at level 99, only parsing) : coc_scope.
Notation "*" := KiStar (in custom coc_ki at level 0) : coc_scope.
Notation "'Pi' T ',' K" := (KiPi T K) (in custom coc_ki at level 90, T custom coc_ty at level 99, K custom coc_ki at level 99) : coc_scope.
Notation "'Pi' '::' K1 ',' K2" := (KiTPi K1 K2) (in custom coc_ki at level 90, K1 custom coc_ki at level 99, K2 custom coc_ki at level 99) : coc_scope.
Notation "K1 '~>' K2" := (KiTPi K1 (ren_Ki Datatypes.S id K2)) (in custom coc_ki at level 50, right associativity) : coc_scope.

(* Types *)
Notation "<{{ T }}>" := T (T custom coc_ty at level 99) : coc_scope.

Notation "x" := x (in custom coc_ty at level 0, x constr at level 0) : coc_scope.
Notation "( T )" := T (in custom coc_ty at level 0, T custom coc_ty at level 99) : coc_scope.
Notation "{ T }" := T (in custom coc_ty at level 0, T constr at level 99, only parsing) : coc_scope.
Notation "||: T ',' S" := (TyPi T S) (in custom coc_ty at level 90, T custom coc_ty at level 99, S custom coc_ty at level 99) : coc_scope.
Notation "\: T ',' S" := (TyAbs T S) (in custom coc_ty at level 90, T custom coc_ty at level 99, S custom coc_ty at level 99) : coc_scope.
Notation "T t" := (TyTmApp T t) (in custom coc_ty at level 11, left associativity, t custom coc_tm at level 0) : coc_scope.
Notation "-/:: K ',' T" := (TyForall K T) (in custom coc_ty at level 90, K custom coc_ki at level 99, T custom coc_ty at level 99) : coc_scope.
Notation "\:: K ',' T" := (TyTAbs K T) (in custom coc_ty at level 90, K custom coc_ki at level 99, T custom coc_ty at level 99) : coc_scope.
Notation "T1 [ T2 ]" := (TyTApp T1 T2) (in custom coc_ty at level 11, left associativity, T2 custom coc_ty at level 0) : coc_scope.
Notation "T1 -> T2" := (TyPi T1 (ren_Ty id Datatypes.S T2)) (in custom coc_ty at level 50, right associativity) : coc_scope.
Notation "'Unit'" := TyUnit (in custom coc_ty at level 0) : coc_scope.

(* Terms *)
Notation "<{ t }>" := t (t custom coc_tm at level 99) : coc_scope.

Notation "x" := x (in custom coc_tm at level 0, x constr at level 0) : coc_scope.
Notation "( t )" := t (in custom coc_tm at level 0, t custom coc_tm at level 99) : coc_scope.
Notation "{ t }" := t (in custom coc_tm at level 0, t constr at level 99, only parsing) : coc_scope.
Notation "\: T ',' t" := (TmAbs T t) (in custom coc_tm at level 90, T custom coc_ty at level 99, t custom coc_tm at level 90) : coc_scope.
Notation "t1 t2" := (TmApp t1 t2) (in custom coc_tm at level 11, left associativity) : coc_scope.
Notation "\:: K ',' t" := (TmTAbs K t) (in custom coc_tm at level 90, K custom coc_ki at level 99, t custom coc_tm at level 90) : coc_scope.
Notation "t [ T ]" := (TmTApp t T) (in custom coc_tm at level 11, left associativity, T custom coc_ty at level 0) : coc_scope.
Notation "'unit'" := TmUnit (in custom coc_tm at level 0) : coc_scope.

Coercion TyVar : nat >-> Ty.
Coercion TmVar : nat >-> Tm.

(* mutual induction principle for Ki, Ty and Tm *)
Scheme Ki_mut := Induction for Ki Sort Prop
with Ty_mut := Induction for Ty Sort Prop
with Tm_mut := Induction for Tm Sort Prop.

Combined Scheme Ki_Ty_Tm_mutind from Ki_mut, Ty_mut, Tm_mut.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{ \:T, t1 }>
  | v_tyabs : forall K t1,
      value <{ \::K, t1 }>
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
         <{ t1 [T] }> --> <{ t1' [T] }>

where "t '-->' t'" := (eval t t').

Definition ty_tm_betared (T : Ty) (t : Tm) : Ty :=
  subst_Ty TyVar (scons t TmVar) T.

Definition ty_ty_betared (T1 T2 : Ty) : Ty :=
  subst_Ty (scons T2 TyVar) TmVar T1.

Reserved Notation "t ==>tm t'" (at level 97).
Reserved Notation "T ==>ty T'" (at level 97).
Reserved Notation "K ==>ki K'" (at level 97).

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
  | TMPAR_TAbs : forall K1 K1' t2 t2',
      K1 ==>ki K1' ->
      t2 ==>tm t2' ->
      <{ \::K1, t2 }> ==>tm <{ \::K1', t2' }>
  | TMPAR_TApp : forall t1 t1' T2 T2',
      t1 ==>tm t1' ->
      T2 ==>ty T2' ->
      <{ t1 [T2] }> ==>tm <{ t1' [T2'] }>
  | TMPAR_TRed : forall K t1 t1' T2 T2' t',
      t1 ==>tm t1' ->
      T2 ==>ty T2' ->
      t' = tm_ty_betared t1' T2' ->
      <{ (\::K, t1) [T2] }> ==>tm t'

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
  | TYPAR_All : forall K1 K1' T2 T2',
      K1 ==>ki K1' ->
      T2 ==>ty T2' ->
      <{{ -/::K1, T2 }}> ==>ty <{{ -/::K1', T2' }}>
  | TYPAR_TAbs : forall K1 K1' T2 T2',
      K1 ==>ki K1' ->
      T2 ==>ty T2' ->
      <{{ \::K1, T2 }}> ==>ty <{{ \::K1', T2' }}>
  | TYPAR_TApp : forall T1 T1' T2 T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ T1 [T2] }}> ==>ty <{{ T1' [T2'] }}>
  | TYPAR_TRed : forall K T1 T1' T2 T2' S,
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      S = ty_ty_betared T1' T2' ->
      <{{ (\::K, T1) [T2] }}> ==>ty S

with ki_par : Ki -> Ki -> Prop :=
  | KIPAR_Star :
      <{| * |}> ==>ki <{| * |}>
  | KIPAR_Pi : forall T1 K2 T1' K2',
      T1 ==>ty T1' ->
      K2 ==>ki K2' ->
      <{| Pi T1, K2 |}> ==>ki <{| Pi T1', K2' |}>
  | KIPAR_TPi : forall K1 K1' K2 K2',
      K1 ==>ki K1' ->
      K2 ==>ki K2' ->
      <{| Pi :: K1, K2 |}> ==>ki <{| Pi :: K1', K2' |}>

where "t ==>tm t'" := (tm_par t t') : coc_scope
and " T ==>ty T' " := (ty_par T T') : coc_scope
and "K ==>ki K'" := (ki_par K K') : coc_scope.

(* mutual induction principle for tm_par, ty_par and ki_par *)
Scheme tm_par_mut := Minimality for tm_par Sort Prop
with ty_par_mut := Minimality for ty_par Sort Prop
with ki_par_mut := Minimality for ki_par Sort Prop.

Combined Scheme tm_ty_ki_par_mutind from tm_par_mut, ty_par_mut, ki_par_mut.

(* multi-step parallel reduction *)
Notation "t ==>*tm t'" := (clos_refl_trans_1n Tm tm_par t t') (at level 97) : coc_scope.
Notation "T ==>*ty T'" := (clos_refl_trans_1n Ty ty_par T T') (at level 97) : coc_scope.
Notation "K ==>*ki K'" := (clos_refl_trans_1n Ki ki_par K K') (at level 97) : coc_scope.

(* conversion *)
Definition tm_eq t1 t2 := clos_refl_sym_trans_1n Tm tm_par t1 t2.
Definition ty_eq T1 T2 := clos_refl_sym_trans_1n Ty ty_par T1 T2.
Definition ki_eq K1 K2 := clos_refl_sym_trans_1n Ki ki_par K1 K2.

Notation "t1 ===tm t2" := (tm_eq t1 t2) (at level 99) : coc_scope.
Notation "T1 ===ty T2" := (ty_eq T1 T2) (at level 99) : coc_scope.
Notation "K1 ===ki K2" := (ki_eq K1 K2) (at level 99) : coc_scope.

Definition ki_tm_betared (K : Ki) (t : Tm) : Ki :=
  subst_Ki TyVar (scons t TmVar) K.

Definition ki_ty_betared (K : Ki) (T : Ty) : Ki :=
  subst_Ki (scons T TyVar) TmVar K.

Inductive decl : Type :=
  | DTy (K : Ki)
  | DTm (T : Ty).

Definition context := list decl.

Definition tmshift_decl (d : decl) : decl :=
  match d with
  | DTy K => DTy (ren_Ki id Datatypes.S K)
  | DTm T => DTm (ren_Ty id Datatypes.S T)
  end.

Definition tyshift_decl (d : decl) : decl :=
  match d with
  | DTy K => DTy (ren_Ki Datatypes.S id K)
  | DTm T => DTm (ren_Ty Datatypes.S id T)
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
  DTm (ren_Ty id Datatypes.S T) :: map tmshift_decl G.

Definition push_ty (K : Ki) (G : context) : context :=
  DTy (ren_Ki Datatypes.S id K) :: map tyshift_decl G.

Notation "G ',:' T" := (push_tm T G)
  (at level 50, left associativity, T custom coc_ty at level 49, format "G  ,:  T") : coc_scope.
Notation "G ',::' K" := (push_ty K G)
  (at level 50, left associativity, K custom coc_ki at level 99, format "G  ,::  K") : coc_scope.

Inductive ty_form : Type :=
  | FPi
  | FAll
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ ||: _, _ }}> => Some FPi
  | <{{ -/:: _, _ }}> => Some FAll
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FPi
  | <{ \::_, _ }> => Some FAll
  | <{ unit }> => Some FUnit
  | _ => None
  end.

Reserved Notation "<[| Gamma '|--' K |]>" (at level 0, Gamma at level 99, K custom coc_ki).
Reserved Notation "<[[ Gamma '|--' T '\in' K ]]>" (at level 0, Gamma at level 99, T custom coc_ty, K custom coc_ki).
Reserved Notation "<[ Gamma '|--' t '\in' T ]>" (at level 0, Gamma at level 99, t custom coc_tm, T custom coc_ty).

(* well-formed kinds *)
Inductive wf_kind : context -> Ki -> Prop :=
  | WfK_Star : forall Gamma,
      <[| Gamma |-- * |]>
  | WfK_Pi : forall Gamma GammaS T K,
      <[[ Gamma |-- T \in * ]]> ->
      GammaS = Gamma ,: T ->
      <[| GammaS |-- K |]> ->
      <[| Gamma |-- Pi T, K |]>
  | WfK_TPi : forall Gamma GammaS K K',
      <[| Gamma |-- K |]> ->
      GammaS = Gamma ,:: K ->
      <[| GammaS |-- K' |]> ->
      <[| Gamma |-- Pi :: K, K' |]>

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
  | K_All : forall Gamma GammaS K T,
      <[| Gamma |-- K |]> ->
      GammaS = Gamma ,:: K ->
      <[[ GammaS |-- T \in * ]]> ->
      <[[ Gamma |-- -/::K, T \in * ]]>
  | K_TAbs : forall Gamma GammaS K T K',
      <[| Gamma |-- K |]> ->
      GammaS = Gamma ,:: K ->
      <[[ GammaS |-- T \in K' ]]> ->
      <[[ Gamma |-- \::K, T \in Pi :: K, K' ]]>
  | K_TApp : forall Gamma S T K K' K'',
      <[[ Gamma |-- S \in Pi :: K, K' ]]> ->
      <[[ Gamma |-- T \in K ]]> ->
      K'' = ki_ty_betared K' T ->
      <[[ Gamma |-- S [T] \in K'' ]]>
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
  | T_TAbs : forall Gamma GammaS K T t1,
      <[| Gamma |-- K |]> ->
      GammaS = Gamma ,:: K ->
      <[ GammaS |-- t1 \in T ]> ->
      <[ Gamma |-- \::K, t1 \in -/::K, T ]>
  | T_TApp : forall Gamma t1 K T S T',
      <[ Gamma |-- t1 \in -/::K, T ]> ->
      <[[ Gamma |-- S \in K ]]> ->
      T' = ty_ty_betared T S ->
      <[ Gamma |-- t1 [S] \in T' ]>
  | T_Conv : forall Gamma t T S,
      <[ Gamma |-- t \in T ]> ->
      T ===ty S ->
      <[[ Gamma |-- S \in * ]]> ->
      <[ Gamma |-- t \in S ]>
  | T_Unit : forall Gamma,
      <[ Gamma |-- unit \in Unit ]>

    where "<[| Gamma '|--' K |]>" := (wf_kind Gamma K) : coc_scope
    and "<[[ Gamma '|--' T '\in' K ]]>" := (kinding Gamma T K) : coc_scope
    and "<[ Gamma '|--' t '\in' T ]>" := (typing Gamma t T) : coc_scope.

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
