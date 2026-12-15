From Stdlib Require Import List FunctionalExtensionality Relations.
From CoCSumProd Require Export syntax unscoped.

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
Notation "'L' K" := (KiList K) (in custom coc_ki at level 40, K custom coc_ki at level 40) : coc_scope.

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
Notation "T1 ⟦ T2 ⟧" := (TyListApp T1 T2) (in custom coc_ty at level 11, left associativity, T2 custom coc_ty at level 99) : coc_scope.
Notation "T1 -> T2" := (TyPi T1 (ren_Ty id Datatypes.S T2)) (in custom coc_ty at level 50, right associativity) : coc_scope.
Notation "'Prod' T" := (TyProd T) (in custom coc_ty at level 10, T custom coc_ty at level 0) : coc_scope.
Notation "'Sum' T" := (TySum T) (in custom coc_ty at level 10, T custom coc_ty at level 0) : coc_scope.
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
Notation "'tuple' ts" := (TmTuple ts) (in custom coc_tm at level 10, ts constr at level 0) : coc_scope.
Notation "'proj' i t" := (TmProj i t) (in custom coc_tm at level 10, i constr at level 0, t custom coc_tm at level 0) : coc_scope.
Notation "'inj' i t" := (TmInj i t) (in custom coc_tm at level 10, i constr at level 0, t custom coc_tm at level 0) : coc_scope.
Notation "'case' t 'of' ts" := (TmCase t ts) (in custom coc_tm at level 90, t custom coc_tm at level 99, ts constr at level 0) : coc_scope.
Notation "'unit'" := TmUnit (in custom coc_tm at level 0) : coc_scope.

Coercion TyVar : nat >-> Ty.
Coercion TmVar : nat >-> Tm.

(* mutual nested induction principle for Ki, Ty and Tm (list arguments carry IHs) *)
Section Ki_Ty_Tm_ind2.
  Variable P_Ki : Ki -> Prop.
  Variable P_Ty : Ty -> Prop.
  Variable P_Tm : Tm -> Prop.

  Hypothesis H_KiStar : P_Ki KiStar.
  Hypothesis H_KiPi : forall T : Ty, P_Ty T -> forall K : Ki, P_Ki K -> P_Ki (KiPi T K).
  Hypothesis H_KiTPi : forall K1 : Ki, P_Ki K1 -> forall K2 : Ki, P_Ki K2 -> P_Ki (KiTPi K1 K2).
  Hypothesis H_KiList : forall K : Ki, P_Ki K -> P_Ki (KiList K).
  Hypothesis H_TyVar : forall n : nat, P_Ty (TyVar n).
  Hypothesis H_TyPi : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyPi T1 T2).
  Hypothesis H_TyAbs : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyAbs T1 T2).
  Hypothesis H_TyTmApp : forall T1 : Ty, P_Ty T1 -> forall t : Tm, P_Tm t -> P_Ty (TyTmApp T1 t).
  Hypothesis H_TyForall : forall K : Ki, P_Ki K -> forall T : Ty, P_Ty T -> P_Ty (TyForall K T).
  Hypothesis H_TyTAbs : forall K : Ki, P_Ki K -> forall T : Ty, P_Ty T -> P_Ty (TyTAbs K T).
  Hypothesis H_TyTApp : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyTApp T1 T2).
  Hypothesis H_TyList : forall l : list Ty, Forall P_Ty l -> P_Ty (TyList l).
  Hypothesis H_TyListApp : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyListApp T1 T2).
  Hypothesis H_TyProd : forall T : Ty, P_Ty T -> P_Ty (TyProd T).
  Hypothesis H_TySum : forall T : Ty, P_Ty T -> P_Ty (TySum T).
  Hypothesis H_TyUnit : P_Ty TyUnit.
  Hypothesis H_TmVar : forall n : nat, P_Tm (TmVar n).
  Hypothesis H_TmAbs : forall T : Ty, P_Ty T -> forall t1 : Tm, P_Tm t1 -> P_Tm (TmAbs T t1).
  Hypothesis H_TmApp : forall t1 : Tm, P_Tm t1 -> forall t2 : Tm, P_Tm t2 -> P_Tm (TmApp t1 t2).
  Hypothesis H_TmTAbs : forall K : Ki, P_Ki K -> forall t1 : Tm, P_Tm t1 -> P_Tm (TmTAbs K t1).
  Hypothesis H_TmTApp : forall t1 : Tm, P_Tm t1 -> forall T : Ty, P_Ty T -> P_Tm (TmTApp t1 T).
  Hypothesis H_TmTuple : forall l : list Tm, Forall P_Tm l -> P_Tm (TmTuple l).
  Hypothesis H_TmProj : forall (n : nat) (t : Tm), P_Tm t -> P_Tm (TmProj n t).
  Hypothesis H_TmInj : forall (n : nat) (t : Tm), P_Tm t -> P_Tm (TmInj n t).
  Hypothesis H_TmCase : forall t : Tm, P_Tm t -> forall l : list Tm, Forall P_Tm l -> P_Tm (TmCase t l).
  Hypothesis H_TmUnit : P_Tm TmUnit.

  Fixpoint Ki_ind2 (K : Ki) {struct K} : P_Ki K :=
    match K with
    | KiStar => H_KiStar
    | KiPi T K1 => H_KiPi T (Ty_ind2 T) K1 (Ki_ind2 K1)
    | KiTPi K1 K2 => H_KiTPi K1 (Ki_ind2 K1) K2 (Ki_ind2 K2)
    | KiList K1 => H_KiList K1 (Ki_ind2 K1)
    end
  with Ty_ind2 (T : Ty) {struct T} : P_Ty T :=
    let fix allP Ts : Forall P_Ty Ts :=
        match Ts with
        | nil => Forall_nil _
        | T :: Ts' => Forall_cons _ (Ty_ind2 T) (allP Ts')
        end
    in
    match T with
    | TyVar n => H_TyVar n
    | TyPi T1 T2 => H_TyPi T1 (Ty_ind2 T1) T2 (Ty_ind2 T2)
    | TyAbs T1 T2 => H_TyAbs T1 (Ty_ind2 T1) T2 (Ty_ind2 T2)
    | TyTmApp T1 t => H_TyTmApp T1 (Ty_ind2 T1) t (Tm_ind2 t)
    | TyForall K T1 => H_TyForall K (Ki_ind2 K) T1 (Ty_ind2 T1)
    | TyTAbs K T1 => H_TyTAbs K (Ki_ind2 K) T1 (Ty_ind2 T1)
    | TyTApp T1 T2 => H_TyTApp T1 (Ty_ind2 T1) T2 (Ty_ind2 T2)
    | TyList Ts => H_TyList Ts (allP Ts)
    | TyListApp T1 T2 => H_TyListApp T1 (Ty_ind2 T1) T2 (Ty_ind2 T2)
    | TyProd T1 => H_TyProd T1 (Ty_ind2 T1)
    | TySum T1 => H_TySum T1 (Ty_ind2 T1)
    | TyUnit => H_TyUnit
    end
  with Tm_ind2 (t : Tm) {struct t} : P_Tm t :=
    let fix allP ts : Forall P_Tm ts :=
        match ts with
        | nil => Forall_nil _
        | t :: ts' => Forall_cons _ (Tm_ind2 t) (allP ts')
        end
    in
    match t with
    | TmVar n => H_TmVar n
    | TmAbs T t1 => H_TmAbs T (Ty_ind2 T) t1 (Tm_ind2 t1)
    | TmApp t1 t2 => H_TmApp t1 (Tm_ind2 t1) t2 (Tm_ind2 t2)
    | TmTAbs K t1 => H_TmTAbs K (Ki_ind2 K) t1 (Tm_ind2 t1)
    | TmTApp t1 T => H_TmTApp t1 (Tm_ind2 t1) T (Ty_ind2 T)
    | TmTuple ts => H_TmTuple ts (allP ts)
    | TmProj n t1 => H_TmProj n t1 (Tm_ind2 t1)
    | TmInj n t1 => H_TmInj n t1 (Tm_ind2 t1)
    | TmCase t1 ts => H_TmCase t1 (Tm_ind2 t1) ts (allP ts)
    | TmUnit => H_TmUnit
    end.

  Definition Ki_Ty_Tm_mutind2 :
    (forall K, P_Ki K) /\ (forall T, P_Ty T) /\ (forall t, P_Tm t) :=
    conj Ki_ind2 (conj Ty_ind2 Tm_ind2).
End Ki_Ty_Tm_ind2.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{ \:T, t1 }>
  | v_tyabs : forall K t1,
      value <{ \::K, t1 }>
  | v_tuple : forall ts,
      Forall value ts ->
      value <{ tuple ts }>
  | v_inj : forall i v,
      value v ->
      value <{ inj i v }>
  | v_unit :
      value <{ unit }>
.

Definition tm_tm_betared (t v : Tm) : Tm :=
  subst_Tm TyVar (scons v TmVar) t.

Definition tm_ty_betared (t : Tm) (T : Ty) : Tm :=
  subst_Tm (scons T TyVar) TmVar t.

Inductive eval : Tm -> Tm -> Prop :=
  | EV_LamApp : forall T t v,
         value v ->
         <{ (\:T, t) v }> --> tm_tm_betared t v
  | EV_AppL : forall t1 t1' t2,
         t1 --> t1' ->
         <{ t1 t2 }> --> <{ t1' t2 }>
  | EV_AppR : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{ v1 t2 }> --> <{ v1  t2' }>
  | EV_TypeLamApp : forall K t1 T,
         <{ (\::K, t1) [T] }> --> tm_ty_betared t1 T
  | EV_TypeApp : forall t1 t1' T,
         t1 --> t1' ->
         <{ t1 [T] }> --> <{ t1' [T] }>
  | EV_ProdIntro : forall vs ti ti' ts,
      Forall value vs ->
      ti --> ti' ->
      <{ tuple (vs ++ ti :: ts) }> --> <{ tuple (vs ++ ti' :: ts) }>
  | EV_ProdElimIntro : forall i vs t',
      Forall value vs ->
      nth_error vs i = Some t' ->
      <{ proj i (tuple vs) }> --> t'
  | EV_ProdElim : forall i t1 t1',
      t1 --> t1' ->
      <{ proj i t1 }> --> <{ proj i t1' }>
  | EV_SumIntro : forall i t1 t1',
      t1 --> t1' ->
      <{ inj i t1 }> --> <{ inj i t1' }>
  | EV_SumElimIntro : forall i v vs t,
      value v ->
      Forall value vs ->
      nth_error vs i = Some t ->
      <{ case (inj i v) of vs }> --> <{ t v }>
  | EV_SumElimL : forall t t' ts,
      t --> t' ->
      <{ case t of ts }> --> <{ case t' of ts }>
  | EV_SumElimR : forall v vs ti ti' ts,
      value v ->
      Forall value vs ->
      ti --> ti' ->
      <{ case v of (vs ++ ti :: ts) }> --> <{ case v of (vs ++ ti' :: ts) }>

where "t '-->' t'" := (eval t t').

Definition ty_tm_betared (T : Ty) (t : Tm) : Ty :=
  subst_Ty TyVar (scons t TmVar) T.

Definition ty_ty_betared (T1 T2 : Ty) : Ty :=
  subst_Ty (scons T2 TyVar) TmVar T1.

Definition ty_inj_subst (T : Ty) (i : nat) : Ty :=
  subst_Ty TyVar (scons (TmInj i (TmVar var_zero)) (core.funcomp TmVar shift)) T.

Reserved Notation "t ==>tm t'" (at level 97).
Reserved Notation "T ==>ty T'" (at level 97).
Reserved Notation "K ==>ki K'" (at level 97).

Inductive tm_par : Tm -> Tm -> Prop :=
  | TMPAR_Var : forall (x : nat),
      <{ x }> ==>tm <{ x }>
  | TMPAR_Unit :
      <{ unit }> ==>tm <{ unit }>
  | TMPAR_Lam : forall T1 T1' t2 t2',
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      <{ \:T1, t2 }> ==>tm <{ \:T1', t2' }>
  | TMPAR_App : forall t1 t1' t2 t2',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      <{ t1 t2 }> ==>tm <{ t1' t2' }>
  | TMPAR_LamApp : forall T t1 t1' t2 t2' t',
      t1 ==>tm t1' ->
      t2 ==>tm t2' ->
      t' = tm_tm_betared t1' t2' ->
      <{ (\:T, t1) t2 }> ==>tm t'
  | TMPAR_TypeLam : forall K1 K1' t2 t2',
      K1 ==>ki K1' ->
      t2 ==>tm t2' ->
      <{ \::K1, t2 }> ==>tm <{ \::K1', t2' }>
  | TMPAR_TypeApp : forall t1 t1' T2 T2',
      t1 ==>tm t1' ->
      T2 ==>ty T2' ->
      <{ t1 [T2] }> ==>tm <{ t1' [T2'] }>
  | TMPAR_TypeLamApp : forall K t1 t1' T2 T2' t',
      t1 ==>tm t1' ->
      T2 ==>ty T2' ->
      t' = tm_ty_betared t1' T2' ->
      <{ (\::K, t1) [T2] }> ==>tm t'
  | TMPAR_ProdIntro : forall ts ts',
      Forall2 tm_par ts ts' ->
      <{ tuple ts }> ==>tm <{ tuple ts' }>
  | TMPAR_ProdElim : forall i t1 t1',
      t1 ==>tm t1' ->
      <{ proj i t1 }> ==>tm <{ proj i t1' }>
  | TMPAR_ProdElimIntro : forall i ts ts' t',
      Forall2 tm_par ts ts' ->
      nth_error ts' i = Some t' ->
      <{ proj i (tuple ts) }> ==>tm t'
  | TMPAR_SumIntro : forall i t1 t1',
      t1 ==>tm t1' ->
      <{ inj i t1 }> ==>tm <{ inj i t1' }>
  | TMPAR_SumElim : forall t t' ts ts',
      t ==>tm t' ->
      Forall2 tm_par ts ts' ->
      <{ case t of ts }> ==>tm <{ case t' of ts' }>
  | TMPAR_SumElimIntro : forall i t t' ts ts' ti',
      t ==>tm t' ->
      Forall2 tm_par ts ts' ->
      nth_error ts' i = Some ti' ->
      <{ case (inj i t) of ts }> ==>tm <{ ti' t' }>

with ty_par : Ty -> Ty -> Prop :=
  | TYPAR_Var : forall (X : nat),
      <{{ X }}> ==>ty <{{ X }}>
  | TYPAR_Unit :
      <{{ Unit }}> ==>ty <{{ Unit }}>
  | TYPAR_Pi : forall T1 T2 T1' T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ ||:T1, T2 }}> ==>ty <{{ ||:T1', T2' }}>
  | TYPAR_Lam : forall T1 T2 T1' T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ \:T1, T2 }}> ==>ty <{{ \:T1', T2' }}>
  | TYPAR_App : forall T1 T1' t2 t2',
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      <{{ T1 t2 }}> ==>ty <{{ T1' t2' }}>
  | TYPAR_LamApp : forall T T1 T1' t2 t2' S,
      T1 ==>ty T1' ->
      t2 ==>tm t2' ->
      S = ty_tm_betared T1' t2' ->
      <{{ (\:T, T1) t2 }}> ==>ty S
  | TYPAR_Scheme : forall K1 K1' T2 T2',
      K1 ==>ki K1' ->
      T2 ==>ty T2' ->
      <{{ -/::K1, T2 }}> ==>ty <{{ -/::K1', T2' }}>
  | TYPAR_TypeLam : forall K1 K1' T2 T2',
      K1 ==>ki K1' ->
      T2 ==>ty T2' ->
      <{{ \::K1, T2 }}> ==>ty <{{ \::K1', T2' }}>
  | TYPAR_TypeApp : forall T1 T1' T2 T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ T1 [T2] }}> ==>ty <{{ T1' [T2'] }}>
  | TYPAR_TypeLamApp : forall K T1 T1' T2 T2' S,
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      S = ty_ty_betared T1' T2' ->
      <{{ (\::K, T1) [T2] }}> ==>ty S
  | TYPAR_List : forall Ts Ts',
      Forall2 ty_par Ts Ts' ->
      <{{ {TyList Ts} }}> ==>ty <{{ {TyList Ts'} }}>
  | TYPAR_ListApp : forall T1 T1' T2 T2',
      T1 ==>ty T1' ->
      T2 ==>ty T2' ->
      <{{ T1 ⟦T2⟧ }}> ==>ty <{{ T1' ⟦T2'⟧ }}>
  | TYPAR_ListAppList : forall T1 T1' Ts Ts' S,
      T1 ==>ty T1' ->
      Forall2 ty_par Ts Ts' ->
      S = TyList (map (TyTApp T1') Ts') ->
      <{{ T1 ⟦{TyList Ts}⟧ }}> ==>ty S
  | TYPAR_Prod : forall T1 T1',
      T1 ==>ty T1' ->
      <{{ Prod T1 }}> ==>ty <{{ Prod T1' }}>
  | TYPAR_Sum : forall T1 T1',
      T1 ==>ty T1' ->
      <{{ Sum T1 }}> ==>ty <{{ Sum T1' }}>

with ki_par : Ki -> Ki -> Prop :=
  | KIPAR_Star :
      <{| * |}> ==>ki <{| * |}>
  | KIPAR_Pi : forall T1 K2 T1' K2',
      T1 ==>ty T1' ->
      K2 ==>ki K2' ->
      <{| Pi T1, K2 |}> ==>ki <{| Pi T1', K2' |}>
  | KIPAR_TypePi : forall K1 K1' K2 K2',
      K1 ==>ki K1' ->
      K2 ==>ki K2' ->
      <{| Pi :: K1, K2 |}> ==>ki <{| Pi :: K1', K2' |}>
  | KIPAR_List : forall K1 K1',
      K1 ==>ki K1' ->
      <{| L K1 |}> ==>ki <{| L K1' |}>

where "t ==>tm t'" := (tm_par t t') : coc_scope
and " T ==>ty T' " := (ty_par T T') : coc_scope
and "K ==>ki K'" := (ki_par K K') : coc_scope.

(* mutual nested induction principle for tm_par, ty_par and ki_par *)
Section tm_ty_ki_par_ind2.
  Variable P_Tm : Tm -> Tm -> Prop.
  Variable P_Ty : Ty -> Ty -> Prop.
  Variable P_Ki : Ki -> Ki -> Prop.

  Hypothesis H_TMPAR_Var : forall x : nat, P_Tm (TmVar x) (TmVar x).
  Hypothesis H_TMPAR_Unit : P_Tm TmUnit TmUnit.
  Hypothesis H_TMPAR_Lam : forall (T1 T1' : Ty) (t2 t2' : Tm) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    P_Tm (TmAbs T1 t2) (TmAbs T1' t2').
  Hypothesis H_TMPAR_App : forall (t1 t1' t2 t2' : Tm) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    P_Tm (TmApp t1 t2) (TmApp t1' t2').
  Hypothesis H_TMPAR_LamApp : forall (T : Ty) (t1 t1' t2 t2' t' : Tm) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    forall Heq : t' = tm_tm_betared t1' t2',
    P_Tm (TmApp (TmAbs T t1) t2) t'.
  Hypothesis H_TMPAR_TypeLam : forall (K1 K1' : Ki) (t2 t2' : Tm) (H1 : K1 ==>ki K1'),
    P_Ki K1 K1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    P_Tm (TmTAbs K1 t2) (TmTAbs K1' t2').
  Hypothesis H_TMPAR_TypeApp : forall (t1 t1' : Tm) (T2 T2' : Ty) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Tm (TmTApp t1 T2) (TmTApp t1' T2').
  Hypothesis H_TMPAR_TypeLamApp : forall (K : Ki) (t1 t1' : Tm) (T2 T2' : Ty) (t' : Tm) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    forall Heq : t' = tm_ty_betared t1' T2',
    P_Tm (TmTApp (TmTAbs K t1) T2) t'.
  Hypothesis H_TMPAR_ProdIntro : forall ts ts' : list Tm,
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    P_Tm (TmTuple ts) (TmTuple ts').
  Hypothesis H_TMPAR_ProdElim : forall (i : nat) (t1 t1' : Tm) (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    P_Tm (TmProj i t1) (TmProj i t1').
  Hypothesis H_TMPAR_ProdElimIntro : forall (i : nat) (ts ts' : list Tm) (t' : Tm),
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    forall Hi : nth_error ts' i = Some t',
    P_Tm (TmProj i (TmTuple ts)) t'.
  Hypothesis H_TMPAR_SumIntro : forall (i : nat) (t1 t1' : Tm) (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    P_Tm (TmInj i t1) (TmInj i t1').
  Hypothesis H_TMPAR_SumElim : forall (t t' : Tm) (ts ts' : list Tm) (H : t ==>tm t'),
    P_Tm t t' ->
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    P_Tm (TmCase t ts) (TmCase t' ts').
  Hypothesis H_TMPAR_SumElimIntro : forall (i : nat) (t t' : Tm) (ts ts' : list Tm) (ti' : Tm)
    (H : t ==>tm t'),
    P_Tm t t' ->
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    forall Hi : nth_error ts' i = Some ti',
    P_Tm (TmCase (TmInj i t) ts) (TmApp ti' t').
  Hypothesis H_TYPAR_Var : forall X : nat, P_Ty (TyVar X) (TyVar X).
  Hypothesis H_TYPAR_Unit : P_Ty TyUnit TyUnit.
  Hypothesis H_TYPAR_Pi : forall (T1 T2 T1' T2' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyPi T1 T2) (TyPi T1' T2').
  Hypothesis H_TYPAR_Lam : forall (T1 T2 T1' T2' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyAbs T1 T2) (TyAbs T1' T2').
  Hypothesis H_TYPAR_App : forall (T1 T1' : Ty) (t2 t2' : Tm) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    P_Ty (TyTmApp T1 t2) (TyTmApp T1' t2').
  Hypothesis H_TYPAR_LamApp : forall (T T1 T1' : Ty) (t2 t2' : Tm) (S : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    forall Heq : S = ty_tm_betared T1' t2',
    P_Ty (TyTmApp (TyAbs T T1) t2) S.
  Hypothesis H_TYPAR_Scheme : forall (K1 K1' : Ki) (T2 T2' : Ty) (H1 : K1 ==>ki K1'),
    P_Ki K1 K1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyForall K1 T2) (TyForall K1' T2').
  Hypothesis H_TYPAR_TypeLam : forall (K1 K1' : Ki) (T2 T2' : Ty) (H1 : K1 ==>ki K1'),
    P_Ki K1 K1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyTAbs K1 T2) (TyTAbs K1' T2').
  Hypothesis H_TYPAR_TypeApp : forall (T1 T1' T2 T2' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyTApp T1 T2) (TyTApp T1' T2').
  Hypothesis H_TYPAR_TypeLamApp : forall (K : Ki) (T1 T1' T2 T2' S : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    forall Heq : S = ty_ty_betared T1' T2',
    P_Ty (TyTApp (TyTAbs K T1) T2) S.
  Hypothesis H_TYPAR_List : forall Ts Ts' : list Ty,
    Forall2 (fun T T' => (T ==>ty T') /\ P_Ty T T') Ts Ts' ->
    P_Ty (TyList Ts) (TyList Ts').
  Hypothesis H_TYPAR_ListApp : forall (T1 T1' T2 T2' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : T2 ==>ty T2',
    P_Ty T2 T2' ->
    P_Ty (TyListApp T1 T2) (TyListApp T1' T2').
  Hypothesis H_TYPAR_ListAppList : forall (T1 T1' : Ty) (Ts Ts' : list Ty) (S : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    Forall2 (fun T T' => (T ==>ty T') /\ P_Ty T T') Ts Ts' ->
    forall Heq : S = TyList (map (TyTApp T1') Ts'),
    P_Ty (TyListApp T1 (TyList Ts)) S.
  Hypothesis H_TYPAR_Prod : forall (T1 T1' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    P_Ty (TyProd T1) (TyProd T1').
  Hypothesis H_TYPAR_Sum : forall (T1 T1' : Ty) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    P_Ty (TySum T1) (TySum T1').
  Hypothesis H_KIPAR_Star : P_Ki KiStar KiStar.
  Hypothesis H_KIPAR_Pi : forall (T1 : Ty) (K2 : Ki) (T1' : Ty) (K2' : Ki) (H1 : T1 ==>ty T1'),
    P_Ty T1 T1' ->
    forall H2 : K2 ==>ki K2',
    P_Ki K2 K2' ->
    P_Ki (KiPi T1 K2) (KiPi T1' K2').
  Hypothesis H_KIPAR_TypePi : forall (K1 K1' K2 K2' : Ki) (H1 : K1 ==>ki K1'),
    P_Ki K1 K1' ->
    forall H2 : K2 ==>ki K2',
    P_Ki K2 K2' ->
    P_Ki (KiTPi K1 K2) (KiTPi K1' K2').
  Hypothesis H_KIPAR_List : forall (K1 K1' : Ki) (H1 : K1 ==>ki K1'),
    P_Ki K1 K1' ->
    P_Ki (KiList K1) (KiList K1').

  Fixpoint tm_par_mut2 t t' (H : t ==>tm t') {struct H} : P_Tm t t' :=
    let fix allP ts ts' (HF : Forall2 tm_par ts ts') :
        Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' :=
        match HF with
        | Forall2_nil _ => Forall2_nil _
        | @Forall2_cons _ _ _ t t' ts1 ts1' Ht HF' =>
            Forall2_cons _ _ (conj Ht (tm_par_mut2 _ _ Ht)) (allP ts1 ts1' HF')
        end
    in
    match H in tm_par t t' return P_Tm t t' with
    | TMPAR_Var x => H_TMPAR_Var x
    | TMPAR_Unit => H_TMPAR_Unit
    | TMPAR_Lam T1 T1' t2 t2' H1 H2 =>
        H_TMPAR_Lam T1 T1' t2 t2' H1 (ty_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2)
    | TMPAR_App t1 t1' t2 t2' H1 H2 =>
        H_TMPAR_App t1 t1' t2 t2' H1 (tm_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2)
    | TMPAR_LamApp T t1 t1' t2 t2' t' H1 H2 Heq =>
        H_TMPAR_LamApp T t1 t1' t2 t2' t' H1 (tm_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2) Heq
    | TMPAR_TypeLam K1 K1' t2 t2' H1 H2 =>
        H_TMPAR_TypeLam K1 K1' t2 t2' H1 (ki_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2)
    | TMPAR_TypeApp t1 t1' T2 T2' H1 H2 =>
        H_TMPAR_TypeApp t1 t1' T2 T2' H1 (tm_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TMPAR_TypeLamApp K t1 t1' T2 T2' t' H1 H2 Heq =>
        H_TMPAR_TypeLamApp K t1 t1' T2 T2' t' H1 (tm_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2) Heq
    | TMPAR_ProdIntro ts ts' HF => H_TMPAR_ProdIntro ts ts' (allP ts ts' HF)
    | TMPAR_ProdElim i t1 t1' H => H_TMPAR_ProdElim i t1 t1' H (tm_par_mut2 _ _ H)
    | TMPAR_ProdElimIntro i ts ts' t' HF Hi => H_TMPAR_ProdElimIntro i ts ts' t' (allP ts ts' HF) Hi
    | TMPAR_SumIntro i t1 t1' H => H_TMPAR_SumIntro i t1 t1' H (tm_par_mut2 _ _ H)
    | TMPAR_SumElim t t' ts ts' H HF =>
        H_TMPAR_SumElim t t' ts ts' H (tm_par_mut2 _ _ H) (allP ts ts' HF)
    | TMPAR_SumElimIntro i t t' ts ts' ti' H HF Hi =>
        H_TMPAR_SumElimIntro i t t' ts ts' ti' H (tm_par_mut2 _ _ H) (allP ts ts' HF) Hi
    end
  with ty_par_mut2 T T' (H : T ==>ty T') {struct H} : P_Ty T T' :=
    let fix allP Ts Ts' (HF : Forall2 ty_par Ts Ts') :
        Forall2 (fun T T' => (T ==>ty T') /\ P_Ty T T') Ts Ts' :=
        match HF with
        | Forall2_nil _ => Forall2_nil _
        | @Forall2_cons _ _ _ T T' Ts1 Ts1' HT HF' =>
            Forall2_cons _ _ (conj HT (ty_par_mut2 _ _ HT)) (allP Ts1 Ts1' HF')
        end
    in
    match H in ty_par T T' return P_Ty T T' with
    | TYPAR_Var X => H_TYPAR_Var X
    | TYPAR_Unit => H_TYPAR_Unit
    | TYPAR_Pi T1 T2 T1' T2' H1 H2 =>
        H_TYPAR_Pi T1 T2 T1' T2' H1 (ty_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_Lam T1 T2 T1' T2' H1 H2 =>
        H_TYPAR_Lam T1 T2 T1' T2' H1 (ty_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_App T1 T1' t2 t2' H1 H2 =>
        H_TYPAR_App T1 T1' t2 t2' H1 (ty_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2)
    | TYPAR_LamApp T T1 T1' t2 t2' S3 H1 H2 Heq =>
        H_TYPAR_LamApp T T1 T1' t2 t2' S3 H1 (ty_par_mut2 _ _ H1) H2 (tm_par_mut2 _ _ H2) Heq
    | TYPAR_Scheme K1 K1' T2 T2' H1 H2 =>
        H_TYPAR_Scheme K1 K1' T2 T2' H1 (ki_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_TypeLam K1 K1' T2 T2' H1 H2 =>
        H_TYPAR_TypeLam K1 K1' T2 T2' H1 (ki_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_TypeApp T1 T1' T2 T2' H1 H2 =>
        H_TYPAR_TypeApp T1 T1' T2 T2' H1 (ty_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_TypeLamApp K T1 T1' T2 T2' S3 H1 H2 Heq =>
        H_TYPAR_TypeLamApp K T1 T1' T2 T2' S3 H1 (ty_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2) Heq
    | TYPAR_List Ts Ts' HF => H_TYPAR_List Ts Ts' (allP Ts Ts' HF)
    | TYPAR_ListApp T1 T1' T2 T2' H1 H2 =>
        H_TYPAR_ListApp T1 T1' T2 T2' H1 (ty_par_mut2 _ _ H1) H2 (ty_par_mut2 _ _ H2)
    | TYPAR_ListAppList T1 T1' Ts Ts' S3 H1 HF Heq =>
        H_TYPAR_ListAppList T1 T1' Ts Ts' S3 H1 (ty_par_mut2 _ _ H1) (allP Ts Ts' HF) Heq
    | TYPAR_Prod T1 T1' H1 => H_TYPAR_Prod T1 T1' H1 (ty_par_mut2 _ _ H1)
    | TYPAR_Sum T1 T1' H1 => H_TYPAR_Sum T1 T1' H1 (ty_par_mut2 _ _ H1)
    end
  with ki_par_mut2 K K' (H : K ==>ki K') {struct H} : P_Ki K K' :=
    match H in ki_par K K' return P_Ki K K' with
    | KIPAR_Star => H_KIPAR_Star
    | KIPAR_Pi T1 K2 T1' K2' H1 H2 =>
        H_KIPAR_Pi T1 K2 T1' K2' H1 (ty_par_mut2 _ _ H1) H2 (ki_par_mut2 _ _ H2)
    | KIPAR_TypePi K1 K1' K2 K2' H1 H2 =>
        H_KIPAR_TypePi K1 K1' K2 K2' H1 (ki_par_mut2 _ _ H1) H2 (ki_par_mut2 _ _ H2)
    | KIPAR_List K1 K1' H1 =>
        H_KIPAR_List K1 K1' H1 (ki_par_mut2 _ _ H1)
    end.

  Definition tm_ty_ki_par_mutind2 :
    (forall t t', t ==>tm t' -> P_Tm t t') /\
    (forall T T', T ==>ty T' -> P_Ty T T') /\
    (forall K K', K ==>ki K' -> P_Ki K K') :=
    conj tm_par_mut2 (conj ty_par_mut2 ki_par_mut2).
End tm_ty_ki_par_ind2.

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
  | FProd
  | FSum
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ ||: _, _ }}> => Some FPi
  | <{{ -/:: _, _ }}> => Some FAll
  | <{{ Prod _ }}> => Some FProd
  | <{{ Sum _ }}> => Some FSum
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FPi
  | <{ \::_, _ }> => Some FAll
  | <{ tuple _ }> => Some FProd
  | <{ inj _ _ }> => Some FSum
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
  | WfK_List : forall Gamma K,
      <[| Gamma |-- K |]> ->
      <[| Gamma |-- L K |]>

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
  | K_List : forall Gamma Ts K,
      Forall (fun T => <[[ Gamma |-- T \in K ]]>) Ts ->
      <[[ Gamma |-- {TyList Ts} \in L K ]]>
  | K_ListApp : forall Gamma T1 T2 K1 K2,
      <[[ Gamma |-- T1 \in K2 ~> K1 ]]> ->
      <[[ Gamma |-- T2 \in L K2 ]]> ->
      <[[ Gamma |-- T1 ⟦T2⟧ \in L K1 ]]>
  | K_Prod : forall Gamma T1,
      <[[ Gamma |-- T1 \in L * ]]> ->
      <[[ Gamma |-- Prod T1 \in * ]]>
  | K_Sum : forall Gamma T1,
      <[[ Gamma |-- T1 \in L * ]]> ->
      <[[ Gamma |-- Sum T1 \in * ]]>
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
  | T_Tuple : forall Gamma ts Ts,
      Forall2 (typing Gamma) ts Ts ->
      <[ Gamma |-- tuple ts \in Prod {TyList Ts} ]>
  | T_Proj : forall Gamma i t1 Ts Ti,
      <[ Gamma |-- t1 \in Prod {TyList Ts} ]> ->
      nth_error Ts i = Some Ti ->
      <[ Gamma |-- proj i t1 \in Ti ]>
  | T_Inj : forall Gamma i t1 Ts Ti,
      <[ Gamma |-- t1 \in Ti ]> ->
      nth_error Ts i = Some Ti ->
      <[[ Gamma |-- Sum {TyList Ts} \in * ]]> ->
      <[ Gamma |-- inj i t1 \in Sum {TyList Ts} ]>
  | T_Case : forall Gamma GammaS t1 ts Ts S S',
      <[ Gamma |-- t1 \in Sum {TyList Ts} ]> ->
      GammaS = Gamma ,: Sum {TyList Ts} ->
      <[[ GammaS |-- S \in * ]]> ->
      length ts = length Ts ->
      (forall i ti Ti, nth_error ts i = Some ti -> nth_error Ts i = Some Ti ->
       <[ Gamma |-- ti \in ||:Ti, {ty_inj_subst S i} ]>) ->
      S' = ty_tm_betared S t1 ->
      <[ Gamma |-- case t1 of ts \in S' ]>
  | T_Unit : forall Gamma,
      <[ Gamma |-- unit \in Unit ]>

    where "<[| Gamma '|--' K |]>" := (wf_kind Gamma K) : coc_scope
    and "<[[ Gamma '|--' T '\in' K ]]>" := (kinding Gamma T K) : coc_scope
    and "<[ Gamma '|--' t '\in' T ]>" := (typing Gamma t T) : coc_scope.

(* mutual nested induction principle for wf_kind, kinding and typing *)
Section wf_kind_kinding_typing_ind2.
  Variable P_wfki : context -> Ki -> Prop.
  Variable P_kinding : context -> Ty -> Ki -> Prop.
  Variable P_typing : context -> Tm -> Ty -> Prop.

  Hypothesis H_WfK_Star : forall Gamma : context, P_wfki Gamma KiStar.
  Hypothesis H_WfK_Pi : forall (Gamma GammaS : context) (T : Ty) (K : Ki)
    (H1 : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H2 : <[| GammaS |-- K |]>),
    P_wfki GammaS K ->
    P_wfki Gamma (KiPi T K).
  Hypothesis H_WfK_TPi : forall (Gamma GammaS : context) (K K' : Ki)
    (H1 : <[| Gamma |-- K |]>),
    P_wfki Gamma K ->
    forall (Heq : GammaS = Gamma ,:: K) (H2 : <[| GammaS |-- K' |]>),
    P_wfki GammaS K' ->
    P_wfki Gamma (KiTPi K K').
  Hypothesis H_WfK_List : forall (Gamma : context) (K : Ki)
    (H1 : <[| Gamma |-- K |]>),
    P_wfki Gamma K ->
    P_wfki Gamma (KiList K).
  Hypothesis H_K_Var : forall (Gamma : context) (X : nat) (K : Ki)
    (HX : ty_lookup Gamma X = Some K),
    P_kinding Gamma (TyVar X) K.
  Hypothesis H_K_Pi : forall (Gamma GammaS : context) (T S : Ty)
    (H1 : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H2 : <[[ GammaS |-- S \in * ]]>),
    P_kinding GammaS S KiStar ->
    P_kinding Gamma (TyPi T S) KiStar.
  Hypothesis H_K_Abs : forall (Gamma GammaS : context) (T S : Ty) (K : Ki)
    (H1 : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H2 : <[[ GammaS |-- S \in K ]]>),
    P_kinding GammaS S K ->
    P_kinding Gamma (TyAbs T S) (KiPi T K).
  Hypothesis H_K_App : forall (Gamma : context) (S T : Ty) (t : Tm) (K K' : Ki)
    (H1 : <[[ Gamma |-- S \in Pi T, K ]]>),
    P_kinding Gamma S (KiPi T K) ->
    forall H2 : <[ Gamma |-- t \in T ]>,
    P_typing Gamma t T ->
    forall Heq : K' = ki_tm_betared K t,
    P_kinding Gamma (TyTmApp S t) K'.
  Hypothesis H_K_All : forall (Gamma GammaS : context) (K : Ki) (T : Ty)
    (H1 : <[| Gamma |-- K |]>),
    P_wfki Gamma K ->
    forall (Heq : GammaS = Gamma ,:: K) (H2 : <[[ GammaS |-- T \in * ]]>),
    P_kinding GammaS T KiStar ->
    P_kinding Gamma (TyForall K T) KiStar.
  Hypothesis H_K_TAbs : forall (Gamma GammaS : context) (K : Ki) (T : Ty) (K' : Ki)
    (H1 : <[| Gamma |-- K |]>),
    P_wfki Gamma K ->
    forall (Heq : GammaS = Gamma ,:: K) (H2 : <[[ GammaS |-- T \in K' ]]>),
    P_kinding GammaS T K' ->
    P_kinding Gamma (TyTAbs K T) (KiTPi K K').
  Hypothesis H_K_TApp : forall (Gamma : context) (S T : Ty) (K K' K'' : Ki)
    (H1 : <[[ Gamma |-- S \in Pi :: K, K' ]]>),
    P_kinding Gamma S (KiTPi K K') ->
    forall H2 : <[[ Gamma |-- T \in K ]]>,
    P_kinding Gamma T K ->
    forall Heq : K'' = ki_ty_betared K' T,
    P_kinding Gamma (TyTApp S T) K''.
  Hypothesis H_K_Conv : forall (Gamma : context) (T : Ty) (K J : Ki)
    (H1 : <[[ Gamma |-- T \in K ]]>),
    P_kinding Gamma T K ->
    forall (Heq : K ===ki J) (H2 : <[| Gamma |-- J |]>),
    P_wfki Gamma J ->
    P_kinding Gamma T J.
  Hypothesis H_K_List : forall (Gamma : context) (Ts : list Ty) (K : Ki),
    Forall (fun T => <[[ Gamma |-- T \in K ]]> /\ P_kinding Gamma T K) Ts ->
    P_kinding Gamma (TyList Ts) (KiList K).
  Hypothesis H_K_ListApp : forall (Gamma : context) (T1 T2 : Ty) (K1 K2 : Ki)
    (H1 : <[[ Gamma |-- T1 \in K2 ~> K1 ]]>),
    P_kinding Gamma T1 <{| K2 ~> K1 |}> ->
    forall H2 : <[[ Gamma |-- T2 \in L K2 ]]>,
    P_kinding Gamma T2 (KiList K2) ->
    P_kinding Gamma (TyListApp T1 T2) (KiList K1).
  Hypothesis H_K_Prod : forall (Gamma : context) (T1 : Ty)
    (H1 : <[[ Gamma |-- T1 \in L * ]]>),
    P_kinding Gamma T1 (KiList KiStar) ->
    P_kinding Gamma (TyProd T1) KiStar.
  Hypothesis H_K_Sum : forall (Gamma : context) (T1 : Ty)
    (H1 : <[[ Gamma |-- T1 \in L * ]]>),
    P_kinding Gamma T1 (KiList KiStar) ->
    P_kinding Gamma (TySum T1) KiStar.
  Hypothesis H_K_Unit : forall Gamma : context, P_kinding Gamma TyUnit KiStar.
  Hypothesis H_T_Var : forall (Gamma : context) (x : nat) (T : Ty)
    (Hx : tm_lookup Gamma x = Some T),
    P_typing Gamma (TmVar x) T.
  Hypothesis H_T_Abs : forall (Gamma GammaS : context) (T S : Ty) (t1 : Tm)
    (H1 : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H2 : <[ GammaS |-- t1 \in S ]>),
    P_typing GammaS t1 S ->
    P_typing Gamma (TmAbs T t1) (TyPi T S).
  Hypothesis H_T_App : forall (Gamma : context) (t1 t2 : Tm) (T S S' : Ty)
    (H1 : <[ Gamma |-- t1 \in ||: T, S ]>),
    P_typing Gamma t1 (TyPi T S) ->
    forall H2 : <[ Gamma |-- t2 \in T ]>,
    P_typing Gamma t2 T ->
    forall Heq : S' = ty_tm_betared S t2,
    P_typing Gamma (TmApp t1 t2) S'.
  Hypothesis H_T_TAbs : forall (Gamma GammaS : context) (K : Ki) (T : Ty) (t1 : Tm)
    (H1 : <[| Gamma |-- K |]>),
    P_wfki Gamma K ->
    forall (Heq : GammaS = Gamma ,:: K) (H2 : <[ GammaS |-- t1 \in T ]>),
    P_typing GammaS t1 T ->
    P_typing Gamma (TmTAbs K t1) (TyForall K T).
  Hypothesis H_T_TApp : forall (Gamma : context) (t1 : Tm) (K : Ki) (T S T' : Ty)
    (H1 : <[ Gamma |-- t1 \in -/:: K, T ]>),
    P_typing Gamma t1 (TyForall K T) ->
    forall H2 : <[[ Gamma |-- S \in K ]]>,
    P_kinding Gamma S K ->
    forall Heq : T' = ty_ty_betared T S,
    P_typing Gamma (TmTApp t1 S) T'.
  Hypothesis H_T_Conv : forall (Gamma : context) (t : Tm) (T S : Ty)
    (H1 : <[ Gamma |-- t \in T ]>),
    P_typing Gamma t T ->
    forall (Heq : T ===ty S) (H2 : <[[ Gamma |-- S \in * ]]>),
    P_kinding Gamma S KiStar ->
    P_typing Gamma t S.
  Hypothesis H_T_Tuple : forall (Gamma : context) (ts : list Tm) (Ts : list Ty),
    Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P_typing Gamma t T) ts Ts ->
    P_typing Gamma (TmTuple ts) (TyProd (TyList Ts)).
  Hypothesis H_T_Proj : forall (Gamma : context) (i : nat) (t1 : Tm) (Ts : list Ty) (Ti : Ty)
    (H1 : <[ Gamma |-- t1 \in Prod {TyList Ts} ]>),
    P_typing Gamma t1 (TyProd (TyList Ts)) ->
    forall Hi : nth_error Ts i = Some Ti,
    P_typing Gamma (TmProj i t1) Ti.
  Hypothesis H_T_Inj : forall (Gamma : context) (i : nat) (t1 : Tm) (Ts : list Ty) (Ti : Ty)
    (H1 : <[ Gamma |-- t1 \in Ti ]>),
    P_typing Gamma t1 Ti ->
    forall (Hi : nth_error Ts i = Some Ti) (H2 : <[[ Gamma |-- Sum {TyList Ts} \in * ]]>),
    P_kinding Gamma (TySum (TyList Ts)) KiStar ->
    P_typing Gamma (TmInj i t1) (TySum (TyList Ts)).
  Hypothesis H_T_Case : forall (Gamma GammaS : context) (t1 : Tm) (ts : list Tm) (Ts : list Ty) (S S' : Ty)
    (H1 : <[ Gamma |-- t1 \in Sum {TyList Ts} ]>),
    P_typing Gamma t1 (TySum (TyList Ts)) ->
    forall (HeqG : GammaS = Gamma ,: Sum {TyList Ts}) (H2 : <[[ GammaS |-- S \in * ]]>),
    P_kinding GammaS S KiStar ->
    forall (Hlen : length ts = length Ts)
      (HF : forall i ti Ti, nth_error ts i = Some ti -> nth_error Ts i = Some Ti ->
            <[ Gamma |-- ti \in ||:Ti, {ty_inj_subst S i} ]>),
    (forall i ti Ti, nth_error ts i = Some ti -> nth_error Ts i = Some Ti ->
     P_typing Gamma ti <{{ ||:Ti, {ty_inj_subst S i} }}>) ->
    forall HeqS : S' = ty_tm_betared S t1,
    P_typing Gamma (TmCase t1 ts) S'.
  Hypothesis H_T_Unit : forall Gamma : context, P_typing Gamma TmUnit TyUnit.

  Fixpoint wf_kind_mut2 Gamma K (H : <[| Gamma |-- K |]>) {struct H} : P_wfki Gamma K :=
    match H in wf_kind Gamma K return P_wfki Gamma K with
    | WfK_Star Gamma => H_WfK_Star Gamma
    | WfK_Pi Gamma GammaS T K H1 Heq H2 =>
        H_WfK_Pi Gamma GammaS T K H1 (kinding_mut2 _ _ _ H1) Heq H2 (wf_kind_mut2 _ _ H2)
    | WfK_TPi Gamma GammaS K K' H1 Heq H2 =>
        H_WfK_TPi Gamma GammaS K K' H1 (wf_kind_mut2 _ _ H1) Heq H2 (wf_kind_mut2 _ _ H2)
    | WfK_List Gamma K H1 =>
        H_WfK_List Gamma K H1 (wf_kind_mut2 _ _ H1)
    end
  with kinding_mut2 Gamma T K (H : <[[ Gamma |-- T \in K ]]>) {struct H} : P_kinding Gamma T K :=
    match H in kinding Gamma T K return P_kinding Gamma T K with
    | K_Var Gamma X K HX => H_K_Var Gamma X K HX
    | K_Pi Gamma GammaS T S1 H1 Heq H2 =>
        H_K_Pi Gamma GammaS T S1 H1 (kinding_mut2 _ _ _ H1) Heq H2 (kinding_mut2 _ _ _ H2)
    | K_Abs Gamma GammaS T S1 K H1 Heq H2 =>
        H_K_Abs Gamma GammaS T S1 K H1 (kinding_mut2 _ _ _ H1) Heq H2 (kinding_mut2 _ _ _ H2)
    | K_App Gamma S1 T t K K' H1 H2 Heq =>
        H_K_App Gamma S1 T t K K' H1 (kinding_mut2 _ _ _ H1) H2 (typing_mut2 _ _ _ H2) Heq
    | K_All Gamma GammaS K T H1 Heq H2 =>
        H_K_All Gamma GammaS K T H1 (wf_kind_mut2 _ _ H1) Heq H2 (kinding_mut2 _ _ _ H2)
    | K_TAbs Gamma GammaS K T K' H1 Heq H2 =>
        H_K_TAbs Gamma GammaS K T K' H1 (wf_kind_mut2 _ _ H1) Heq H2 (kinding_mut2 _ _ _ H2)
    | K_TApp Gamma S1 T K K' K'' H1 H2 Heq =>
        H_K_TApp Gamma S1 T K K' K'' H1 (kinding_mut2 _ _ _ H1) H2 (kinding_mut2 _ _ _ H2) Heq
    | K_Conv Gamma T K J H1 Heq H2 =>
        H_K_Conv Gamma T K J H1 (kinding_mut2 _ _ _ H1) Heq H2 (wf_kind_mut2 _ _ H2)
    | K_List Gamma Ts K HF =>
        let fix allP Ts (HF : Forall (fun T => <[[ Gamma |-- T \in K ]]>) Ts) :
            Forall (fun T => <[[ Gamma |-- T \in K ]]> /\ P_kinding Gamma T K) Ts :=
            match HF with
            | Forall_nil _ => Forall_nil _
            | @Forall_cons _ _ T Ts' HT HF' =>
                Forall_cons _ (conj HT (kinding_mut2 _ _ _ HT)) (allP Ts' HF')
            end
        in H_K_List Gamma Ts K (allP Ts HF)
    | K_ListApp Gamma T1 T2 K1 K2 H1 H2 =>
        H_K_ListApp Gamma T1 T2 K1 K2 H1 (kinding_mut2 _ _ _ H1) H2 (kinding_mut2 _ _ _ H2)
    | K_Prod Gamma T1 H1 => H_K_Prod Gamma T1 H1 (kinding_mut2 _ _ _ H1)
    | K_Sum Gamma T1 H1 => H_K_Sum Gamma T1 H1 (kinding_mut2 _ _ _ H1)
    | K_Unit Gamma => H_K_Unit Gamma
    end
  with typing_mut2 Gamma t T (H : <[ Gamma |-- t \in T ]>) {struct H} : P_typing Gamma t T :=
    match H in typing Gamma t T return P_typing Gamma t T with
    | T_Var Gamma x T Hx => H_T_Var Gamma x T Hx
    | T_Abs Gamma GammaS T S1 t1 H1 Heq H2 =>
        H_T_Abs Gamma GammaS T S1 t1 H1 (kinding_mut2 _ _ _ H1) Heq H2 (typing_mut2 _ _ _ H2)
    | T_App Gamma t1 t2 T S1 S' H1 H2 Heq =>
        H_T_App Gamma t1 t2 T S1 S' H1 (typing_mut2 _ _ _ H1) H2 (typing_mut2 _ _ _ H2) Heq
    | T_TAbs Gamma GammaS K T t1 H1 Heq H2 =>
        H_T_TAbs Gamma GammaS K T t1 H1 (wf_kind_mut2 _ _ H1) Heq H2 (typing_mut2 _ _ _ H2)
    | T_TApp Gamma t1 K T S1 T' H1 H2 Heq =>
        H_T_TApp Gamma t1 K T S1 T' H1 (typing_mut2 _ _ _ H1) H2 (kinding_mut2 _ _ _ H2) Heq
    | T_Conv Gamma t T S1 H1 Heq H2 =>
        H_T_Conv Gamma t T S1 H1 (typing_mut2 _ _ _ H1) Heq H2 (kinding_mut2 _ _ _ H2)
    | T_Tuple Gamma ts Ts HF =>
        let fix allP ts Ts (HF : Forall2 (typing Gamma) ts Ts) :
            Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P_typing Gamma t T) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t T ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (typing_mut2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_T_Tuple Gamma ts Ts (allP ts Ts HF)
    | T_Proj Gamma i t1 Ts Ti H1 Hi =>
        H_T_Proj Gamma i t1 Ts Ti H1 (typing_mut2 _ _ _ H1) Hi
    | T_Inj Gamma i t1 Ts Ti H1 Hi H2 =>
        H_T_Inj Gamma i t1 Ts Ti H1 (typing_mut2 _ _ _ H1) Hi H2 (kinding_mut2 _ _ _ H2)
    | T_Case Gamma GammaS t1 ts Ts S1 S' H1 HeqG H2 Hlen HF HeqS =>
        H_T_Case Gamma GammaS t1 ts Ts S1 S' H1 (typing_mut2 _ _ _ H1) HeqG H2 (kinding_mut2 _ _ _ H2)
          Hlen HF (fun i ti Ti Hti HTi => typing_mut2 _ _ _ (HF i ti Ti Hti HTi)) HeqS
    | T_Unit Gamma => H_T_Unit Gamma
    end.

  Definition wf_kind_kinding_typing_mutind2 :
    (forall Gamma K, <[| Gamma |-- K |]> -> P_wfki Gamma K) /\
    (forall Gamma T K, <[[ Gamma |-- T \in K ]]> -> P_kinding Gamma T K) /\
    (forall Gamma t T, <[ Gamma |-- t \in T ]> -> P_typing Gamma t T) :=
    conj wf_kind_mut2 (conj kinding_mut2 typing_mut2).
End wf_kind_kinding_typing_ind2.

(* nested induction principle for typing alone (kinding premises carry no IHs) *)
Section typing_ind2.
  Variable P : context -> Tm -> Ty -> Prop.

  Hypothesis H_Var : forall Gamma x T,
    tm_lookup Gamma x = Some T ->
    P Gamma (TmVar x) T.
  Hypothesis H_Abs : forall Gamma GammaS T S t1,
    <[[ Gamma |-- T \in * ]]> ->
    GammaS = Gamma ,: T ->
    <[ GammaS |-- t1 \in S ]> -> P GammaS t1 S ->
    P Gamma (TmAbs T t1) (TyPi T S).
  Hypothesis H_App : forall Gamma t1 t2 T S S',
    <[ Gamma |-- t1 \in ||:T, S ]> -> P Gamma t1 (TyPi T S) ->
    <[ Gamma |-- t2 \in T ]> -> P Gamma t2 T ->
    S' = ty_tm_betared S t2 ->
    P Gamma (TmApp t1 t2) S'.
  Hypothesis H_TAbs : forall Gamma GammaS K T t1,
    <[| Gamma |-- K |]> ->
    GammaS = Gamma ,:: K ->
    <[ GammaS |-- t1 \in T ]> -> P GammaS t1 T ->
    P Gamma (TmTAbs K t1) (TyForall K T).
  Hypothesis H_TApp : forall Gamma t1 K T S T',
    <[ Gamma |-- t1 \in -/::K, T ]> -> P Gamma t1 (TyForall K T) ->
    <[[ Gamma |-- S \in K ]]> ->
    T' = ty_ty_betared T S ->
    P Gamma (TmTApp t1 S) T'.
  Hypothesis H_Conv : forall Gamma t T S,
    <[ Gamma |-- t \in T ]> -> P Gamma t T ->
    T ===ty S ->
    <[[ Gamma |-- S \in * ]]> ->
    P Gamma t S.
  Hypothesis H_Tuple : forall Gamma ts Ts,
    Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P Gamma t T) ts Ts ->
    P Gamma (TmTuple ts) (TyProd (TyList Ts)).
  Hypothesis H_Proj : forall Gamma i t1 Ts Ti,
    <[ Gamma |-- t1 \in Prod {TyList Ts} ]> -> P Gamma t1 (TyProd (TyList Ts)) ->
    nth_error Ts i = Some Ti ->
    P Gamma (TmProj i t1) Ti.
  Hypothesis H_Inj : forall Gamma i t1 Ts Ti,
    <[ Gamma |-- t1 \in Ti ]> -> P Gamma t1 Ti ->
    nth_error Ts i = Some Ti ->
    <[[ Gamma |-- Sum {TyList Ts} \in * ]]> ->
    P Gamma (TmInj i t1) (TySum (TyList Ts)).
  Hypothesis H_Case : forall Gamma GammaS t1 ts Ts S S',
    <[ Gamma |-- t1 \in Sum {TyList Ts} ]> -> P Gamma t1 (TySum (TyList Ts)) ->
    GammaS = Gamma ,: Sum {TyList Ts} ->
    <[[ GammaS |-- S \in * ]]> ->
    length ts = length Ts ->
    (forall i ti Ti, nth_error ts i = Some ti -> nth_error Ts i = Some Ti ->
     <[ Gamma |-- ti \in ||:Ti, {ty_inj_subst S i} ]>) ->
    (forall i ti Ti, nth_error ts i = Some ti -> nth_error Ts i = Some Ti ->
     P Gamma ti <{{ ||:Ti, {ty_inj_subst S i} }}>) ->
    S' = ty_tm_betared S t1 ->
    P Gamma (TmCase t1 ts) S'.
  Hypothesis H_Unit : forall Gamma,
    P Gamma TmUnit TyUnit.

  Fixpoint typing_ind2 Gamma t T (H : <[ Gamma |-- t \in T ]>) {struct H} : P Gamma t T :=
    match H in typing Gamma t T return P Gamma t T with
    | T_Var Gamma x T H => H_Var Gamma x T H
    | T_Abs Gamma GammaS T S1 t1 HK Heq H =>
        H_Abs Gamma GammaS T S1 t1 HK Heq H (typing_ind2 _ _ _ H)
    | T_App Gamma t1 t2 T S1 S' H1 H2 Heq =>
        H_App Gamma t1 t2 T S1 S' H1 (typing_ind2 _ _ _ H1) H2 (typing_ind2 _ _ _ H2) Heq
    | T_TAbs Gamma GammaS K T t1 HW Heq H =>
        H_TAbs Gamma GammaS K T t1 HW Heq H (typing_ind2 _ _ _ H)
    | T_TApp Gamma t1 K T S1 T' H1 H2 Heq =>
        H_TApp Gamma t1 K T S1 T' H1 (typing_ind2 _ _ _ H1) H2 Heq
    | T_Conv Gamma t T S1 H Heq HK =>
        H_Conv Gamma t T S1 H (typing_ind2 _ _ _ H) Heq HK
    | T_Tuple Gamma ts Ts HF =>
        let fix allP ts Ts (HF : Forall2 (typing Gamma) ts Ts) :
            Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P Gamma t T) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t T ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (typing_ind2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_Tuple Gamma ts Ts (allP ts Ts HF)
    | T_Proj Gamma i t1 Ts Ti H Hi =>
        H_Proj Gamma i t1 Ts Ti H (typing_ind2 _ _ _ H) Hi
    | T_Inj Gamma i t1 Ts Ti H Hi HK =>
        H_Inj Gamma i t1 Ts Ti H (typing_ind2 _ _ _ H) Hi HK
    | T_Case Gamma GammaS t1 ts Ts S1 S' H HeqG HK Hlen HF HeqS =>
        H_Case Gamma GammaS t1 ts Ts S1 S' H (typing_ind2 _ _ _ H) HeqG HK Hlen HF
          (fun i ti Ti Hti HTi => typing_ind2 _ _ _ (HF i ti Ti Hti HTi)) HeqS
    | T_Unit Gamma => H_Unit Gamma
    end.
End typing_ind2.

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
