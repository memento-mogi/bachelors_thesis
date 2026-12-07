From Stdlib Require Import List FunctionalExtensionality Relations.
From LFSumProd Require Export syntax unscoped.

Declare Scope lf_scope.
Open Scope lf_scope.
Notation "n =? m" := (Nat.eqb n m) (at level 70) : lf_scope.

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
Notation "'Prod' Ts" := (TyProd Ts) (in custom lf_ty at level 10, Ts constr at level 0) : lf_scope.
Notation "'Sum' Ts" := (TySum Ts) (in custom lf_ty at level 10, Ts constr at level 0) : lf_scope.
Notation "'Unit'" := TyUnit (in custom lf_ty at level 0) : lf_scope.

(* Terms *)
Notation "<{ t }>" := t (t custom lf_tm at level 99) : lf_scope.

Notation "x" := x (in custom lf_tm at level 0, x constr at level 0) : lf_scope.
Notation "( t )" := t (in custom lf_tm at level 0, t custom lf_tm at level 99) : lf_scope.
Notation "{ t }" := t (in custom lf_tm at level 0, t constr at level 99, only parsing) : lf_scope.
Notation "\: T ',' t" := (TmAbs T t) (in custom lf_tm at level 90, T custom lf_ty at level 99, t custom lf_tm at level 90) : lf_scope.
Notation "t1 t2" := (TmApp t1 t2) (in custom lf_tm at level 11, left associativity) : lf_scope.
Notation "'tuple' ts" := (TmTuple ts) (in custom lf_tm at level 10, ts constr at level 0) : lf_scope.
Notation "'proj' i t" := (TmProj i t) (in custom lf_tm at level 10, i constr at level 0, t custom lf_tm at level 0) : lf_scope.
Notation "'inj' i t" := (TmInj i t) (in custom lf_tm at level 10, i constr at level 0, t custom lf_tm at level 0) : lf_scope.
Notation "'case' t 'of' ts" := (TmCase t ts) (in custom lf_tm at level 90, t custom lf_tm at level 99, ts constr at level 0) : lf_scope.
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

(* mutual nested induction principle for Ty and Tm (list arguments carry IHs) *)
Section Ty_Tm_ind2.
  Variable P_Ty : Ty -> Prop.
  Variable P_Tm : Tm -> Prop.

  Hypothesis H_TyVar : forall n : nat, P_Ty (TyVar n).
  Hypothesis H_TyPi : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyPi T1 T2).
  Hypothesis H_TyAbs : forall T1 : Ty, P_Ty T1 -> forall T2 : Ty, P_Ty T2 -> P_Ty (TyAbs T1 T2).
  Hypothesis H_TyTmApp : forall T1 : Ty, P_Ty T1 -> forall t : Tm, P_Tm t -> P_Ty (TyTmApp T1 t).
  Hypothesis H_TyProd : forall l : list Ty, Forall P_Ty l -> P_Ty (TyProd l).
  Hypothesis H_TySum : forall l : list Ty, Forall P_Ty l -> P_Ty (TySum l).
  Hypothesis H_TyUnit : P_Ty TyUnit.
  Hypothesis H_TmVar : forall n : nat, P_Tm (TmVar n).
  Hypothesis H_TmAbs : forall T : Ty, P_Ty T -> forall t1 : Tm, P_Tm t1 -> P_Tm (TmAbs T t1).
  Hypothesis H_TmApp : forall t1 : Tm, P_Tm t1 -> forall t2 : Tm, P_Tm t2 -> P_Tm (TmApp t1 t2).
  Hypothesis H_TmTuple : forall l : list Tm, Forall P_Tm l -> P_Tm (TmTuple l).
  Hypothesis H_TmProj : forall (n : nat) (t : Tm), P_Tm t -> P_Tm (TmProj n t).
  Hypothesis H_TmInj : forall (n : nat) (t : Tm), P_Tm t -> P_Tm (TmInj n t).
  Hypothesis H_TmCase : forall t : Tm, P_Tm t -> forall l : list Tm, Forall P_Tm l -> P_Tm (TmCase t l).
  Hypothesis H_TmUnit : P_Tm TmUnit.

  Fixpoint Ty_ind2 (T : Ty) {struct T} : P_Ty T :=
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
    | TyProd Ts => H_TyProd Ts (allP Ts)
    | TySum Ts => H_TySum Ts (allP Ts)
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
    | TmTuple ts => H_TmTuple ts (allP ts)
    | TmProj n t1 => H_TmProj n t1 (Tm_ind2 t1)
    | TmInj n t1 => H_TmInj n t1 (Tm_ind2 t1)
    | TmCase t1 ts => H_TmCase t1 (Tm_ind2 t1) ts (allP ts)
    | TmUnit => H_TmUnit
    end.

  Definition Ty_Tm_mutind2 : (forall T, P_Ty T) /\ (forall t, P_Tm t) :=
    conj Ty_ind2 Tm_ind2.
End Ty_Tm_ind2.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{\:T, t1}>
  | v_tuple : forall ts,
      Forall value ts ->
      value <{tuple ts}>
  | v_inj : forall i v,
      value v ->
      value <{inj i v}>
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
  | ST_Tuple : forall vs t t' ts,
      Forall value vs ->
      t --> t' ->
      <{tuple (vs ++ t :: ts)}> --> <{tuple (vs ++ t' :: ts)}>
  | ST_ProjTuple : forall i ts v,
      Forall value ts ->
      nth_error ts i = Some v ->
      <{proj i (tuple ts)}> --> v
  | ST_Proj : forall i t1 t1',
      t1 --> t1' ->
      <{proj i t1}> --> <{proj i t1'}>
  | ST_Inj : forall i t1 t1',
      t1 --> t1' ->
      <{inj i t1}> --> <{inj i t1'}>
  | ST_CaseInj : forall i v ts t,
      value v ->
      nth_error ts i = Some t ->
      <{case (inj i v) of ts}> --> <{t v}>
  | ST_Case : forall t1 t1' ts,
      t1 --> t1' ->
      <{case t1 of ts}> --> <{case t1' of ts}>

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
  | TMST_Tuple : forall ts ts',
      Forall2 tm_eval_step ts ts' ->
      <{tuple ts}> ==>tm <{tuple ts'}>
  | TMST_Proj : forall i t1 t1',
      t1 ==>tm t1' ->
      <{proj i t1}> ==>tm <{proj i t1'}>
  | TMST_ProjTuple : forall i ts ts' t',
      Forall2 tm_eval_step ts ts' ->
      nth_error ts' i = Some t' ->
      <{proj i (tuple ts)}> ==>tm t'
  | TMST_Inj : forall i t1 t1',
      t1 ==>tm t1' ->
      <{inj i t1}> ==>tm <{inj i t1'}>
  | TMST_Case : forall t1 t1' ts ts',
      t1 ==>tm t1' ->
      Forall2 tm_eval_step ts ts' ->
      <{case t1 of ts}> ==>tm <{case t1' of ts'}>
  | TMST_CaseInj : forall i t1 t1' ts ts' t',
      t1 ==>tm t1' ->
      Forall2 tm_eval_step ts ts' ->
      nth_error ts' i = Some t' ->
      <{case (inj i t1) of ts}> ==>tm <{t' t1'}>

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
  | TST_Prod : forall Ts Ss,
      Forall2 ty_eval_step Ts Ss ->
      <{{Prod Ts}}> ==>ty <{{Prod Ss}}>
  | TST_Sum : forall Ts Ss,
      Forall2 ty_eval_step Ts Ss ->
      <{{Sum Ts}}> ==>ty <{{Sum Ss}}>

where "t1 ==>tm t2" := (tm_eval_step t1 t2) : lf_scope
and " T1 ==>ty T2 " := (ty_eval_step T1 T2) : lf_scope.

(* mutual nested induction principle for tm_eval_step and ty_eval_step *)
Section tm_ty_eval_step_ind2.
  Variable P_Tm : Tm -> Tm -> Prop.
  Variable P_Ty : Ty -> Ty -> Prop.

  Hypothesis H_TMST_Var : forall x : nat, P_Tm (TmVar x) (TmVar x).
  Hypothesis H_TMST_Unit : P_Tm TmUnit TmUnit.
  Hypothesis H_TMST_Abs : forall (T1 T2 : Ty) (t1 t1' : Tm) (H1 : T1 ==>ty T2),
    P_Ty T1 T2 ->
    forall H2 : t1 ==>tm t1',
    P_Tm t1 t1' ->
    P_Tm (TmAbs T1 t1) (TmAbs T2 t1').
  Hypothesis H_TMST_App : forall (t1 t1' t2 t2' : Tm) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    P_Tm (TmApp t1 t2) (TmApp t1' t2').
  Hypothesis H_TMST_Red : forall (T : Ty) (t1 t1' t2 t2' t' : Tm) (H1 : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    forall H2 : t2 ==>tm t2',
    P_Tm t2 t2' ->
    forall Heq : t' = tm_tm_betared t1' t2',
    P_Tm (TmApp (TmAbs T t1) t2) t'.
  Hypothesis H_TMST_Tuple : forall ts ts' : list Tm,
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    P_Tm (TmTuple ts) (TmTuple ts').
  Hypothesis H_TMST_Proj : forall (i : nat) (t1 t1' : Tm) (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    P_Tm (TmProj i t1) (TmProj i t1').
  Hypothesis H_TMST_ProjTuple : forall (i : nat) (ts ts' : list Tm) (t' : Tm),
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    forall Hi : nth_error ts' i = Some t',
    P_Tm (TmProj i (TmTuple ts)) t'.
  Hypothesis H_TMST_Inj : forall (i : nat) (t1 t1' : Tm) (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    P_Tm (TmInj i t1) (TmInj i t1').
  Hypothesis H_TMST_Case : forall (t1 t1' : Tm) (ts ts' : list Tm) (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    P_Tm (TmCase t1 ts) (TmCase t1' ts').
  Hypothesis H_TMST_CaseInj : forall (i : nat) (t1 t1' : Tm) (ts ts' : list Tm) (t' : Tm)
    (H : t1 ==>tm t1'),
    P_Tm t1 t1' ->
    Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' ->
    forall Hi : nth_error ts' i = Some t',
    P_Tm (TmCase (TmInj i t1) ts) (TmApp t' t1').
  Hypothesis H_TST_Var : forall X : nat, P_Ty (TyVar X) (TyVar X).
  Hypothesis H_TST_Unit : P_Ty TyUnit TyUnit.
  Hypothesis H_TST_Pi : forall (T1 S1 T2 S2 : Ty) (H1 : T1 ==>ty T2),
    P_Ty T1 T2 ->
    forall H2 : S1 ==>ty S2,
    P_Ty S1 S2 ->
    P_Ty (TyPi T1 S1) (TyPi T2 S2).
  Hypothesis H_TST_Abs : forall (T1 S1 T2 S2 : Ty) (H1 : T1 ==>ty T2),
    P_Ty T1 T2 ->
    forall H2 : S1 ==>ty S2,
    P_Ty S1 S2 ->
    P_Ty (TyAbs T1 S1) (TyAbs T2 S2).
  Hypothesis H_TST_App : forall (T1 S1 : Ty) (t t' : Tm) (H1 : T1 ==>ty S1),
    P_Ty T1 S1 ->
    forall H2 : t ==>tm t',
    P_Tm t t' ->
    P_Ty (TyTmApp T1 t) (TyTmApp S1 t').
  Hypothesis H_TST_Red : forall (T S1 S2 : Ty) (t t' : Tm) (S : Ty) (H1 : S1 ==>ty S2),
    P_Ty S1 S2 ->
    forall H2 : t ==>tm t',
    P_Tm t t' ->
    forall Heq : S = ty_tm_betared S2 t',
    P_Ty (TyTmApp (TyAbs T S1) t) S.
  Hypothesis H_TST_Prod : forall Ts Ss : list Ty,
    Forall2 (fun T S => (T ==>ty S) /\ P_Ty T S) Ts Ss ->
    P_Ty (TyProd Ts) (TyProd Ss).
  Hypothesis H_TST_Sum : forall Ts Ss : list Ty,
    Forall2 (fun T S => (T ==>ty S) /\ P_Ty T S) Ts Ss ->
    P_Ty (TySum Ts) (TySum Ss).

  Fixpoint tm_eval_step_mut2 t1 t2 (H : t1 ==>tm t2) {struct H} : P_Tm t1 t2 :=
    let fix allP ts ts' (HF : Forall2 tm_eval_step ts ts') :
        Forall2 (fun t t' => (t ==>tm t') /\ P_Tm t t') ts ts' :=
        match HF with
        | Forall2_nil _ => Forall2_nil _
        | @Forall2_cons _ _ _ t t' ts1 ts1' Ht HF' =>
            Forall2_cons _ _ (conj Ht (tm_eval_step_mut2 _ _ Ht)) (allP ts1 ts1' HF')
        end
    in
    match H in tm_eval_step t1 t2 return P_Tm t1 t2 with
    | TMST_Var x => H_TMST_Var x
    | TMST_Unit => H_TMST_Unit
    | TMST_Abs T1 T2 t1 t1' H1 H2 =>
        H_TMST_Abs T1 T2 t1 t1' H1 (ty_eval_step_mut2 _ _ H1) H2 (tm_eval_step_mut2 _ _ H2)
    | TMST_App t1 t1' t2 t2' H1 H2 =>
        H_TMST_App t1 t1' t2 t2' H1 (tm_eval_step_mut2 _ _ H1) H2 (tm_eval_step_mut2 _ _ H2)
    | TMST_Red T t1 t1' t2 t2' t' H1 H2 Heq =>
        H_TMST_Red T t1 t1' t2 t2' t' H1 (tm_eval_step_mut2 _ _ H1) H2 (tm_eval_step_mut2 _ _ H2) Heq
    | TMST_Tuple ts ts' HF => H_TMST_Tuple ts ts' (allP ts ts' HF)
    | TMST_Proj i t1 t1' H => H_TMST_Proj i t1 t1' H (tm_eval_step_mut2 _ _ H)
    | TMST_ProjTuple i ts ts' t' HF Hi => H_TMST_ProjTuple i ts ts' t' (allP ts ts' HF) Hi
    | TMST_Inj i t1 t1' H => H_TMST_Inj i t1 t1' H (tm_eval_step_mut2 _ _ H)
    | TMST_Case t1 t1' ts ts' H HF =>
        H_TMST_Case t1 t1' ts ts' H (tm_eval_step_mut2 _ _ H) (allP ts ts' HF)
    | TMST_CaseInj i t1 t1' ts ts' t' H HF Hi =>
        H_TMST_CaseInj i t1 t1' ts ts' t' H (tm_eval_step_mut2 _ _ H) (allP ts ts' HF) Hi
    end
  with ty_eval_step_mut2 T1 T2 (H : T1 ==>ty T2) {struct H} : P_Ty T1 T2 :=
    let fix allP Ts Ss (HF : Forall2 ty_eval_step Ts Ss) :
        Forall2 (fun T S => (T ==>ty S) /\ P_Ty T S) Ts Ss :=
        match HF with
        | Forall2_nil _ => Forall2_nil _
        | @Forall2_cons _ _ _ T S1 Ts1 Ss1 HT HF' =>
            Forall2_cons _ _ (conj HT (ty_eval_step_mut2 _ _ HT)) (allP Ts1 Ss1 HF')
        end
    in
    match H in ty_eval_step T1 T2 return P_Ty T1 T2 with
    | TST_Var X => H_TST_Var X
    | TST_Unit => H_TST_Unit
    | TST_Pi T1 S1 T2 S2 H1 H2 =>
        H_TST_Pi T1 S1 T2 S2 H1 (ty_eval_step_mut2 _ _ H1) H2 (ty_eval_step_mut2 _ _ H2)
    | TST_Abs T1 S1 T2 S2 H1 H2 =>
        H_TST_Abs T1 S1 T2 S2 H1 (ty_eval_step_mut2 _ _ H1) H2 (ty_eval_step_mut2 _ _ H2)
    | TST_App T1 S1 t t' H1 H2 =>
        H_TST_App T1 S1 t t' H1 (ty_eval_step_mut2 _ _ H1) H2 (tm_eval_step_mut2 _ _ H2)
    | TST_Red T S1 S2 t t' S3 H1 H2 Heq =>
        H_TST_Red T S1 S2 t t' S3 H1 (ty_eval_step_mut2 _ _ H1) H2 (tm_eval_step_mut2 _ _ H2) Heq
    | TST_Prod Ts Ss HF => H_TST_Prod Ts Ss (allP Ts Ss HF)
    | TST_Sum Ts Ss HF => H_TST_Sum Ts Ss (allP Ts Ss HF)
    end.

  Definition tm_ty_eval_step_mutind2 :
    (forall t1 t2, t1 ==>tm t2 -> P_Tm t1 t2) /\ (forall T1 T2, T1 ==>ty T2 -> P_Ty T1 T2) :=
    conj tm_eval_step_mut2 ty_eval_step_mut2.
End tm_ty_eval_step_ind2.

(* multi-step evaluation *)
Notation "t1 ==>*tm t2" := (clos_refl_trans_1n Tm tm_eval_step t1 t2) (at level 97) : lf_scope.
Notation "T1 ==>*ty T2" := (clos_refl_trans_1n Ty ty_eval_step T1 T2) (at level 97) : lf_scope.

(* equivalence *)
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
  | TyProd Ts => TyProd (map tyshift_Ty Ts)
  | TySum Ts => TySum (map tyshift_Ty Ts)
  | TyUnit => TyUnit
  end
with tyshift_Tm (t : Tm) {struct t} : Tm :=
  match t with
  | TmVar x => TmVar x
  | TmAbs T t1 => TmAbs (tyshift_Ty T) (tyshift_Tm t1)
  | TmApp t1 t2 => TmApp (tyshift_Tm t1) (tyshift_Tm t2)
  | TmTuple ts => TmTuple (map tyshift_Tm ts)
  | TmProj i t1 => TmProj i (tyshift_Tm t1)
  | TmInj i t1 => TmInj i (tyshift_Tm t1)
  | TmCase t1 ts => TmCase (tyshift_Tm t1) (map tyshift_Tm ts)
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
  | FProd
  | FSum
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ ||: _, _ }}> => Some FPi
  | <{{ Prod _ }}> => Some FProd
  | <{{ Sum _ }}> => Some FSum
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FPi
  | <{ tuple _ }> => Some FProd
  | <{ inj _ _ }> => Some FSum
  | <{ unit }> => Some FUnit
  | _ => None
  end.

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
  | K_Prod : forall Gamma Ts,
      Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts ->
      <[[ Gamma |-- Prod Ts \in * ]]>
  | K_Sum : forall Gamma Ts,
      Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts ->
      <[[ Gamma |-- Sum Ts \in * ]]>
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
  | T_Tuple : forall Gamma ts Ts,
      Forall2 (has_type Gamma) ts Ts ->
      <[ Gamma |-- tuple ts \in Prod Ts ]>
  | T_Proj : forall Gamma i t1 Ts Ti,
      <[ Gamma |-- t1 \in Prod Ts ]> ->
      nth_error Ts i = Some Ti ->
      <[ Gamma |-- proj i t1 \in Ti ]>
  | T_Inj : forall Gamma i t1 Ts Ti,
      <[ Gamma |-- t1 \in Ti ]> ->
      nth_error Ts i = Some Ti ->
      <[[ Gamma |-- Sum Ts \in * ]]> ->
      <[ Gamma |-- inj i t1 \in Sum Ts ]>
  | T_Case : forall Gamma t1 ts Ts S,
      <[ Gamma |-- t1 \in Sum Ts ]> ->
      Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S ]>) ts Ts ->
      <[[ Gamma |-- S \in * ]]> ->
      <[ Gamma |-- case t1 of ts \in S ]>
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

(* mutual nested induction principle for has_kind, has_type and wf_kind *)
Section has_kind_has_type_wf_kind_ind2.
  Variable P_kinding : context -> Ty -> Ki -> Prop.
  Variable P_typing : context -> Tm -> Ty -> Prop.
  Variable P_wfki : context -> Ki -> Prop.

  Hypothesis H_K_Var : forall (Gamma : context) (X : nat) (K : Ki)
    (H : ty_lookup Gamma X = Some K),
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
    (H1 : <[[ Gamma |-- S \in {KiPi T K} ]]>),
    P_kinding Gamma S (KiPi T K) ->
    forall H2 : <[ Gamma |-- t \in T ]>,
    P_typing Gamma t T ->
    forall Heq : K' = ki_tm_betared K t,
    P_kinding Gamma (TyTmApp S t) K'.
  Hypothesis H_K_Conv : forall (Gamma : context) (T : Ty) (K J : Ki)
    (H : <[[ Gamma |-- T \in K ]]>),
    P_kinding Gamma T K ->
    forall (Heq : K ===ki J) (HW : wf_kind Gamma J),
    P_wfki Gamma J ->
    P_kinding Gamma T J.
  Hypothesis H_K_Prod : forall (Gamma : context) (Ts : list Ty),
    Forall (fun T => <[[ Gamma |-- T \in * ]]> /\ P_kinding Gamma T KiStar) Ts ->
    P_kinding Gamma (TyProd Ts) KiStar.
  Hypothesis H_K_Sum : forall (Gamma : context) (Ts : list Ty),
    Forall (fun T => <[[ Gamma |-- T \in * ]]> /\ P_kinding Gamma T KiStar) Ts ->
    P_kinding Gamma (TySum Ts) KiStar.
  Hypothesis H_K_Unit : forall Gamma : context, P_kinding Gamma TyUnit KiStar.
  Hypothesis H_T_Var : forall (Gamma : context) (x : nat) (T : Ty)
    (H : tm_lookup Gamma x = Some T),
    P_typing Gamma (TmVar x) T.
  Hypothesis H_T_Abs : forall (Gamma GammaS : context) (T S : Ty) (t1 : Tm)
    (HK : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H : <[ GammaS |-- t1 \in S ]>),
    P_typing GammaS t1 S ->
    P_typing Gamma (TmAbs T t1) (TyPi T S).
  Hypothesis H_T_App : forall (Gamma : context) (t1 t2 : Tm) (T S S' : Ty)
    (H1 : <[ Gamma |-- t1 \in ||: T, S ]>),
    P_typing Gamma t1 (TyPi T S) ->
    forall H2 : <[ Gamma |-- t2 \in T ]>,
    P_typing Gamma t2 T ->
    forall Heq : S' = ty_tm_betared S t2,
    P_typing Gamma (TmApp t1 t2) S'.
  Hypothesis H_T_Conv : forall (Gamma : context) (t : Tm) (T S : Ty)
    (H : <[ Gamma |-- t \in T ]>),
    P_typing Gamma t T ->
    forall (Heq : T ===ty S) (HK : <[[ Gamma |-- S \in * ]]>),
    P_kinding Gamma S KiStar ->
    P_typing Gamma t S.
  Hypothesis H_T_Tuple : forall (Gamma : context) (ts : list Tm) (Ts : list Ty),
    Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P_typing Gamma t T) ts Ts ->
    P_typing Gamma (TmTuple ts) (TyProd Ts).
  Hypothesis H_T_Proj : forall (Gamma : context) (i : nat) (t1 : Tm) (Ts : list Ty) (Ti : Ty)
    (H : <[ Gamma |-- t1 \in Prod Ts ]>),
    P_typing Gamma t1 (TyProd Ts) ->
    forall Hi : nth_error Ts i = Some Ti,
    P_typing Gamma (TmProj i t1) Ti.
  Hypothesis H_T_Inj : forall (Gamma : context) (i : nat) (t1 : Tm) (Ts : list Ty) (Ti : Ty)
    (H : <[ Gamma |-- t1 \in Ti ]>),
    P_typing Gamma t1 Ti ->
    forall (Hi : nth_error Ts i = Some Ti) (HK : <[[ Gamma |-- Sum Ts \in * ]]>),
    P_kinding Gamma (TySum Ts) KiStar ->
    P_typing Gamma (TmInj i t1) (TySum Ts).
  Hypothesis H_T_Case : forall (Gamma : context) (t1 : Tm) (ts : list Tm) (Ts : list Ty) (S : Ty)
    (H : <[ Gamma |-- t1 \in Sum Ts ]>),
    P_typing Gamma t1 (TySum Ts) ->
    Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S ]> /\ P_typing Gamma t <{{ Ti -> S }}>) ts Ts ->
    forall HK : <[[ Gamma |-- S \in * ]]>,
    P_kinding Gamma S KiStar ->
    P_typing Gamma (TmCase t1 ts) S.
  Hypothesis H_T_Unit : forall Gamma : context, P_typing Gamma TmUnit TyUnit.
  Hypothesis H_WfK_Star : forall Gamma : context, P_wfki Gamma KiStar.
  Hypothesis H_WfK_Pi : forall (Gamma GammaS : context) (T : Ty) (K : Ki)
    (HK : <[[ Gamma |-- T \in * ]]>),
    P_kinding Gamma T KiStar ->
    forall (Heq : GammaS = Gamma ,: T) (H : wf_kind GammaS K),
    P_wfki GammaS K ->
    P_wfki Gamma (KiPi T K).

  Fixpoint has_kind_mut2 Gamma T K (H : <[[ Gamma |-- T \in K ]]>) {struct H} : P_kinding Gamma T K :=
    let fix allP Gamma Ts (HF : Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts) :
        Forall (fun T => <[[ Gamma |-- T \in * ]]> /\ P_kinding Gamma T KiStar) Ts :=
        match HF with
        | Forall_nil _ => Forall_nil _
        | @Forall_cons _ _ T Ts' HT HF' =>
            Forall_cons _ (conj HT (has_kind_mut2 _ _ _ HT)) (allP Gamma Ts' HF')
        end
    in
    match H in has_kind Gamma T K return P_kinding Gamma T K with
    | K_Var Gamma X K H => H_K_Var Gamma X K H
    | K_Pi Gamma GammaS T S1 H1 Heq H2 =>
        H_K_Pi Gamma GammaS T S1 H1 (has_kind_mut2 _ _ _ H1) Heq H2 (has_kind_mut2 _ _ _ H2)
    | K_Abs Gamma GammaS T S1 K H1 Heq H2 =>
        H_K_Abs Gamma GammaS T S1 K H1 (has_kind_mut2 _ _ _ H1) Heq H2 (has_kind_mut2 _ _ _ H2)
    | K_App Gamma S1 T t K K' H1 H2 Heq =>
        H_K_App Gamma S1 T t K K' H1 (has_kind_mut2 _ _ _ H1) H2 (has_type_mut2 _ _ _ H2) Heq
    | K_Conv Gamma T K J H Heq HW =>
        H_K_Conv Gamma T K J H (has_kind_mut2 _ _ _ H) Heq HW (wf_kind_mut2 _ _ HW)
    | K_Prod Gamma Ts HF => H_K_Prod Gamma Ts (allP Gamma Ts HF)
    | K_Sum Gamma Ts HF => H_K_Sum Gamma Ts (allP Gamma Ts HF)
    | K_Unit Gamma => H_K_Unit Gamma
    end
  with has_type_mut2 Gamma t T (H : <[ Gamma |-- t \in T ]>) {struct H} : P_typing Gamma t T :=
    match H in has_type Gamma t T return P_typing Gamma t T with
    | T_Var Gamma x T H => H_T_Var Gamma x T H
    | T_Abs Gamma GammaS T S1 t1 HK Heq H =>
        H_T_Abs Gamma GammaS T S1 t1 HK (has_kind_mut2 _ _ _ HK) Heq H (has_type_mut2 _ _ _ H)
    | T_App Gamma t1 t2 T S1 S' H1 H2 Heq =>
        H_T_App Gamma t1 t2 T S1 S' H1 (has_type_mut2 _ _ _ H1) H2 (has_type_mut2 _ _ _ H2) Heq
    | T_Conv Gamma t T S1 H Heq HK =>
        H_T_Conv Gamma t T S1 H (has_type_mut2 _ _ _ H) Heq HK (has_kind_mut2 _ _ _ HK)
    | T_Tuple Gamma ts Ts HF =>
        let fix allP ts Ts (HF : Forall2 (has_type Gamma) ts Ts) :
            Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P_typing Gamma t T) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t T ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (has_type_mut2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_T_Tuple Gamma ts Ts (allP ts Ts HF)
    | T_Proj Gamma i t1 Ts Ti H Hi =>
        H_T_Proj Gamma i t1 Ts Ti H (has_type_mut2 _ _ _ H) Hi
    | T_Inj Gamma i t1 Ts Ti H Hi HK =>
        H_T_Inj Gamma i t1 Ts Ti H (has_type_mut2 _ _ _ H) Hi HK (has_kind_mut2 _ _ _ HK)
    | T_Case Gamma t1 ts Ts S1 H HF HK =>
        let fix allP ts Ts
            (HF : Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S1 ]>) ts Ts) :
            Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S1 ]> /\ P_typing Gamma t <{{ Ti -> S1 }}>) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t Ti ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (has_type_mut2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_T_Case Gamma t1 ts Ts S1 H (has_type_mut2 _ _ _ H) (allP ts Ts HF)
             HK (has_kind_mut2 _ _ _ HK)
    | T_Unit Gamma => H_T_Unit Gamma
    end
  with wf_kind_mut2 Gamma K (H : wf_kind Gamma K) {struct H} : P_wfki Gamma K :=
    match H in wf_kind Gamma K return P_wfki Gamma K with
    | WfK_Star Gamma => H_WfK_Star Gamma
    | WfK_Pi Gamma GammaS T K HK Heq H =>
        H_WfK_Pi Gamma GammaS T K HK (has_kind_mut2 _ _ _ HK) Heq H (wf_kind_mut2 _ _ H)
    end.

  Definition has_kind_has_type_wf_kind_mutind2 :
    (forall Gamma T K, <[[ Gamma |-- T \in K ]]> -> P_kinding Gamma T K) /\
    (forall Gamma t T, <[ Gamma |-- t \in T ]> -> P_typing Gamma t T) /\
    (forall Gamma K, wf_kind Gamma K -> P_wfki Gamma K) :=
    conj has_kind_mut2 (conj has_type_mut2 wf_kind_mut2).
End has_kind_has_type_wf_kind_ind2.

(* nested induction principle for has_type alone (kinding premises carry no IHs) *)
Section has_type_ind2.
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
  Hypothesis H_Conv : forall Gamma t T S,
    <[ Gamma |-- t \in T ]> -> P Gamma t T ->
    T ===ty S ->
    <[[ Gamma |-- S \in * ]]> ->
    P Gamma t S.
  Hypothesis H_Tuple : forall Gamma ts Ts,
    Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P Gamma t T) ts Ts ->
    P Gamma (TmTuple ts) (TyProd Ts).
  Hypothesis H_Proj : forall Gamma i t1 Ts Ti,
    <[ Gamma |-- t1 \in Prod Ts ]> -> P Gamma t1 (TyProd Ts) ->
    nth_error Ts i = Some Ti ->
    P Gamma (TmProj i t1) Ti.
  Hypothesis H_Inj : forall Gamma i t1 Ts Ti,
    <[ Gamma |-- t1 \in Ti ]> -> P Gamma t1 Ti ->
    nth_error Ts i = Some Ti ->
    <[[ Gamma |-- Sum Ts \in * ]]> ->
    P Gamma (TmInj i t1) (TySum Ts).
  Hypothesis H_Case : forall Gamma t1 ts Ts S,
    <[ Gamma |-- t1 \in Sum Ts ]> -> P Gamma t1 (TySum Ts) ->
    Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S ]> /\ P Gamma t <{{ Ti -> S }}>) ts Ts ->
    <[[ Gamma |-- S \in * ]]> ->
    P Gamma (TmCase t1 ts) S.
  Hypothesis H_Unit : forall Gamma,
    P Gamma TmUnit TyUnit.

  Fixpoint has_type_ind2 Gamma t T (H : <[ Gamma |-- t \in T ]>) {struct H} : P Gamma t T :=
    match H in has_type Gamma t T return P Gamma t T with
    | T_Var Gamma x T H => H_Var Gamma x T H
    | T_Abs Gamma GammaS T S1 t1 HK Heq H =>
        H_Abs Gamma GammaS T S1 t1 HK Heq H (has_type_ind2 _ _ _ H)
    | T_App Gamma t1 t2 T S1 S' H1 H2 Heq =>
        H_App Gamma t1 t2 T S1 S' H1 (has_type_ind2 _ _ _ H1) H2 (has_type_ind2 _ _ _ H2) Heq
    | T_Conv Gamma t T S1 H Heq HK =>
        H_Conv Gamma t T S1 H (has_type_ind2 _ _ _ H) Heq HK
    | T_Tuple Gamma ts Ts HF =>
        let fix allP ts Ts (HF : Forall2 (has_type Gamma) ts Ts) :
            Forall2 (fun t T => <[ Gamma |-- t \in T ]> /\ P Gamma t T) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t T ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (has_type_ind2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_Tuple Gamma ts Ts (allP ts Ts HF)
    | T_Proj Gamma i t1 Ts Ti H Hi =>
        H_Proj Gamma i t1 Ts Ti H (has_type_ind2 _ _ _ H) Hi
    | T_Inj Gamma i t1 Ts Ti H Hi HK =>
        H_Inj Gamma i t1 Ts Ti H (has_type_ind2 _ _ _ H) Hi HK
    | T_Case Gamma t1 ts Ts S1 H HF HK =>
        let fix allP ts Ts
            (HF : Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S1 ]>) ts Ts) :
            Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S1 ]> /\ P Gamma t <{{ Ti -> S1 }}>) ts Ts :=
            match HF with
            | Forall2_nil _ => Forall2_nil _
            | @Forall2_cons _ _ _ t Ti ts' Ts' Ht HF' =>
                Forall2_cons _ _ (conj Ht (has_type_ind2 _ _ _ Ht)) (allP ts' Ts' HF')
            end
        in H_Case Gamma t1 ts Ts S1 H (has_type_ind2 _ _ _ H) (allP ts Ts HF) HK
    | T_Unit Gamma => H_Unit Gamma
    end.
End has_type_ind2.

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
