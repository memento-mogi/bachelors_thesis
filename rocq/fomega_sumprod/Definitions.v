From Stdlib Require Import Arith List.
From FomegaSumProd Require Export Syntax.
Require Import core unscoped.

Declare Scope fomega_scope.
Open Scope fomega_scope.
Notation "n =? m" := (Nat.eqb n m) : fomega_scope.

Declare Custom Entry fomega_ki.
Declare Custom Entry fomega_ty.
Declare Custom Entry fomega_tm.
Declare Custom Entry fomega_tysubst.
Declare Custom Entry fomega_tmsubst.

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
Notation "'Prod' Ts" := (TyProd Ts) (in custom fomega_ty at level 10, Ts constr at level 0) : fomega_scope.
Notation "'Sum' Ts" := (TySum Ts) (in custom fomega_ty at level 10, Ts constr at level 0) : fomega_scope.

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
Notation "'tuple' ts" := (TmTuple ts) (in custom fomega_tm at level 10, ts constr at level 0) : fomega_scope.
Notation "'proj' i t" := (TmProj i t) (in custom fomega_tm at level 10, i constr at level 0, t custom fomega_tm at level 0) : fomega_scope.
Notation "'inj' i t" := (TmInj i t) (in custom fomega_tm at level 10, i constr at level 0, t custom fomega_tm at level 0) : fomega_scope.
Notation "'case' t 'of' ts" := (TmCase t ts) (in custom fomega_tm at level 90, t custom fomega_tm at level 99, ts constr at level 0) : fomega_scope.

Coercion TyVar : nat >-> Ty.
Coercion TmVar : nat >-> Tm.

Definition sigma_tm_empty : nat -> Tm := fun n => TmVar n.
Definition sigma_tm_one (x: nat) (s: Tm) : nat -> Tm :=
  fun n => if n=?x then s else TmVar n.
Definition sigma_ty_empty : nat -> Ty := fun n => TyVar n.
Definition sigma_ty_one (X: nat) (S: Ty) : nat -> Ty :=
  fun n => if n=?X then S else n.

Notation "'(' x '\->' s ')'" := (sigma_tm_one x s) (in custom fomega_tmsubst).
Notation "'(' X '\->' S ')'" := (sigma_ty_one X S) (in custom fomega_tysubst).
Notation "'[[' X ':=' S ']]' T" := (subst_Ty (sigma_ty_one X S) T)
    (in custom fomega_ty at level 5, T custom fomega_ty at next level, right associativity).
Notation "'[' x ':=' s ']' t" := (subst_Tm sigma_ty_empty (sigma_tm_one x s) t)
    (in custom fomega_tm at level 10, t custom fomega_tm at next level, right associativity).
Notation "'[[' X ':=' S ']]' t" := (subst_Tm (sigma_ty_one X S) sigma_tm_empty t)
    (in custom fomega_tm at level 5, t custom fomega_tm at next level, right associativity).

Definition shift_Tm_Tm t := ren_Tm id S t.
Definition shift_Ty_Tm t := ren_Tm S id t.
Definition shift_Ty T := ren_Ty S T.

(* nested induction principle for Ty (list arguments carry IHs) *)
Fixpoint Ty_ind2 (P : Ty -> Prop)
  (H_Var : forall X,
     P (TyVar X))
  (H_Abs : forall K T1,
     P T1 ->
     P (TyAbs K T1))
  (H_App : forall T1 T2,
     P T1 -> P T2 ->
     P (TyApp T1 T2))
  (H_Fun : forall T1 T2,
     P T1 -> P T2 ->
     P (TyFun T1 T2))
  (H_Forall : forall K T1,
     P T1 ->
     P (TyForall K T1))
  (H_Prod : forall Ts,
     Forall P Ts ->
     P (TyProd Ts))
  (H_Sum : forall Ts,
     Forall P Ts ->
     P (TySum Ts))
  (H_Unit :
     P TyUnit)
  T {struct T} : P T :=
  let fix allP Ts : Forall P Ts :=
      match Ts with
      | nil => Forall_nil _
      | T :: Ts' => Forall_cons _ (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T) (allP Ts')
      end
  in
  match T with
  | TyVar X => H_Var X
  | TyAbs K T1 => H_Abs K T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T1)
  | TyApp T1 T2 =>
      H_App T1 T2 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T1) (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T2)
  | TyFun T1 T2 =>
      H_Fun T1 T2 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T1) (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T2)
  | TyForall K T1 => H_Forall K T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_Prod H_Sum H_Unit T1)
  | TyProd Ts => H_Prod Ts (allP Ts)
  | TySum Ts => H_Sum Ts (allP Ts)
  | TyUnit => H_Unit
  end.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{\:T, t1}>
  | v_tyabs : forall K t1,
      value <{\::K , t1}>
  | v_tuple : forall ts,
      Forall value ts ->
      value <{tuple ts}>
  | v_inj : forall i v,
      value v ->
      value <{inj i v}>
  | v_unit :
      value <{unit}>
.

Definition tm_tm_betared t v := 
  ren_Tm id Nat.pred (
    subst_Tm sigma_ty_empty (sigma_tm_one 0 (ren_Tm id S v)) t
  ).

Definition tm_ty_betared t T :=
  ren_Tm Nat.pred id (
    subst_Tm (sigma_ty_one 0 (ren_Ty S T)) sigma_tm_empty t
  ).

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
  | ST_TAppAbs : forall K t1 T,
      <{(\::K, t1) [T]}> --> tm_ty_betared t1 T
  | ST_TApp : forall t1 t1' T,
         t1 --> t1' ->
         <{t1[T]}> --> <{t1'[T]}>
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

Definition tm_context := list Ty.
Definition ty_context := list Ki.

Reserved Notation "<[[ Delta '|--' T '\in' K ]]>" (at level 0, Delta at level 99, T custom fomega_ty, K custom fomega_ki).

Inductive has_kind : ty_context -> Ty -> Ki -> Prop :=
  | K_TVar : forall Delta X K1,
      nth_error Delta X = Some K1 ->
      <[[ Delta |-- X \in K1 ]]>
  | K_Abs : forall Delta T1 K1 K2,
      <[[ K1 :: Delta |-- T1 \in K2 ]]> ->
      <[[ Delta |-- \::K1, T1 \in K1 ~> K2 ]]>
  | K_App : forall Delta T1 T2 K1 K2,
      <[[ Delta |-- T1 \in K2 ~> K1 ]]> ->
      <[[ Delta |-- T2 \in K2 ]]> ->
      <[[ Delta |-- T1 T2 \in K1 ]]>
  | K_Arr : forall Delta T1 T2,
      <[[ Delta |-- T1 \in * ]]> ->
      <[[ Delta |-- T2 \in * ]]> ->
      <[[ Delta |-- T1 -> T2 \in * ]]>
  | K_All : forall Delta T1 K1,
      <[[ K1 :: Delta |-- T1 \in * ]]> ->
      <[[ Delta |-- -/::K1, T1 \in * ]]>
  | K_Prod : forall Delta Ts,
      Forall (fun T => <[[ Delta |-- T \in * ]]>) Ts ->
      <[[ Delta |-- Prod Ts \in * ]]>
  | K_Sum : forall Delta Ts,
      Forall (fun T => <[[ Delta |-- T \in * ]]>) Ts ->
      <[[ Delta |-- Sum Ts \in * ]]>
  | K_Unit : forall Delta,
      <[[ Delta |-- Unit \in * ]]>
    where "<[[ Delta '|--' T '\in' K ]]>" := (has_kind Delta T K) : fomega_scope.

(* nested induction principle for has_kind *)
Fixpoint has_kind_ind2 (P : ty_context -> Ty -> Ki -> Prop)
  (H_TVar : forall Delta X K1,
     nth_error Delta X = Some K1 ->
     P Delta (TyVar X) K1)
  (H_Abs : forall Delta T1 K1 K2,
     has_kind (K1 :: Delta) T1 K2 -> P (K1 :: Delta) T1 K2 ->
     P Delta (TyAbs K1 T1) (KiArr K1 K2))
  (H_App : forall Delta T1 T2 K1 K2,
     has_kind Delta T1 (KiArr K2 K1) -> P Delta T1 (KiArr K2 K1) ->
     has_kind Delta T2 K2 -> P Delta T2 K2 ->
     P Delta (TyApp T1 T2) K1)
  (H_Arr : forall Delta T1 T2,
     has_kind Delta T1 KiStar -> P Delta T1 KiStar ->
     has_kind Delta T2 KiStar -> P Delta T2 KiStar ->
     P Delta (TyFun T1 T2) KiStar)
  (H_All : forall Delta T1 K1,
     has_kind (K1 :: Delta) T1 KiStar -> P (K1 :: Delta) T1 KiStar ->
     P Delta (TyForall K1 T1) KiStar)
  (H_Prod : forall Delta Ts,
     Forall (fun T => has_kind Delta T KiStar /\ P Delta T KiStar) Ts ->
     P Delta (TyProd Ts) KiStar)
  (H_Sum : forall Delta Ts,
     Forall (fun T => has_kind Delta T KiStar /\ P Delta T KiStar) Ts ->
     P Delta (TySum Ts) KiStar)
  (H_Unit : forall Delta,
     P Delta TyUnit KiStar)
  Delta T K (H : has_kind Delta T K) {struct H} : P Delta T K :=
  let fix allP Delta Ts (HF : Forall (fun T => has_kind Delta T KiStar) Ts) :
      Forall (fun T => has_kind Delta T KiStar /\ P Delta T KiStar) Ts :=
      match HF with
      | Forall_nil _ => Forall_nil _
      | @Forall_cons _ _ T Ts' HT HF' =>
          Forall_cons _ (conj HT (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ HT)) (allP Delta Ts' HF')
      end
  in
  match H in has_kind Delta T K return P Delta T K with
  | K_TVar Delta X K1 HX => H_TVar Delta X K1 HX
  | K_Abs Delta T1 K1 K2 H1 =>
      H_Abs Delta T1 K1 K2 H1 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H1)
  | K_App Delta T1 T2 K1 K2 H1 H2 =>
      H_App Delta T1 T2 K1 K2
        H1 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H1)
        H2 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H2)
  | K_Arr Delta T1 T2 H1 H2 =>
      H_Arr Delta T1 T2
        H1 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H1)
        H2 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H2)
  | K_All Delta T1 K1 H1 =>
      H_All Delta T1 K1 H1 (has_kind_ind2 P H_TVar H_Abs H_App H_Arr H_All H_Prod H_Sum H_Unit _ _ _ H1)
  | K_Prod Delta Ts HF => H_Prod Delta Ts (allP Delta Ts HF)
  | K_Sum Delta Ts HF => H_Sum Delta Ts (allP Delta Ts HF)
  | K_Unit Delta => H_Unit Delta
  end.

Definition ty_ty_betared T1 T2 :=
  ren_Ty Nat.pred (
    subst_Ty (sigma_ty_one 0 (ren_Ty S T2)) T1
  ).

Reserved Notation "T1 ==> T2" (at level 97).

Inductive type_value : Ty -> Prop :=
  | TV_Abs : forall K T1,
      type_value T1 ->
      type_value <{{\::K, T1}}>
  | TV_Arr : forall T1 T2,
      type_value T1 ->
      type_value T2 ->
      type_value <{{T1 -> T2}}>
  | TV_All : forall K T1,
      type_value T1 -> 
      type_value <{{-/::K, T1}}>
  | TV_Prod : forall Ts,
      Forall type_value Ts ->
      type_value <{{Prod Ts}}>
  | TV_Sum : forall Ts,
      Forall type_value Ts ->
      type_value <{{Sum Ts}}>
  | TV_Unit :
      type_value <{{Unit}}>
.

Inductive type_eval_step : Ty -> Ty -> Prop :=
  | TST_Var : forall (X : nat),
      <{{X}}> ==> <{{X}}>
  | TST_Unit :
      <{{Unit}}> ==> <{{Unit}}>
  | TST_Abs : forall K1 T1 S1,
      T1 ==> S1 ->
      <{{\::K1, T1}}> ==> <{{\::K1, S1}}>
  | TST_App : forall T1 S1 T2 S2,
      T1 ==> S1 ->
      T2 ==> S2 ->
      <{{T1 T2}}> ==> <{{S1 S2}}>
  | TST_Red : forall K T1 S1 T2 S2 S,
      T1 ==> S1 ->
      T2 ==> S2 ->
      S = ty_ty_betared S1 S2 ->
      <{{(\::K, T1) T2}}> ==> S
  | TST_Arr : forall T1 S1 T2 S2,
      T1 ==> S1 ->
      T2 ==> S2 ->
      <{{T1 -> T2}}> ==> <{{S1 -> S2}}>
  | TST_All : forall K1 T1 S1,
      T1 ==> S1 ->
      <{{-/::K1, T1}}> ==> <{{-/::K1, S1}}>
  | TST_Prod : forall Ts Ss,
      Forall2 type_eval_step Ts Ss ->
      <{{Prod Ts}}> ==> <{{Prod Ss}}>
  | TST_Sum : forall Ts Ss,
      Forall2 type_eval_step Ts Ss ->
      <{{Sum Ts}}> ==> <{{Sum Ss}}>
where " T1 ==> T2 " := (type_eval_step T1 T2) : fomega_scope.

(* nested induction principle for type_eval_step *)
Fixpoint type_eval_step_ind2 (P : Ty -> Ty -> Prop)
  (H_Var : forall (X : nat),
     P (TyVar X) (TyVar X))
  (H_Unit :
     P TyUnit TyUnit)
  (H_Abs : forall K1 T1 S1,
     type_eval_step T1 S1 -> P T1 S1 ->
     P (TyAbs K1 T1) (TyAbs K1 S1))
  (H_App : forall T1 S1 T2 S2,
     type_eval_step T1 S1 -> P T1 S1 ->
     type_eval_step T2 S2 -> P T2 S2 ->
     P (TyApp T1 T2) (TyApp S1 S2))
  (H_Red : forall K T1 S1 T2 S2 S,
     type_eval_step T1 S1 -> P T1 S1 ->
     type_eval_step T2 S2 -> P T2 S2 ->
     S = ty_ty_betared S1 S2 ->
     P (TyApp (TyAbs K T1) T2) S)
  (H_Arr : forall T1 S1 T2 S2,
     type_eval_step T1 S1 -> P T1 S1 ->
     type_eval_step T2 S2 -> P T2 S2 ->
     P (TyFun T1 T2) (TyFun S1 S2))
  (H_All : forall K1 T1 S1,
     type_eval_step T1 S1 -> P T1 S1 ->
     P (TyForall K1 T1) (TyForall K1 S1))
  (H_Prod : forall Ts Ss,
     Forall2 (fun T S => type_eval_step T S /\ P T S) Ts Ss ->
     P (TyProd Ts) (TyProd Ss))
  (H_Sum : forall Ts Ss,
     Forall2 (fun T S => type_eval_step T S /\ P T S) Ts Ss ->
     P (TySum Ts) (TySum Ss))
  T1 T2 (H : type_eval_step T1 T2) {struct H} : P T1 T2 :=
  let fix allP Ts Ss (HF : Forall2 type_eval_step Ts Ss) :
      Forall2 (fun T S => type_eval_step T S /\ P T S) Ts Ss :=
      match HF with
      | Forall2_nil _ => Forall2_nil _
      | @Forall2_cons _ _ _ T S2 Ts' Ss' HT HF' =>
          Forall2_cons _ _ (conj HT (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ HT)) (allP Ts' Ss' HF')
      end
  in
  match H in type_eval_step T1 T2 return P T1 T2 with
  | TST_Var X => H_Var X
  | TST_Unit => H_Unit
  | TST_Abs K1 T1 S1 H1 =>
      H_Abs K1 T1 S1 H1 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H1)
  | TST_App T1 S1 T2 S2 H1 H2 =>
      H_App T1 S1 T2 S2
        H1 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H1)
        H2 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H2)
  | TST_Red K T1 S1 T2 S2 S3 H1 H2 Heq =>
      H_Red K T1 S1 T2 S2 S3
        H1 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H1)
        H2 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H2) Heq
  | TST_Arr T1 S1 T2 S2 H1 H2 =>
      H_Arr T1 S1 T2 S2
        H1 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H1)
        H2 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H2)
  | TST_All K1 T1 S1 H1 =>
      H_All K1 T1 S1 H1 (type_eval_step_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_Prod H_Sum _ _ H1)
  | TST_Prod Ts Ss HF => H_Prod Ts Ss (allP Ts Ss HF)
  | TST_Sum Ts Ss HF => H_Sum Ts Ss (allP Ts Ss HF)
  end.

Definition type_eval_step_lr T1 T2 := (type_eval_step T1 T2 \/ type_eval_step T2 T1).

Notation "T1 <=> T2" := (type_eval_step_lr T1 T2) (at level 98) : fomega_scope.

Inductive multi {X: Type} (R: X -> X -> Prop) : X -> X -> Prop :=
  | multi_refl : forall (T : X), multi R T T
  | multi_step : forall (T1 T2 T3 : X),
        R T1 T2 ->
        multi R T2 T3 ->
        multi R T1 T3.

Definition type_eq T1 T2 := multi type_eval_step_lr T1 T2.

Notation "T1 === T2" := (type_eq T1 T2) (at level 99).

(* outermost type constructor *)
Inductive ty_form : Type :=
  | FFun
  | FAll (K : Ki)
  | FProd
  | FSum
  | FUnit.

Definition ty_form_of_type (T : Ty) : option ty_form :=
  match T with
  | <{{ _ -> _ }}> => Some FFun
  | <{{ -/::K, _ }}> => Some (FAll K)
  | <{{ Prod _ }}> => Some FProd
  | <{{ Sum _ }}> => Some FSum
  | <{{ Unit }}> => Some FUnit
  | _ => None
  end.

Definition ty_form_of_term (t : Tm) : option ty_form :=
  match t with
  | <{ \:_, _ }> => Some FFun
  | <{ \::K, _ }> => Some (FAll K)
  | <{ tuple _ }> => Some FProd
  | <{ inj _ _ }> => Some FSum
  | <{ unit }> => Some FUnit
  | _ => None
  end.

Reserved Notation "<[ Delta '|' Gamma '|--' t '\in' T ]>" (at level 0, Delta at level 99, Gamma at level 99, t custom fomega_tm, T custom fomega_ty).

Inductive has_type : ty_context -> tm_context -> Tm -> Ty -> Prop :=
  | T_Var : forall Delta Gamma x T1,
      nth_error Gamma x = Some T1 ->
      <[ Delta | Gamma |-- x \in T1 ]>
  | T_Abs : forall Delta Gamma T1 T2 t1,
      <[[ Delta |-- T1 \in * ]]> ->
      <[ Delta | T1 :: Gamma |-- t1 \in T2 ]> ->
      <[ Delta | Gamma |-- \:T1, t1 \in T1 -> T2 ]>
  | T_App : forall Delta Gamma t1 t2 T1 T2,
      <[ Delta | Gamma |-- t1 \in T1 -> T2 ]> ->
      <[ Delta | Gamma |-- t2 \in T1 ]> ->
      <[ Delta | Gamma |-- t1 t2 \in T2 ]>
  | T_TAbs : forall Delta Gamma GammaS t1 K T1,
      <[ K :: Delta | GammaS |-- t1 \in T1 ]> ->
      GammaS = map (ren_Ty S) Gamma ->
      <[ Delta | Gamma |-- \::K, t1 \in -/::K, T1 ]>
  | T_TApp : forall Delta Gamma t1 K T1 S T1', 
      <[ Delta | Gamma |-- t1 \in -/::K, T1 ]> ->
      T1' = ty_ty_betared T1 S ->
      <[[ Delta |-- S \in K ]]> ->
      <[ Delta | Gamma |-- t1 [S] \in T1' ]>
  | T_Conv : forall Delta Gamma t T1 T2,
      <[ Delta | Gamma |-- t \in T1 ]> ->
      T1 === T2 ->
      <[[ Delta |-- T2 \in * ]]> ->
      <[ Delta | Gamma |-- t \in T2 ]>
  | T_Tuple : forall Delta Gamma ts Ts,
      Forall2 (has_type Delta Gamma) ts Ts ->
      <[ Delta | Gamma |-- tuple ts \in Prod Ts ]>
  | T_Proj : forall Delta Gamma i t1 Ts Ti,
      <[ Delta | Gamma |-- t1 \in Prod Ts ]> ->
      nth_error Ts i = Some Ti ->
      <[ Delta | Gamma |-- proj i t1 \in Ti ]>
  | T_Inj : forall Delta Gamma i t1 Ts Ti,
      <[ Delta | Gamma |-- t1 \in Ti ]> ->
      nth_error Ts i = Some Ti ->
      <[[ Delta |-- Sum Ts \in * ]]> ->
      <[ Delta | Gamma |-- inj i t1 \in Sum Ts ]>
  | T_Case : forall Delta Gamma t1 ts Ts S,
      <[ Delta | Gamma |-- t1 \in Sum Ts ]> ->
      Forall2 (fun t Ti => <[ Delta | Gamma |-- t \in Ti -> S ]>) ts Ts ->
      <[[ Delta |-- S \in * ]]> ->
      <[ Delta | Gamma |-- case t1 of ts \in S ]>
  | T_Unit : forall Delta Gamma,
      <[ Delta | Gamma |-- unit \in Unit ]>

    where "<[ Delta '|' Gamma '|--' t '\in' T ]>" := (has_type Delta Gamma t T) : fomega_scope.

(* nested induction principle for has_type  *)
Fixpoint has_type_ind2 (P : ty_context -> tm_context -> Tm -> Ty -> Prop)
  (H_Var : forall Delta Gamma x T1,
     nth_error Gamma x = Some T1 ->
     P Delta Gamma (TmVar x) T1)
  (H_Abs : forall Delta Gamma T1 T2 t1,
     has_kind Delta T1 KiStar ->
     has_type Delta (T1 :: Gamma) t1 T2 -> P Delta (T1 :: Gamma) t1 T2 ->
     P Delta Gamma (TmAbs T1 t1) (TyFun T1 T2))
  (H_App : forall Delta Gamma t1 t2 T1 T2,
     has_type Delta Gamma t1 (TyFun T1 T2) -> P Delta Gamma t1 (TyFun T1 T2) ->
     has_type Delta Gamma t2 T1 -> P Delta Gamma t2 T1 ->
     P Delta Gamma (TmApp t1 t2) T2)
  (H_TAbs : forall Delta Gamma GammaS t1 K T1,
     has_type (K :: Delta) GammaS t1 T1 -> P (K :: Delta) GammaS t1 T1 ->
     GammaS = map (ren_Ty S) Gamma ->
     P Delta Gamma (TmTAbs K t1) (TyForall K T1))
  (H_TApp : forall Delta Gamma t1 K T1 S T1',
     has_type Delta Gamma t1 (TyForall K T1) -> P Delta Gamma t1 (TyForall K T1) ->
     T1' = ty_ty_betared T1 S ->
     has_kind Delta S K ->
     P Delta Gamma (TmTApp t1 S) T1')
  (H_Conv : forall Delta Gamma t T1 T2,
     has_type Delta Gamma t T1 -> P Delta Gamma t T1 ->
     T1 === T2 ->
     has_kind Delta T2 KiStar ->
     P Delta Gamma t T2)
  (H_Tuple : forall Delta Gamma ts Ts,
     Forall2 (fun t T => has_type Delta Gamma t T /\ P Delta Gamma t T) ts Ts ->
     P Delta Gamma (TmTuple ts) (TyProd Ts))
  (H_Proj : forall Delta Gamma i t1 Ts Ti,
     has_type Delta Gamma t1 (TyProd Ts) -> P Delta Gamma t1 (TyProd Ts) ->
     nth_error Ts i = Some Ti ->
     P Delta Gamma (TmProj i t1) Ti)
  (H_Inj : forall Delta Gamma i t1 Ts Ti,
     has_type Delta Gamma t1 Ti -> P Delta Gamma t1 Ti ->
     nth_error Ts i = Some Ti ->
     has_kind Delta (TySum Ts) KiStar ->
     P Delta Gamma (TmInj i t1) (TySum Ts))
  (H_Case : forall Delta Gamma t1 ts Ts S,
     has_type Delta Gamma t1 (TySum Ts) -> P Delta Gamma t1 (TySum Ts) ->
     Forall2 (fun t Ti => has_type Delta Gamma t (TyFun Ti S) /\
                          P Delta Gamma t (TyFun Ti S)) ts Ts ->
     has_kind Delta S KiStar ->
     P Delta Gamma (TmCase t1 ts) S)
  (H_Unit : forall Delta Gamma,
     P Delta Gamma TmUnit TyUnit)
  Delta Gamma t T (H : has_type Delta Gamma t T) {struct H} : P Delta Gamma t T :=
  match H in has_type Delta Gamma t T return P Delta Gamma t T with
  | T_Var Delta Gamma x T1 Hx => H_Var Delta Gamma x T1 Hx
  | T_Abs Delta Gamma T1 T2 t1 HK H1 =>
      H_Abs Delta Gamma T1 T2 t1 HK
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1)
  | T_App Delta Gamma t1 t2 T1 T2 H1 H2 =>
      H_App Delta Gamma t1 t2 T1 T2
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1)
        H2 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H2)
  | T_TAbs Delta Gamma GammaS t1 K T1 H1 Heq =>
      H_TAbs Delta Gamma GammaS t1 K T1
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1) Heq
  | T_TApp Delta Gamma t1 K T1 S2 T1' H1 Heq HK =>
      H_TApp Delta Gamma t1 K T1 S2 T1'
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1) Heq HK
  | T_Conv Delta Gamma t T1 T2 H1 Heq HK =>
      H_Conv Delta Gamma t T1 T2
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1) Heq HK
  | T_Tuple Delta Gamma ts Ts HF =>
      let fix allP ts Ts (HF : Forall2 (has_type Delta Gamma) ts Ts) :
          Forall2 (fun t T => has_type Delta Gamma t T /\ P Delta Gamma t T) ts Ts :=
          match HF with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ t T ts' Ts' HtT HF' =>
              Forall2_cons _ _
                (conj HtT (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ HtT))
                (allP ts' Ts' HF')
          end
      in H_Tuple Delta Gamma ts Ts (allP ts Ts HF)
  | T_Proj Delta Gamma i t1 Ts Ti H1 Hi =>
      H_Proj Delta Gamma i t1 Ts Ti
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1) Hi
  | T_Inj Delta Gamma i t1 Ts Ti H1 Hi HK =>
      H_Inj Delta Gamma i t1 Ts Ti
        H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1) Hi HK
  | T_Case Delta Gamma t1 ts Ts S2 H1 HF HK =>
      let fix allP ts Ts
          (HF : Forall2 (fun t Ti => has_type Delta Gamma t (TyFun Ti S2)) ts Ts) :
          Forall2 (fun t Ti => has_type Delta Gamma t (TyFun Ti S2) /\
                               P Delta Gamma t (TyFun Ti S2)) ts Ts :=
          match HF with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ t Ti ts' Ts' Hf HF' =>
              Forall2_cons _ _
                (conj Hf (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ Hf))
                (allP ts' Ts' HF')
          end
      in H_Case Delta Gamma t1 ts Ts S2
           H1 (has_type_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ _ H1)
           (allP ts Ts HF) HK
  | T_Unit Delta Gamma => H_Unit Delta Gamma
  end.

Definition wf (Delta: ty_context) (Gamma: tm_context) :=
  forall x T, nth_error Gamma x = Some T -> <[[ Delta |-- T \in * ]]>.

Ltac aunfold := unfold core.funcomp, unscoped.scons, unscoped.shift, unscoped.id.
Ltac asolve := simpl; asimpl; aunfold; simpl; try auto.
Ltac dauto := try (intros _x; destruct _x; auto). 
