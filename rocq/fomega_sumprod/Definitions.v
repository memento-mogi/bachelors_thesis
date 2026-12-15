From Stdlib Require Import List Relations.
From FomegaSumProd Require Export Syntax.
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
Notation "'L' K" := (KiList K) (in custom fomega_ki at level 40, K custom fomega_ki at level 40) : fomega_scope.

(* Types *)
Notation "<{{ T }}>" := T (T custom fomega_ty at level 99) : fomega_scope.

Notation "x" := x (in custom fomega_ty at level 0, x constr at level 0) : fomega_scope.
Notation "( T )" := T (in custom fomega_ty at level 0, T custom fomega_ty at level 99) : fomega_scope.
Notation "{ T }" := T (in custom fomega_ty at level 0, T constr at level 99, only parsing) : fomega_scope.
Notation "\:: K ',' T" := (TyAbs K T) (in custom fomega_ty at level 90, K custom fomega_ki at level 99, T custom fomega_ty at level 99) : fomega_scope.
Notation "T1 T2" := (TyApp T1 T2) (in custom fomega_ty at level 11, left associativity) : fomega_scope.
Notation "T1 ⟦ T2 ⟧" := (TyListApp T1 T2) (in custom fomega_ty at level 11, left associativity, T2 custom fomega_ty at level 99) : fomega_scope.
Notation "T1 -> T2" := (TyFun T1 T2) (in custom fomega_ty at level 50, right associativity) : fomega_scope.
Notation "-/:: K ',' T" := (TyForall K T) (in custom fomega_ty at level 90, K custom fomega_ki at level 99, T custom fomega_ty at level 99) : fomega_scope.
Notation "'Unit'" := TyUnit (in custom fomega_ty at level 0) : fomega_scope.
Notation "'Prod' T" := (TyProd T) (in custom fomega_ty at level 10, T custom fomega_ty at level 0) : fomega_scope.
Notation "'Sum' T" := (TySum T) (in custom fomega_ty at level 10, T custom fomega_ty at level 0) : fomega_scope.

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
  (H_List : forall Ts,
     Forall P Ts ->
     P (TyList Ts))
  (H_ListApp : forall T1 T2,
     P T1 -> P T2 ->
     P (TyListApp T1 T2))
  (H_Prod : forall T1,
     P T1 ->
     P (TyProd T1))
  (H_Sum : forall T1,
     P T1 ->
     P (TySum T1))
  (H_Unit :
     P TyUnit)
  T {struct T} : P T :=
  let fix allP Ts : Forall P Ts :=
      match Ts with
      | nil => Forall_nil _
      | T :: Ts' => Forall_cons _ (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T) (allP Ts')
      end
  in
  match T with
  | TyVar X => H_Var X
  | TyAbs K T1 => H_Abs K T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1)
  | TyApp T1 T2 =>
      H_App T1 T2 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1) (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T2)
  | TyFun T1 T2 =>
      H_Fun T1 T2 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1) (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T2)
  | TyForall K T1 => H_Forall K T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1)
  | TyList Ts => H_List Ts (allP Ts)
  | TyListApp T1 T2 =>
      H_ListApp T1 T2 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1) (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T2)
  | TyProd T1 => H_Prod T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1)
  | TySum T1 => H_Sum T1 (Ty_ind2 P H_Var H_Abs H_App H_Fun H_Forall H_List H_ListApp H_Prod H_Sum H_Unit T1)
  | TyUnit => H_Unit
  end.

Reserved Notation "t '-->' t'" (at level 40).

Inductive value : Tm -> Prop :=
  | v_abs : forall T t1,
      value <{ \:T, t1 }>
  | v_tyabs : forall K t1,
      value <{ \::K , t1 }>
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
         <{ t1[T] }> --> <{ t1'[T] }>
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
    where "<[[ Gamma '|--' T '\in' K ]]>" := (kinding Gamma T K) : fomega_scope.

(* nested induction principle for kinding *)
Fixpoint kinding_ind2 (P : context -> Ty -> Ki -> Prop)
  (H_TVar : forall Gamma X K1,
     ty_lookup Gamma X = Some K1 ->
     P Gamma (TyVar X) K1)
  (H_Abs : forall Gamma T1 K1 K2,
     kinding (push_ty K1 Gamma) T1 K2 -> P (push_ty K1 Gamma) T1 K2 ->
     P Gamma (TyAbs K1 T1) (KiArr K1 K2))
  (H_App : forall Gamma T1 T2 K1 K2,
     kinding Gamma T1 (KiArr K2 K1) -> P Gamma T1 (KiArr K2 K1) ->
     kinding Gamma T2 K2 -> P Gamma T2 K2 ->
     P Gamma (TyApp T1 T2) K1)
  (H_Arr : forall Gamma T1 T2,
     kinding Gamma T1 KiStar -> P Gamma T1 KiStar ->
     kinding Gamma T2 KiStar -> P Gamma T2 KiStar ->
     P Gamma (TyFun T1 T2) KiStar)
  (H_All : forall Gamma T1 K1,
     kinding (push_ty K1 Gamma) T1 KiStar -> P (push_ty K1 Gamma) T1 KiStar ->
     P Gamma (TyForall K1 T1) KiStar)
  (H_List : forall Gamma Ts K,
     Forall (fun T => kinding Gamma T K /\ P Gamma T K) Ts ->
     P Gamma (TyList Ts) (KiList K))
  (H_ListApp : forall Gamma T1 T2 K1 K2,
     kinding Gamma T1 (KiArr K2 K1) -> P Gamma T1 (KiArr K2 K1) ->
     kinding Gamma T2 (KiList K2) -> P Gamma T2 (KiList K2) ->
     P Gamma (TyListApp T1 T2) (KiList K1))
  (H_Prod : forall Gamma T1,
     kinding Gamma T1 (KiList KiStar) -> P Gamma T1 (KiList KiStar) ->
     P Gamma (TyProd T1) KiStar)
  (H_Sum : forall Gamma T1,
     kinding Gamma T1 (KiList KiStar) -> P Gamma T1 (KiList KiStar) ->
     P Gamma (TySum T1) KiStar)
  (H_Unit : forall Gamma,
     P Gamma TyUnit KiStar)
  Gamma T K (H : kinding Gamma T K) {struct H} : P Gamma T K :=
  match H in kinding Gamma T K return P Gamma T K with
  | K_TVar Gamma X K1 HX => H_TVar Gamma X K1 HX
  | K_Abs Gamma T1 K1 K2 H1 =>
      H_Abs Gamma T1 K1 K2 H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
  | K_App Gamma T1 T2 K1 K2 H1 H2 =>
      H_App Gamma T1 T2 K1 K2
        H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
        H2 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H2)
  | K_Arr Gamma T1 T2 H1 H2 =>
      H_Arr Gamma T1 T2
        H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
        H2 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H2)
  | K_All Gamma T1 K1 H1 =>
      H_All Gamma T1 K1 H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
  | K_List Gamma Ts K HF =>
      let fix allP Ts (HF : Forall (fun T => kinding Gamma T K) Ts) :
          Forall (fun T => kinding Gamma T K /\ P Gamma T K) Ts :=
          match HF with
          | Forall_nil _ => Forall_nil _
          | @Forall_cons _ _ T Ts' HT HF' =>
              Forall_cons _ (conj HT (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ HT)) (allP Ts' HF')
          end
      in H_List Gamma Ts K (allP Ts HF)
  | K_ListApp Gamma T1 T2 K1 K2 H1 H2 =>
      H_ListApp Gamma T1 T2 K1 K2
        H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
        H2 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H2)
  | K_Prod Gamma T1 H1 =>
      H_Prod Gamma T1 H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
  | K_Sum Gamma T1 H1 =>
      H_Sum Gamma T1 H1 (kinding_ind2 P H_TVar H_Abs H_App H_Arr H_All H_List H_ListApp H_Prod H_Sum H_Unit _ _ _ H1)
  | K_Unit Gamma => H_Unit Gamma
  end.

Definition ty_ty_betared (T1 T2 : Ty) : Ty :=
  subst_Ty (scons T2 TyVar) T1.

Reserved Notation "T ==> T'" (at level 97).

Inductive type_par : Ty -> Ty -> Prop :=
  | TYPAR_Var : forall (X : nat),
      <{{ X }}> ==> <{{ X }}>
  | TYPAR_Unit :
      <{{ Unit }}> ==> <{{ Unit }}>
  | TYPAR_Lam : forall K1 T2 T2',
      T2 ==> T2' ->
      <{{ \::K1, T2 }}> ==> <{{ \::K1, T2' }}>
  | TYPAR_App : forall T1 T1' T2 T2',
      T1 ==> T1' ->
      T2 ==> T2' ->
      <{{ T1 T2 }}> ==> <{{ T1' T2' }}>
  | TYPAR_LamApp : forall K T1 T1' T2 T2' S,
      T1 ==> T1' ->
      T2 ==> T2' ->
      S = ty_ty_betared T1' T2' ->
      <{{ (\::K, T1) T2 }}> ==> S
  | TYPAR_Arr : forall T1 T1' T2 T2',
      T1 ==> T1' ->
      T2 ==> T2' ->
      <{{ T1 -> T2 }}> ==> <{{ T1' -> T2' }}>
  | TYPAR_Scheme : forall K1 T2 T2',
      T2 ==> T2' ->
      <{{ -/::K1, T2 }}> ==> <{{ -/::K1, T2' }}>
  | TYPAR_List : forall Ts Ts',
      Forall2 type_par Ts Ts' ->
      <{{ {TyList Ts} }}> ==> <{{ {TyList Ts'} }}>
  | TYPAR_ListApp : forall T1 T1' T2 T2',
      T1 ==> T1' ->
      T2 ==> T2' ->
      <{{ T1 ⟦T2⟧ }}> ==> <{{ T1' ⟦T2'⟧ }}>
  | TYPAR_ListAppList : forall T1 T1' Ts Ts' S,
      T1 ==> T1' ->
      Forall2 type_par Ts Ts' ->
      S = TyList (map (TyApp T1') Ts') ->
      <{{ T1 ⟦{TyList Ts}⟧ }}> ==> S
  | TYPAR_Prod : forall T1 T1',
      T1 ==> T1' ->
      <{{ Prod T1 }}> ==> <{{ Prod T1' }}>
  | TYPAR_Sum : forall T1 T1',
      T1 ==> T1' ->
      <{{ Sum T1 }}> ==> <{{ Sum T1' }}>
where " T ==> T' " := (type_par T T') : fomega_scope.

(* nested induction principle for type_par *)
Fixpoint type_par_ind2 (P : Ty -> Ty -> Prop)
  (H_Var : forall (X : nat),
     P (TyVar X) (TyVar X))
  (H_Unit :
     P TyUnit TyUnit)
  (H_Abs : forall K1 T2 T2',
     type_par T2 T2' -> P T2 T2' ->
     P (TyAbs K1 T2) (TyAbs K1 T2'))
  (H_App : forall T1 T1' T2 T2',
     type_par T1 T1' -> P T1 T1' ->
     type_par T2 T2' -> P T2 T2' ->
     P (TyApp T1 T2) (TyApp T1' T2'))
  (H_Red : forall K T1 T1' T2 T2' S,
     type_par T1 T1' -> P T1 T1' ->
     type_par T2 T2' -> P T2 T2' ->
     S = ty_ty_betared T1' T2' ->
     P (TyApp (TyAbs K T1) T2) S)
  (H_Arr : forall T1 T1' T2 T2',
     type_par T1 T1' -> P T1 T1' ->
     type_par T2 T2' -> P T2 T2' ->
     P (TyFun T1 T2) (TyFun T1' T2'))
  (H_All : forall K1 T2 T2',
     type_par T2 T2' -> P T2 T2' ->
     P (TyForall K1 T2) (TyForall K1 T2'))
  (H_List : forall Ts Ts',
     Forall2 (fun T T' => type_par T T' /\ P T T') Ts Ts' ->
     P (TyList Ts) (TyList Ts'))
  (H_ListApp : forall T1 T1' T2 T2',
     type_par T1 T1' -> P T1 T1' ->
     type_par T2 T2' -> P T2 T2' ->
     P (TyListApp T1 T2) (TyListApp T1' T2'))
  (H_ListAppList : forall T1 T1' Ts Ts' S,
     type_par T1 T1' -> P T1 T1' ->
     Forall2 (fun T T' => type_par T T' /\ P T T') Ts Ts' ->
     S = TyList (map (TyApp T1') Ts') ->
     P (TyListApp T1 (TyList Ts)) S)
  (H_Prod : forall T1 T1',
     type_par T1 T1' -> P T1 T1' ->
     P (TyProd T1) (TyProd T1'))
  (H_Sum : forall T1 T1',
     type_par T1 T1' -> P T1 T1' ->
     P (TySum T1) (TySum T1'))
  T T' (H : type_par T T') {struct H} : P T T' :=
  let fix allP Ts Ts' (HF : Forall2 type_par Ts Ts') :
      Forall2 (fun T T' => type_par T T' /\ P T T') Ts Ts' :=
      match HF with
      | Forall2_nil _ => Forall2_nil _
      | @Forall2_cons _ _ _ T T' Ts1 Ts1' HT HF' =>
          Forall2_cons _ _ (conj HT (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ HT)) (allP Ts1 Ts1' HF')
      end
  in
  match H in type_par T T' return P T T' with
  | TYPAR_Var X => H_Var X
  | TYPAR_Unit => H_Unit
  | TYPAR_Lam K1 T2 T2' H1 =>
      H_Abs K1 T2 T2' H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
  | TYPAR_App T1 T1' T2 T2' H1 H2 =>
      H_App T1 T1' T2 T2'
        H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
        H2 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H2)
  | TYPAR_LamApp K T1 T1' T2 T2' S3 H1 H2 Heq =>
      H_Red K T1 T1' T2 T2' S3
        H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
        H2 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H2) Heq
  | TYPAR_Arr T1 T1' T2 T2' H1 H2 =>
      H_Arr T1 T1' T2 T2'
        H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
        H2 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H2)
  | TYPAR_Scheme K1 T2 T2' H1 =>
      H_All K1 T2 T2' H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
  | TYPAR_List Ts Ts' HF => H_List Ts Ts' (allP Ts Ts' HF)
  | TYPAR_ListApp T1 T1' T2 T2' H1 H2 =>
      H_ListApp T1 T1' T2 T2'
        H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
        H2 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H2)
  | TYPAR_ListAppList T1 T1' Ts Ts' S3 H1 HF Heq =>
      H_ListAppList T1 T1' Ts Ts' S3
        H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1) (allP Ts Ts' HF) Heq
  | TYPAR_Prod T1 T1' H1 =>
      H_Prod T1 T1' H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
  | TYPAR_Sum T1 T1' H1 =>
      H_Sum T1 T1' H1 (type_par_ind2 P H_Var H_Unit H_Abs H_App H_Red H_Arr H_All H_List H_ListApp H_ListAppList H_Prod H_Sum _ _ H1)
  end.

(* multi-step parallel reduction *)
Notation "T ==>* T'" := (clos_refl_trans_1n Ty type_par T T') (at level 97) : fomega_scope.

Definition type_eq T1 T2 := clos_refl_sym_trans_1n Ty type_par T1 T2.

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
  | T_Case : forall Gamma t1 ts Ts S,
      <[ Gamma |-- t1 \in Sum {TyList Ts} ]> ->
      Forall2 (fun t Ti => <[ Gamma |-- t \in Ti -> S ]>) ts Ts ->
      <[[ Gamma |-- S \in * ]]> ->
      <[ Gamma |-- case t1 of ts \in S ]>
  | T_Unit : forall Gamma,
      <[ Gamma |-- unit \in Unit ]>

    where "<[ Gamma '|--' t '\in' T ]>" := (typing Gamma t T) : fomega_scope.

(* nested induction principle for typing  *)
Fixpoint typing_ind2 (P : context -> Tm -> Ty -> Prop)
  (H_Var : forall Gamma x T1,
     tm_lookup Gamma x = Some T1 ->
     P Gamma (TmVar x) T1)
  (H_Abs : forall Gamma T1 T2 t1,
     kinding Gamma T1 KiStar ->
     typing (push_tm T1 Gamma) t1 T2 -> P (push_tm T1 Gamma) t1 T2 ->
     P Gamma (TmAbs T1 t1) (TyFun T1 T2))
  (H_App : forall Gamma t1 t2 T1 T2,
     typing Gamma t1 (TyFun T1 T2) -> P Gamma t1 (TyFun T1 T2) ->
     typing Gamma t2 T1 -> P Gamma t2 T1 ->
     P Gamma (TmApp t1 t2) T2)
  (H_TAbs : forall Gamma GammaS t1 K T1,
     typing GammaS t1 T1 -> P GammaS t1 T1 ->
     GammaS = Gamma ,:: K ->
     P Gamma (TmTAbs K t1) (TyForall K T1))
  (H_TApp : forall Gamma t1 K T1 S T1',
     typing Gamma t1 (TyForall K T1) -> P Gamma t1 (TyForall K T1) ->
     T1' = ty_ty_betared T1 S ->
     kinding Gamma S K ->
     P Gamma (TmTApp t1 S) T1')
  (H_Conv : forall Gamma t T1 T2,
     typing Gamma t T1 -> P Gamma t T1 ->
     T1 === T2 ->
     kinding Gamma T2 KiStar ->
     P Gamma t T2)
  (H_Tuple : forall Gamma ts Ts,
     Forall2 (fun t T => typing Gamma t T /\ P Gamma t T) ts Ts ->
     P Gamma (TmTuple ts) (TyProd (TyList Ts)))
  (H_Proj : forall Gamma i t1 Ts Ti,
     typing Gamma t1 (TyProd (TyList Ts)) -> P Gamma t1 (TyProd (TyList Ts)) ->
     nth_error Ts i = Some Ti ->
     P Gamma (TmProj i t1) Ti)
  (H_Inj : forall Gamma i t1 Ts Ti,
     typing Gamma t1 Ti -> P Gamma t1 Ti ->
     nth_error Ts i = Some Ti ->
     kinding Gamma (TySum (TyList Ts)) KiStar ->
     P Gamma (TmInj i t1) (TySum (TyList Ts)))
  (H_Case : forall Gamma t1 ts Ts S,
     typing Gamma t1 (TySum (TyList Ts)) -> P Gamma t1 (TySum (TyList Ts)) ->
     Forall2 (fun t Ti => typing Gamma t (TyFun Ti S) /\
                          P Gamma t (TyFun Ti S)) ts Ts ->
     kinding Gamma S KiStar ->
     P Gamma (TmCase t1 ts) S)
  (H_Unit : forall Gamma,
     P Gamma TmUnit TyUnit)
  Gamma t T (H : typing Gamma t T) {struct H} : P Gamma t T :=
  match H in typing Gamma t T return P Gamma t T with
  | T_Var Gamma x T1 Hx => H_Var Gamma x T1 Hx
  | T_Abs Gamma T1 T2 t1 HK H1 =>
      H_Abs Gamma T1 T2 t1 HK
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1)
  | T_App Gamma t1 t2 T1 T2 H1 H2 =>
      H_App Gamma t1 t2 T1 T2
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1)
        H2 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H2)
  | T_TAbs Gamma GammaS t1 K T1 H1 Heq =>
      H_TAbs Gamma GammaS t1 K T1
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1) Heq
  | T_TApp Gamma t1 K T1 S2 T1' H1 Heq HK =>
      H_TApp Gamma t1 K T1 S2 T1'
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1) Heq HK
  | T_Conv Gamma t T1 T2 H1 Heq HK =>
      H_Conv Gamma t T1 T2
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1) Heq HK
  | T_Tuple Gamma ts Ts HF =>
      let fix allP ts Ts (HF : Forall2 (typing Gamma) ts Ts) :
          Forall2 (fun t T => typing Gamma t T /\ P Gamma t T) ts Ts :=
          match HF with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ t T ts' Ts' HtT HF' =>
              Forall2_cons _ _
                (conj HtT (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ HtT))
                (allP ts' Ts' HF')
          end
      in H_Tuple Gamma ts Ts (allP ts Ts HF)
  | T_Proj Gamma i t1 Ts Ti H1 Hi =>
      H_Proj Gamma i t1 Ts Ti
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1) Hi
  | T_Inj Gamma i t1 Ts Ti H1 Hi HK =>
      H_Inj Gamma i t1 Ts Ti
        H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1) Hi HK
  | T_Case Gamma t1 ts Ts S2 H1 HF HK =>
      let fix allP ts Ts
          (HF : Forall2 (fun t Ti => typing Gamma t (TyFun Ti S2)) ts Ts) :
          Forall2 (fun t Ti => typing Gamma t (TyFun Ti S2) /\
                               P Gamma t (TyFun Ti S2)) ts Ts :=
          match HF with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ t Ti ts' Ts' Hf HF' =>
              Forall2_cons _ _
                (conj Hf (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ Hf))
                (allP ts' Ts' HF')
          end
      in H_Case Gamma t1 ts Ts S2
           H1 (typing_ind2 P H_Var H_Abs H_App H_TAbs H_TApp H_Conv H_Tuple H_Proj H_Inj H_Case H_Unit _ _ _ H1)
           (allP ts Ts HF) HK
  | T_Unit Gamma => H_Unit Gamma
  end.

Definition wf (Gamma : context) :=
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.

Ltac aunfold := unfold core.funcomp, unscoped.scons, unscoped.shift, unscoped.id.
Ltac asolve := simpl; asimpl; aunfold; simpl; try auto.
Ltac dauto := try (intros _x; destruct _x; auto). 
