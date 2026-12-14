Require Import core unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive Ki : Type :=
  | KiStar : Ki
  | KiPi : Ty -> Ki -> Ki
  | KiTPi : Ki -> Ki -> Ki
  | KiList : Ki -> Ki
with Ty : Type :=
  | TyVar : nat -> Ty
  | TyPi : Ty -> Ty -> Ty
  | TyAbs : Ty -> Ty -> Ty
  | TyTmApp : Ty -> Tm -> Ty
  | TyForall : Ki -> Ty -> Ty
  | TyTAbs : Ki -> Ty -> Ty
  | TyTApp : Ty -> Ty -> Ty
  | TyList : list (Ty) -> Ty
  | TyListApp : Ty -> Ty -> Ty
  | TyProd : Ty -> Ty
  | TySum : Ty -> Ty
  | TyUnit : Ty
with Tm : Type :=
  | TmVar : nat -> Tm
  | TmAbs : Ty -> Tm -> Tm
  | TmApp : Tm -> Tm -> Tm
  | TmTAbs : Ki -> Tm -> Tm
  | TmTApp : Tm -> Ty -> Tm
  | TmTuple : list (Tm) -> Tm
  | TmProj : nat -> Tm -> Tm
  | TmInj : nat -> Tm -> Tm
  | TmCase : Tm -> list (Tm) -> Tm
  | TmUnit : Tm.

Lemma congr_KiStar : KiStar = KiStar.
Proof.
exact (eq_refl).
Qed.

Lemma congr_KiPi {s0 : Ty} {s1 : Ki} {t0 : Ty} {t1 : Ki} (H0 : s0 = t0)
  (H1 : s1 = t1) : KiPi s0 s1 = KiPi t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => KiPi x s1) H0))
         (ap (fun x => KiPi t0 x) H1)).
Qed.

Lemma congr_KiTPi {s0 : Ki} {s1 : Ki} {t0 : Ki} {t1 : Ki} (H0 : s0 = t0)
  (H1 : s1 = t1) : KiTPi s0 s1 = KiTPi t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => KiTPi x s1) H0))
         (ap (fun x => KiTPi t0 x) H1)).
Qed.

Lemma congr_KiList {s0 : Ki} {t0 : Ki} (H0 : s0 = t0) : KiList s0 = KiList t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => KiList x) H0)).
Qed.

Lemma congr_TyPi {s0 : Ty} {s1 : Ty} {t0 : Ty} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyPi s0 s1 = TyPi t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyPi x s1) H0))
         (ap (fun x => TyPi t0 x) H1)).
Qed.

Lemma congr_TyAbs {s0 : Ty} {s1 : Ty} {t0 : Ty} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyAbs s0 s1 = TyAbs t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyAbs x s1) H0))
         (ap (fun x => TyAbs t0 x) H1)).
Qed.

Lemma congr_TyTmApp {s0 : Ty} {s1 : Tm} {t0 : Ty} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyTmApp s0 s1 = TyTmApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyTmApp x s1) H0))
         (ap (fun x => TyTmApp t0 x) H1)).
Qed.

Lemma congr_TyForall {s0 : Ki} {s1 : Ty} {t0 : Ki} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyForall s0 s1 = TyForall t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyForall x s1) H0))
         (ap (fun x => TyForall t0 x) H1)).
Qed.

Lemma congr_TyTAbs {s0 : Ki} {s1 : Ty} {t0 : Ki} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyTAbs s0 s1 = TyTAbs t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyTAbs x s1) H0))
         (ap (fun x => TyTAbs t0 x) H1)).
Qed.

Lemma congr_TyTApp {s0 : Ty} {s1 : Ty} {t0 : Ty} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyTApp s0 s1 = TyTApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyTApp x s1) H0))
         (ap (fun x => TyTApp t0 x) H1)).
Qed.

Lemma congr_TyList {s0 : list (Ty)} {t0 : list (Ty)} (H0 : s0 = t0) :
  TyList s0 = TyList t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TyList x) H0)).
Qed.

Lemma congr_TyListApp {s0 : Ty} {s1 : Ty} {t0 : Ty} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TyListApp s0 s1 = TyListApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TyListApp x s1) H0))
         (ap (fun x => TyListApp t0 x) H1)).
Qed.

Lemma congr_TyProd {s0 : Ty} {t0 : Ty} (H0 : s0 = t0) : TyProd s0 = TyProd t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TyProd x) H0)).
Qed.

Lemma congr_TySum {s0 : Ty} {t0 : Ty} (H0 : s0 = t0) : TySum s0 = TySum t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TySum x) H0)).
Qed.

Lemma congr_TyUnit : TyUnit = TyUnit.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TmAbs {s0 : Ty} {s1 : Tm} {t0 : Ty} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmAbs s0 s1 = TmAbs t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmAbs x s1) H0))
         (ap (fun x => TmAbs t0 x) H1)).
Qed.

Lemma congr_TmApp {s0 : Tm} {s1 : Tm} {t0 : Tm} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmApp s0 s1 = TmApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmApp x s1) H0))
         (ap (fun x => TmApp t0 x) H1)).
Qed.

Lemma congr_TmTAbs {s0 : Ki} {s1 : Tm} {t0 : Ki} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmTAbs s0 s1 = TmTAbs t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmTAbs x s1) H0))
         (ap (fun x => TmTAbs t0 x) H1)).
Qed.

Lemma congr_TmTApp {s0 : Tm} {s1 : Ty} {t0 : Tm} {t1 : Ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmTApp s0 s1 = TmTApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmTApp x s1) H0))
         (ap (fun x => TmTApp t0 x) H1)).
Qed.

Lemma congr_TmTuple {s0 : list (Tm)} {t0 : list (Tm)} (H0 : s0 = t0) :
  TmTuple s0 = TmTuple t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TmTuple x) H0)).
Qed.

Lemma congr_TmProj {s0 : nat} {s1 : Tm} {t0 : nat} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmProj s0 s1 = TmProj t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmProj x s1) H0))
         (ap (fun x => TmProj t0 x) H1)).
Qed.

Lemma congr_TmInj {s0 : nat} {s1 : Tm} {t0 : nat} {t1 : Tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : TmInj s0 s1 = TmInj t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmInj x s1) H0))
         (ap (fun x => TmInj t0 x) H1)).
Qed.

Lemma congr_TmCase {s0 : Tm} {s1 : list (Tm)} {t0 : Tm} {t1 : list (Tm)}
  (H0 : s0 = t0) (H1 : s1 = t1) : TmCase s0 s1 = TmCase t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TmCase x s1) H0))
         (ap (fun x => TmCase t0 x) H1)).
Qed.

Lemma congr_TmUnit : TmUnit = TmUnit.
Proof.
exact (eq_refl).
Qed.

Lemma upRen_Ty_Ty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_Ty_Tm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_Tm_Ty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_Tm_Tm (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Ki) {struct s}
   :
Ki :=
  match s with
  | KiStar => KiStar
  | KiPi s0 s1 =>
      KiPi (ren_Ty xi_Ty xi_Tm s0)
        (ren_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) s1)
  | KiTPi s0 s1 =>
      KiTPi (ren_Ki xi_Ty xi_Tm s0)
        (ren_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) s1)
  | KiList s0 => KiList (ren_Ki xi_Ty xi_Tm s0)
  end
with ren_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Ty) {struct s} :
Ty :=
  match s with
  | TyVar s0 => TyVar (xi_Ty s0)
  | TyPi s0 s1 =>
      TyPi (ren_Ty xi_Ty xi_Tm s0)
        (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) s1)
  | TyAbs s0 s1 =>
      TyAbs (ren_Ty xi_Ty xi_Tm s0)
        (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) s1)
  | TyTmApp s0 s1 => TyTmApp (ren_Ty xi_Ty xi_Tm s0) (ren_Tm xi_Ty xi_Tm s1)
  | TyForall s0 s1 =>
      TyForall (ren_Ki xi_Ty xi_Tm s0)
        (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) s1)
  | TyTAbs s0 s1 =>
      TyTAbs (ren_Ki xi_Ty xi_Tm s0)
        (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) s1)
  | TyTApp s0 s1 => TyTApp (ren_Ty xi_Ty xi_Tm s0) (ren_Ty xi_Ty xi_Tm s1)
  | TyList s0 => TyList (list_map (ren_Ty xi_Ty xi_Tm) s0)
  | TyListApp s0 s1 =>
      TyListApp (ren_Ty xi_Ty xi_Tm s0) (ren_Ty xi_Ty xi_Tm s1)
  | TyProd s0 => TyProd (ren_Ty xi_Ty xi_Tm s0)
  | TySum s0 => TySum (ren_Ty xi_Ty xi_Tm s0)
  | TyUnit => TyUnit
  end
with ren_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Tm) {struct s} :
Tm :=
  match s with
  | TmVar s0 => TmVar (xi_Tm s0)
  | TmAbs s0 s1 =>
      TmAbs (ren_Ty xi_Ty xi_Tm s0)
        (ren_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) s1)
  | TmApp s0 s1 => TmApp (ren_Tm xi_Ty xi_Tm s0) (ren_Tm xi_Ty xi_Tm s1)
  | TmTAbs s0 s1 =>
      TmTAbs (ren_Ki xi_Ty xi_Tm s0)
        (ren_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) s1)
  | TmTApp s0 s1 => TmTApp (ren_Tm xi_Ty xi_Tm s0) (ren_Ty xi_Ty xi_Tm s1)
  | TmTuple s0 => TmTuple (list_map (ren_Tm xi_Ty xi_Tm) s0)
  | TmProj s0 s1 => TmProj s0 (ren_Tm xi_Ty xi_Tm s1)
  | TmInj s0 s1 => TmInj s0 (ren_Tm xi_Ty xi_Tm s1)
  | TmCase s0 s1 =>
      TmCase (ren_Tm xi_Ty xi_Tm s0) (list_map (ren_Tm xi_Ty xi_Tm) s1)
  | TmUnit => TmUnit
  end.

Lemma up_Ty_Ty (sigma : nat -> Ty) : nat -> Ty.
Proof.
exact (scons (TyVar var_zero) (funcomp (ren_Ty shift id) sigma)).
Defined.

Lemma up_Ty_Tm (sigma : nat -> Tm) : nat -> Tm.
Proof.
exact (funcomp (ren_Tm shift id) sigma).
Defined.

Lemma up_Tm_Ty (sigma : nat -> Ty) : nat -> Ty.
Proof.
exact (funcomp (ren_Ty id shift) sigma).
Defined.

Lemma up_Tm_Tm (sigma : nat -> Tm) : nat -> Tm.
Proof.
exact (scons (TmVar var_zero) (funcomp (ren_Tm id shift) sigma)).
Defined.

Fixpoint subst_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) (s : Ki)
{struct s} : Ki :=
  match s with
  | KiStar => KiStar
  | KiPi s0 s1 =>
      KiPi (subst_Ty sigma_Ty sigma_Tm s0)
        (subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) s1)
  | KiTPi s0 s1 =>
      KiTPi (subst_Ki sigma_Ty sigma_Tm s0)
        (subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) s1)
  | KiList s0 => KiList (subst_Ki sigma_Ty sigma_Tm s0)
  end
with subst_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) (s : Ty) {struct
 s} :
Ty :=
  match s with
  | TyVar s0 => sigma_Ty s0
  | TyPi s0 s1 =>
      TyPi (subst_Ty sigma_Ty sigma_Tm s0)
        (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) s1)
  | TyAbs s0 s1 =>
      TyAbs (subst_Ty sigma_Ty sigma_Tm s0)
        (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) s1)
  | TyTmApp s0 s1 =>
      TyTmApp (subst_Ty sigma_Ty sigma_Tm s0) (subst_Tm sigma_Ty sigma_Tm s1)
  | TyForall s0 s1 =>
      TyForall (subst_Ki sigma_Ty sigma_Tm s0)
        (subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) s1)
  | TyTAbs s0 s1 =>
      TyTAbs (subst_Ki sigma_Ty sigma_Tm s0)
        (subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) s1)
  | TyTApp s0 s1 =>
      TyTApp (subst_Ty sigma_Ty sigma_Tm s0) (subst_Ty sigma_Ty sigma_Tm s1)
  | TyList s0 => TyList (list_map (subst_Ty sigma_Ty sigma_Tm) s0)
  | TyListApp s0 s1 =>
      TyListApp (subst_Ty sigma_Ty sigma_Tm s0)
        (subst_Ty sigma_Ty sigma_Tm s1)
  | TyProd s0 => TyProd (subst_Ty sigma_Ty sigma_Tm s0)
  | TySum s0 => TySum (subst_Ty sigma_Ty sigma_Tm s0)
  | TyUnit => TyUnit
  end
with subst_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) (s : Tm) {struct
 s} :
Tm :=
  match s with
  | TmVar s0 => sigma_Tm s0
  | TmAbs s0 s1 =>
      TmAbs (subst_Ty sigma_Ty sigma_Tm s0)
        (subst_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) s1)
  | TmApp s0 s1 =>
      TmApp (subst_Tm sigma_Ty sigma_Tm s0) (subst_Tm sigma_Ty sigma_Tm s1)
  | TmTAbs s0 s1 =>
      TmTAbs (subst_Ki sigma_Ty sigma_Tm s0)
        (subst_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) s1)
  | TmTApp s0 s1 =>
      TmTApp (subst_Tm sigma_Ty sigma_Tm s0) (subst_Ty sigma_Ty sigma_Tm s1)
  | TmTuple s0 => TmTuple (list_map (subst_Tm sigma_Ty sigma_Tm) s0)
  | TmProj s0 s1 => TmProj s0 (subst_Tm sigma_Ty sigma_Tm s1)
  | TmInj s0 s1 => TmInj s0 (subst_Tm sigma_Ty sigma_Tm s1)
  | TmCase s0 s1 =>
      TmCase (subst_Tm sigma_Ty sigma_Tm s0)
        (list_map (subst_Tm sigma_Ty sigma_Tm) s1)
  | TmUnit => TmUnit
  end.

Lemma upId_Ty_Ty (sigma : nat -> Ty) (Eq : forall x, sigma x = TyVar x) :
  forall x, up_Ty_Ty sigma x = TyVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Ty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upId_Ty_Tm (sigma : nat -> Tm) (Eq : forall x, sigma x = TmVar x) :
  forall x, up_Ty_Tm sigma x = TmVar x.
Proof.
exact (fun n => ap (ren_Tm shift id) (Eq n)).
Qed.

Lemma upId_Tm_Ty (sigma : nat -> Ty) (Eq : forall x, sigma x = TyVar x) :
  forall x, up_Tm_Ty sigma x = TyVar x.
Proof.
exact (fun n => ap (ren_Ty id shift) (Eq n)).
Qed.

Lemma upId_Tm_Tm (sigma : nat -> Tm) (Eq : forall x, sigma x = TmVar x) :
  forall x, up_Tm_Tm sigma x = TmVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = TyVar x)
(Eq_Tm : forall x, sigma_Tm x = TmVar x) (s : Ki) {struct s} :
subst_Ki sigma_Ty sigma_Tm s = s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upId_Tm_Ty _ Eq_Ty) (upId_Tm_Tm _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi (idSubst_Ki sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upId_Ty_Ty _ Eq_Ty) (upId_Ty_Tm _ Eq_Tm) s1)
  | KiList s0 => congr_KiList (idSubst_Ki sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  end
with idSubst_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = TyVar x)
(Eq_Tm : forall x, sigma_Tm x = TmVar x) (s : Ty) {struct s} :
subst_Ty sigma_Ty sigma_Tm s = s :=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upId_Tm_Ty _ Eq_Ty) (upId_Tm_Tm _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upId_Tm_Ty _ Eq_Ty) (upId_Tm_Tm _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall (idSubst_Ki sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upId_Ty_Ty _ Eq_Ty) (upId_Ty_Tm _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs (idSubst_Ki sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upId_Ty_Ty _ Eq_Ty) (upId_Ty_Tm _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList (list_id (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm) s0)
  | TyListApp s0 s1 =>
      congr_TyListApp (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyProd s0 => congr_TyProd (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  | TySum s0 => congr_TySum (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with idSubst_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = TyVar x)
(Eq_Tm : forall x, sigma_Tm x = TmVar x) (s : Tm) {struct s} :
subst_Tm sigma_Ty sigma_Tm s = s :=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upId_Tm_Ty _ Eq_Ty) (upId_Tm_Tm _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs (idSubst_Ki sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upId_Ty_Ty _ Eq_Ty) (upId_Ty_Tm _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (idSubst_Ty sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple (list_id (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm) s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0) (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0) (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (list_id (idSubst_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm) s1)
  | TmUnit => congr_TmUnit
  end.

Lemma upExtRen_Ty_Ty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_Ty_Ty xi x = upRen_Ty_Ty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Lemma upExtRen_Ty_Tm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_Ty_Tm xi x = upRen_Ty_Tm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_Tm_Ty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_Tm_Ty xi x = upRen_Tm_Ty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_Tm_Tm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_Tm_Tm xi x = upRen_Tm_Tm zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat)
(Eq_Ty : forall x, xi_Ty x = zeta_Ty x)
(Eq_Tm : forall x, xi_Tm x = zeta_Tm x) (s : Ki) {struct s} :
ren_Ki xi_Ty xi_Tm s = ren_Ki zeta_Ty zeta_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm)
           (upExtRen_Tm_Ty _ _ Eq_Ty) (upExtRen_Tm_Tm _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi (extRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm)
           (upExtRen_Ty_Ty _ _ Eq_Ty) (upExtRen_Ty_Tm _ _ Eq_Tm) s1)
  | KiList s0 =>
      congr_KiList (extRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
  end
with extRen_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat)
(Eq_Ty : forall x, xi_Ty x = zeta_Ty x)
(Eq_Tm : forall x, xi_Tm x = zeta_Tm x) (s : Ty) {struct s} :
ren_Ty xi_Ty xi_Tm s = ren_Ty zeta_Ty zeta_Tm s :=
  match s with
  | TyVar s0 => ap (TyVar) (Eq_Ty s0)
  | TyPi s0 s1 =>
      congr_TyPi (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm)
           (upExtRen_Tm_Ty _ _ Eq_Ty) (upExtRen_Tm_Tm _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm)
           (upExtRen_Tm_Ty _ _ Eq_Ty) (upExtRen_Tm_Tm _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall (extRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm)
           (upExtRen_Ty_Ty _ _ Eq_Ty) (upExtRen_Ty_Tm _ _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs (extRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm)
           (upExtRen_Ty_Ty _ _ Eq_Ty) (upExtRen_Ty_Tm _ _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_ext (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm) s0)
  | TyListApp s0 s1 =>
      congr_TyListApp (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
  | TySum s0 =>
      congr_TySum (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with extRen_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat)
(Eq_Ty : forall x, xi_Ty x = zeta_Ty x)
(Eq_Tm : forall x, xi_Tm x = zeta_Tm x) (s : Tm) {struct s} :
ren_Tm xi_Ty xi_Tm s = ren_Tm zeta_Ty zeta_Tm s :=
  match s with
  | TmVar s0 => ap (TmVar) (Eq_Tm s0)
  | TmAbs s0 s1 =>
      congr_TmAbs (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm)
           (upExtRen_Tm_Ty _ _ Eq_Ty) (upExtRen_Tm_Tm _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs (extRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm)
           (upExtRen_Ty_Ty _ _ Eq_Ty) (upExtRen_Ty_Tm _ _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (extRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_ext (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm) s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm s0)
        (list_ext (extRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm Eq_Ty Eq_Tm) s1)
  | TmUnit => congr_TmUnit
  end.

Lemma upExt_Ty_Ty (sigma : nat -> Ty) (tau : nat -> Ty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_Ty_Ty sigma x = up_Ty_Ty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Ty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upExt_Ty_Tm (sigma : nat -> Tm) (tau : nat -> Tm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_Ty_Tm sigma x = up_Ty_Tm tau x.
Proof.
exact (fun n => ap (ren_Tm shift id) (Eq n)).
Qed.

Lemma upExt_Tm_Ty (sigma : nat -> Ty) (tau : nat -> Ty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_Tm_Ty sigma x = up_Tm_Ty tau x.
Proof.
exact (fun n => ap (ren_Ty id shift) (Eq n)).
Qed.

Lemma upExt_Tm_Tm (sigma : nat -> Tm) (tau : nat -> Tm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_Tm_Tm sigma x = up_Tm_Tm tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = tau_Ty x)
(Eq_Tm : forall x, sigma_Tm x = tau_Tm x) (s : Ki) {struct s} :
subst_Ki sigma_Ty sigma_Tm s = subst_Ki tau_Ty tau_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (up_Tm_Ty tau_Ty)
           (up_Tm_Tm tau_Tm) (upExt_Tm_Ty _ _ Eq_Ty) (upExt_Tm_Tm _ _ Eq_Tm)
           s1)
  | KiTPi s0 s1 =>
      congr_KiTPi (ext_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (up_Ty_Ty tau_Ty)
           (up_Ty_Tm tau_Tm) (upExt_Ty_Ty _ _ Eq_Ty) (upExt_Ty_Tm _ _ Eq_Tm)
           s1)
  | KiList s0 =>
      congr_KiList (ext_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
  end
with ext_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = tau_Ty x)
(Eq_Tm : forall x, sigma_Tm x = tau_Tm x) (s : Ty) {struct s} :
subst_Ty sigma_Ty sigma_Tm s = subst_Ty tau_Ty tau_Tm s :=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (up_Tm_Ty tau_Ty)
           (up_Tm_Tm tau_Tm) (upExt_Tm_Ty _ _ Eq_Ty) (upExt_Tm_Tm _ _ Eq_Tm)
           s1)
  | TyAbs s0 s1 =>
      congr_TyAbs (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (up_Tm_Ty tau_Ty)
           (up_Tm_Tm tau_Tm) (upExt_Tm_Ty _ _ Eq_Ty) (upExt_Tm_Tm _ _ Eq_Tm)
           s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall (ext_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (up_Ty_Ty tau_Ty)
           (up_Ty_Tm tau_Tm) (upExt_Ty_Ty _ _ Eq_Ty) (upExt_Ty_Tm _ _ Eq_Tm)
           s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs (ext_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (up_Ty_Ty tau_Ty)
           (up_Ty_Tm tau_Tm) (upExt_Ty_Ty _ _ Eq_Ty) (upExt_Ty_Tm _ _ Eq_Tm)
           s1)
  | TyTApp s0 s1 =>
      congr_TyTApp (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_ext (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm) s0)
  | TyListApp s0 s1 =>
      congr_TyListApp (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
  | TySum s0 =>
      congr_TySum (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with ext_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm)
(Eq_Ty : forall x, sigma_Ty x = tau_Ty x)
(Eq_Tm : forall x, sigma_Tm x = tau_Tm x) (s : Tm) {struct s} :
subst_Tm sigma_Ty sigma_Tm s = subst_Tm tau_Ty tau_Tm s :=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (up_Tm_Ty tau_Ty)
           (up_Tm_Tm tau_Tm) (upExt_Tm_Ty _ _ Eq_Ty) (upExt_Tm_Tm _ _ Eq_Tm)
           s1)
  | TmApp s0 s1 =>
      congr_TmApp (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs (ext_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (up_Ty_Ty tau_Ty)
           (up_Ty_Tm tau_Tm) (upExt_Ty_Ty _ _ Eq_Ty) (upExt_Ty_Tm _ _ Eq_Tm)
           s1)
  | TmTApp s0 s1 =>
      congr_TmTApp (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (ext_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_ext (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm) s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm s0)
        (list_ext (ext_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm Eq_Ty Eq_Tm) s1)
  | TmUnit => congr_TmUnit
  end.

Lemma up_ren_ren_Ty_Ty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_Ty_Ty zeta) (upRen_Ty_Ty xi) x = upRen_Ty_Ty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_Ty_Tm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_Ty_Tm zeta) (upRen_Ty_Tm xi) x = upRen_Ty_Tm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_Tm_Ty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_Tm_Ty zeta) (upRen_Tm_Ty xi) x = upRen_Tm_Ty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_Tm_Tm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_Tm_Tm zeta) (upRen_Tm_Tm xi) x = upRen_Tm_Tm rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (rho_Ty : nat -> nat)
(rho_Tm : nat -> nat) (Eq_Ty : forall x, funcomp zeta_Ty xi_Ty x = rho_Ty x)
(Eq_Tm : forall x, funcomp zeta_Tm xi_Tm x = rho_Tm x) (s : Ki) {struct s} :
ren_Ki zeta_Ty zeta_Tm (ren_Ki xi_Ty xi_Tm s) = ren_Ki rho_Ty rho_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (upRen_Tm_Ty rho_Ty)
           (upRen_Tm_Tm rho_Tm) Eq_Ty (up_ren_ren _ _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi
        (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (upRen_Ty_Ty rho_Ty)
           (upRen_Ty_Tm rho_Tm) (up_ren_ren _ _ _ Eq_Ty) Eq_Tm s1)
  | KiList s0 =>
      congr_KiList
        (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
  end
with compRenRen_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (rho_Ty : nat -> nat)
(rho_Tm : nat -> nat) (Eq_Ty : forall x, funcomp zeta_Ty xi_Ty x = rho_Ty x)
(Eq_Tm : forall x, funcomp zeta_Tm xi_Tm x = rho_Tm x) (s : Ty) {struct s} :
ren_Ty zeta_Ty zeta_Tm (ren_Ty xi_Ty xi_Tm s) = ren_Ty rho_Ty rho_Tm s :=
  match s with
  | TyVar s0 => ap (TyVar) (Eq_Ty s0)
  | TyPi s0 s1 =>
      congr_TyPi
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (upRen_Tm_Ty rho_Ty)
           (upRen_Tm_Tm rho_Tm) Eq_Ty (up_ren_ren _ _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (upRen_Tm_Ty rho_Ty)
           (upRen_Tm_Tm rho_Tm) Eq_Ty (up_ren_ren _ _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TyForall s0 s1 =>
      congr_TyForall
        (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (upRen_Ty_Ty rho_Ty)
           (upRen_Ty_Tm rho_Tm) (up_ren_ren _ _ _ Eq_Ty) Eq_Tm s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs
        (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (upRen_Ty_Ty rho_Ty)
           (upRen_Ty_Tm rho_Tm) (up_ren_ren _ _ _ Eq_Ty) Eq_Tm s1)
  | TyTApp s0 s1 =>
      congr_TyTApp
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TyList s0 =>
      congr_TyList
        (list_comp
           (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty
              Eq_Tm)
           s0)
  | TyListApp s0 s1 =>
      congr_TyListApp
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TyProd s0 =>
      congr_TyProd
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
  | TySum s0 =>
      congr_TySum
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
  | TyUnit => congr_TyUnit
  end
with compRenRen_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (rho_Ty : nat -> nat)
(rho_Tm : nat -> nat) (Eq_Ty : forall x, funcomp zeta_Ty xi_Ty x = rho_Ty x)
(Eq_Tm : forall x, funcomp zeta_Tm xi_Tm x = rho_Tm x) (s : Tm) {struct s} :
ren_Tm zeta_Ty zeta_Tm (ren_Tm xi_Ty xi_Tm s) = ren_Tm rho_Ty rho_Tm s :=
  match s with
  | TmVar s0 => ap (TmVar) (Eq_Tm s0)
  | TmAbs s0 s1 =>
      congr_TmAbs
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (upRen_Tm_Ty rho_Ty)
           (upRen_Tm_Tm rho_Tm) Eq_Ty (up_ren_ren _ _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs
        (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (upRen_Ty_Ty rho_Ty)
           (upRen_Ty_Tm rho_Tm) (up_ren_ren _ _ _ Eq_Ty) Eq_Tm s1)
  | TmTApp s0 s1 =>
      congr_TmTApp
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_comp
           (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty
              Eq_Tm)
           s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s1)
  | TmCase s0 s1 =>
      congr_TmCase
        (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty Eq_Tm
           s0)
        (list_comp
           (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm rho_Ty rho_Tm Eq_Ty
              Eq_Tm)
           s1)
  | TmUnit => congr_TmUnit
  end.

Lemma up_ren_subst_Ty_Ty (xi : nat -> nat) (tau : nat -> Ty)
  (theta : nat -> Ty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_Ty_Ty tau) (upRen_Ty_Ty xi) x = up_Ty_Ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Ty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma up_ren_subst_Ty_Tm (xi : nat -> nat) (tau : nat -> Tm)
  (theta : nat -> Tm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_Ty_Tm tau) (upRen_Ty_Tm xi) x = up_Ty_Tm theta x.
Proof.
exact (fun n => ap (ren_Tm shift id) (Eq n)).
Qed.

Lemma up_ren_subst_Tm_Ty (xi : nat -> nat) (tau : nat -> Ty)
  (theta : nat -> Ty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_Tm_Ty tau) (upRen_Tm_Ty xi) x = up_Tm_Ty theta x.
Proof.
exact (fun n => ap (ren_Ty id shift) (Eq n)).
Qed.

Lemma up_ren_subst_Tm_Tm (xi : nat -> nat) (tau : nat -> Tm)
  (theta : nat -> Tm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_Tm_Tm tau) (upRen_Tm_Tm xi) x = up_Tm_Tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp tau_Ty xi_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp tau_Tm xi_Tm x = theta_Tm x) (s : Ki) {struct s} :
subst_Ki tau_Ty tau_Tm (ren_Ki xi_Ty xi_Tm s) = subst_Ki theta_Ty theta_Tm s
:=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_ren_subst_Tm_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Tm_Tm _ _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi
        (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_ren_subst_Ty_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Ty_Tm _ _ _ Eq_Tm) s1)
  | KiList s0 =>
      congr_KiList
        (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
  end
with compRenSubst_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp tau_Ty xi_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp tau_Tm xi_Tm x = theta_Tm x) (s : Ty) {struct s} :
subst_Ty tau_Ty tau_Tm (ren_Ty xi_Ty xi_Tm s) = subst_Ty theta_Ty theta_Tm s
:=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_ren_subst_Tm_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Tm_Tm _ _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_ren_subst_Tm_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Tm_Tm _ _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall
        (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_ren_subst_Ty_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Ty_Tm _ _ _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs
        (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_ren_subst_Ty_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Ty_Tm _ _ _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_comp
           (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
              Eq_Tm)
           s0)
  | TyListApp s0 s1 =>
      congr_TyListApp
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
  | TySum s0 =>
      congr_TySum
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with compRenSubst_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp tau_Ty xi_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp tau_Tm xi_Tm x = theta_Tm x) (s : Tm) {struct s} :
subst_Tm tau_Ty tau_Tm (ren_Tm xi_Ty xi_Tm s) = subst_Tm theta_Ty theta_Tm s
:=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_ren_subst_Tm_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Tm_Tm _ _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs
        (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_ren_subst_Ty_Ty _ _ _ Eq_Ty)
           (up_ren_subst_Ty_Tm _ _ _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_comp
           (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
              Eq_Tm)
           s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase
        (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
           Eq_Tm s0)
        (list_comp
           (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm theta_Ty theta_Tm Eq_Ty
              Eq_Tm)
           s1)
  | TmUnit => congr_TmUnit
  end.

Lemma up_subst_ren_Ty_Ty (sigma : nat -> Ty) (zeta_Ty : nat -> nat)
  (zeta_Tm : nat -> nat) (theta : nat -> Ty)
  (Eq : forall x, funcomp (ren_Ty zeta_Ty zeta_Tm) sigma x = theta x) :
  forall x,
  funcomp (ren_Ty (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm))
    (up_Ty_Ty sigma) x =
  up_Ty_Ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_Ty shift id (upRen_Ty_Ty zeta_Ty)
                (upRen_Ty_Tm zeta_Tm) (funcomp shift zeta_Ty)
                (funcomp id zeta_Tm) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_Ty zeta_Ty zeta_Tm shift id
                      (funcomp shift zeta_Ty) (funcomp id zeta_Tm)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_Ty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_ren_Ty_Tm (sigma : nat -> Tm) (zeta_Ty : nat -> nat)
  (zeta_Tm : nat -> nat) (theta : nat -> Tm)
  (Eq : forall x, funcomp (ren_Tm zeta_Ty zeta_Tm) sigma x = theta x) :
  forall x,
  funcomp (ren_Tm (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm))
    (up_Ty_Tm sigma) x =
  up_Ty_Tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_Tm shift id (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm)
            (funcomp shift zeta_Ty) (funcomp id zeta_Tm) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_Tm zeta_Ty zeta_Tm shift id
                  (funcomp shift zeta_Ty) (funcomp id zeta_Tm)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_Tm shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_Tm_Ty (sigma : nat -> Ty) (zeta_Ty : nat -> nat)
  (zeta_Tm : nat -> nat) (theta : nat -> Ty)
  (Eq : forall x, funcomp (ren_Ty zeta_Ty zeta_Tm) sigma x = theta x) :
  forall x,
  funcomp (ren_Ty (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm))
    (up_Tm_Ty sigma) x =
  up_Tm_Ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_Ty id shift (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm)
            (funcomp id zeta_Ty) (funcomp shift zeta_Tm) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_Ty zeta_Ty zeta_Tm id shift (funcomp id zeta_Ty)
                  (funcomp shift zeta_Tm) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_Ty id shift) (Eq n)))).
Qed.

Lemma up_subst_ren_Tm_Tm (sigma : nat -> Tm) (zeta_Ty : nat -> nat)
  (zeta_Tm : nat -> nat) (theta : nat -> Tm)
  (Eq : forall x, funcomp (ren_Tm zeta_Ty zeta_Tm) sigma x = theta x) :
  forall x,
  funcomp (ren_Tm (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm))
    (up_Tm_Tm sigma) x =
  up_Tm_Tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_Tm id shift (upRen_Tm_Ty zeta_Ty)
                (upRen_Tm_Tm zeta_Tm) (funcomp id zeta_Ty)
                (funcomp shift zeta_Tm) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_Tm zeta_Ty zeta_Tm id shift
                      (funcomp id zeta_Ty) (funcomp shift zeta_Tm)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_Tm id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm x = theta_Tm x)
(s : Ki) {struct s} :
ren_Ki zeta_Ty zeta_Tm (subst_Ki sigma_Ty sigma_Tm s) =
subst_Ki theta_Ty theta_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_ren_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi
        (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_ren_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | KiList s0 =>
      congr_KiList
        (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  end
with compSubstRen_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm x = theta_Tm x)
(s : Ty) {struct s} :
ren_Ty zeta_Ty zeta_Tm (subst_Ty sigma_Ty sigma_Tm s) =
subst_Ty theta_Ty theta_Tm s :=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_ren_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_ren_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall
        (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_ren_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs
        (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_ren_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_comp
           (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s0)
  | TyListApp s0 s1 =>
      congr_TyListApp
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  | TySum s0 =>
      congr_TySum
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with compSubstRen_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm x = theta_Tm x)
(s : Tm) {struct s} :
ren_Tm zeta_Ty zeta_Tm (subst_Tm sigma_Ty sigma_Tm s) =
subst_Tm theta_Ty theta_Tm s :=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (upRen_Tm_Ty zeta_Ty) (upRen_Tm_Tm zeta_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_ren_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs
        (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (upRen_Ty_Ty zeta_Ty) (upRen_Ty_Tm zeta_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_ren_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_ren_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_comp
           (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase
        (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (list_comp
           (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s1)
  | TmUnit => congr_TmUnit
  end.

Lemma up_subst_subst_Ty_Ty (sigma : nat -> Ty) (tau_Ty : nat -> Ty)
  (tau_Tm : nat -> Tm) (theta : nat -> Ty)
  (Eq : forall x, funcomp (subst_Ty tau_Ty tau_Tm) sigma x = theta x) :
  forall x,
  funcomp (subst_Ty (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm)) (up_Ty_Ty sigma) x =
  up_Ty_Ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_Ty shift id (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm)
                (funcomp (up_Ty_Ty tau_Ty) shift)
                (funcomp (up_Ty_Tm tau_Tm) id) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_Ty tau_Ty tau_Tm shift id
                      (funcomp (ren_Ty shift id) tau_Ty)
                      (funcomp (ren_Tm shift id) tau_Tm) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_Ty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_subst_Ty_Tm (sigma : nat -> Tm) (tau_Ty : nat -> Ty)
  (tau_Tm : nat -> Tm) (theta : nat -> Tm)
  (Eq : forall x, funcomp (subst_Tm tau_Ty tau_Tm) sigma x = theta x) :
  forall x,
  funcomp (subst_Tm (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm)) (up_Ty_Tm sigma) x =
  up_Ty_Tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_Tm shift id (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm)
            (funcomp (up_Ty_Ty tau_Ty) shift) (funcomp (up_Ty_Tm tau_Tm) id)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_Tm tau_Ty tau_Tm shift id
                  (funcomp (ren_Ty shift id) tau_Ty)
                  (funcomp (ren_Tm shift id) tau_Tm) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_Tm shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_Tm_Ty (sigma : nat -> Ty) (tau_Ty : nat -> Ty)
  (tau_Tm : nat -> Tm) (theta : nat -> Ty)
  (Eq : forall x, funcomp (subst_Ty tau_Ty tau_Tm) sigma x = theta x) :
  forall x,
  funcomp (subst_Ty (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm)) (up_Tm_Ty sigma) x =
  up_Tm_Ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_Ty id shift (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm)
            (funcomp (up_Tm_Ty tau_Ty) id) (funcomp (up_Tm_Tm tau_Tm) shift)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_Ty tau_Ty tau_Tm id shift
                  (funcomp (ren_Ty id shift) tau_Ty)
                  (funcomp (ren_Tm id shift) tau_Tm) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_Ty id shift) (Eq n)))).
Qed.

Lemma up_subst_subst_Tm_Tm (sigma : nat -> Tm) (tau_Ty : nat -> Ty)
  (tau_Tm : nat -> Tm) (theta : nat -> Tm)
  (Eq : forall x, funcomp (subst_Tm tau_Ty tau_Tm) sigma x = theta x) :
  forall x,
  funcomp (subst_Tm (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm)) (up_Tm_Tm sigma) x =
  up_Tm_Tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_Tm id shift (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm)
                (funcomp (up_Tm_Ty tau_Ty) id)
                (funcomp (up_Tm_Tm tau_Tm) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_Tm tau_Ty tau_Tm id shift
                      (funcomp (ren_Ty id shift) tau_Ty)
                      (funcomp (ren_Tm id shift) tau_Tm) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_Tm id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm x = theta_Tm x)
(s : Ki) {struct s} :
subst_Ki tau_Ty tau_Tm (subst_Ki sigma_Ty sigma_Tm s) =
subst_Ki theta_Ty theta_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_subst_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi
        (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_subst_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | KiList s0 =>
      congr_KiList
        (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  end
with compSubstSubst_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm x = theta_Tm x)
(s : Ty) {struct s} :
subst_Ty tau_Ty tau_Tm (subst_Ty sigma_Ty sigma_Tm s) =
subst_Ty theta_Ty theta_Tm s :=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_subst_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_subst_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall
        (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_subst_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs
        (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_subst_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_comp
           (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s0)
  | TyListApp s0 s1 =>
      congr_TyListApp
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  | TySum s0 =>
      congr_TySum
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with compSubstSubst_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (theta_Ty : nat -> Ty)
(theta_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty x = theta_Ty x)
(Eq_Tm : forall x, funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm x = theta_Tm x)
(s : Tm) {struct s} :
subst_Tm tau_Ty tau_Tm (subst_Tm sigma_Ty sigma_Tm s) =
subst_Tm theta_Ty theta_Tm s :=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (up_Tm_Ty tau_Ty) (up_Tm_Tm tau_Tm) (up_Tm_Ty theta_Ty)
           (up_Tm_Tm theta_Tm) (up_subst_subst_Tm_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Tm_Tm _ _ _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs
        (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (up_Ty_Ty tau_Ty) (up_Ty_Tm tau_Tm) (up_Ty_Ty theta_Ty)
           (up_Ty_Tm theta_Tm) (up_subst_subst_Ty_Ty _ _ _ _ Eq_Ty)
           (up_subst_subst_Ty_Tm _ _ _ _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_comp
           (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase
        (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty theta_Tm
           Eq_Ty Eq_Tm s0)
        (list_comp
           (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm theta_Ty
              theta_Tm Eq_Ty Eq_Tm)
           s1)
  | TmUnit => congr_TmUnit
  end.

Lemma renRen_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Ki) :
  ren_Ki zeta_Ty zeta_Tm (ren_Ki xi_Ty xi_Tm s) =
  ren_Ki (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm) s.
Proof.
exact (compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_Ki_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Ki zeta_Ty zeta_Tm) (ren_Ki xi_Ty xi_Tm))
    (ren_Ki (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenRen_Ki xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Ty) :
  ren_Ty zeta_Ty zeta_Tm (ren_Ty xi_Ty xi_Tm s) =
  ren_Ty (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm) s.
Proof.
exact (compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_Ty_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Ty zeta_Ty zeta_Tm) (ren_Ty xi_Ty xi_Tm))
    (ren_Ty (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenRen_Ty xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Tm) :
  ren_Tm zeta_Ty zeta_Tm (ren_Tm xi_Ty xi_Tm s) =
  ren_Tm (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm) s.
Proof.
exact (compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_Tm_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Tm zeta_Ty zeta_Tm) (ren_Tm xi_Ty xi_Tm))
    (ren_Tm (funcomp zeta_Ty xi_Ty) (funcomp zeta_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenRen_Tm xi_Ty xi_Tm zeta_Ty zeta_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Ki) :
  subst_Ki tau_Ty tau_Tm (ren_Ki xi_Ty xi_Tm s) =
  subst_Ki (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm) s.
Proof.
exact (compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Ki_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Ki tau_Ty tau_Tm) (ren_Ki xi_Ty xi_Tm))
    (subst_Ki (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenSubst_Ki xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Ty) :
  subst_Ty tau_Ty tau_Tm (ren_Ty xi_Ty xi_Tm s) =
  subst_Ty (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm) s.
Proof.
exact (compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Ty_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Ty tau_Ty tau_Tm) (ren_Ty xi_Ty xi_Tm))
    (subst_Ty (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenSubst_Ty xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Tm) :
  subst_Tm tau_Ty tau_Tm (ren_Tm xi_Ty xi_Tm s) =
  subst_Tm (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm) s.
Proof.
exact (compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_Tm_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Tm tau_Ty tau_Tm) (ren_Tm xi_Ty xi_Tm))
    (subst_Tm (funcomp tau_Ty xi_Ty) (funcomp tau_Tm xi_Tm)).
Proof.
exact (fun s =>
       compRenSubst_Tm xi_Ty xi_Tm tau_Ty tau_Tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Ki) :
  ren_Ki zeta_Ty zeta_Tm (subst_Ki sigma_Ty sigma_Tm s) =
  subst_Ki (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
    (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm) s.
Proof.
exact (compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_Ki_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Ki zeta_Ty zeta_Tm) (subst_Ki sigma_Ty sigma_Tm))
    (subst_Ki (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
       (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstRen_Ki sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Ty) :
  ren_Ty zeta_Ty zeta_Tm (subst_Ty sigma_Ty sigma_Tm s) =
  subst_Ty (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
    (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm) s.
Proof.
exact (compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_Ty_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Ty zeta_Ty zeta_Tm) (subst_Ty sigma_Ty sigma_Tm))
    (subst_Ty (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
       (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstRen_Ty sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) (s : Tm) :
  ren_Tm zeta_Ty zeta_Tm (subst_Tm sigma_Ty sigma_Tm s) =
  subst_Tm (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
    (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm) s.
Proof.
exact (compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_Tm_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (zeta_Ty : nat -> nat) (zeta_Tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_Tm zeta_Ty zeta_Tm) (subst_Tm sigma_Ty sigma_Tm))
    (subst_Tm (funcomp (ren_Ty zeta_Ty zeta_Tm) sigma_Ty)
       (funcomp (ren_Tm zeta_Ty zeta_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstRen_Tm sigma_Ty sigma_Tm zeta_Ty zeta_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Ki (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Ki) :
  subst_Ki tau_Ty tau_Tm (subst_Ki sigma_Ty sigma_Tm s) =
  subst_Ki (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
    (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm) s.
Proof.
exact (compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Ki_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Ki tau_Ty tau_Tm) (subst_Ki sigma_Ty sigma_Tm))
    (subst_Ki (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
       (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstSubst_Ki sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Ty) :
  subst_Ty tau_Ty tau_Tm (subst_Ty sigma_Ty sigma_Tm s) =
  subst_Ty (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
    (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm) s.
Proof.
exact (compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Ty_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Ty tau_Ty tau_Tm) (subst_Ty sigma_Ty sigma_Tm))
    (subst_Ty (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
       (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstSubst_Ty sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) (s : Tm) :
  subst_Tm tau_Ty tau_Tm (subst_Tm sigma_Ty sigma_Tm s) =
  subst_Tm (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
    (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm) s.
Proof.
exact (compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_Tm_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
  (tau_Ty : nat -> Ty) (tau_Tm : nat -> Tm) :
  pointwise_relation _ eq
    (funcomp (subst_Tm tau_Ty tau_Tm) (subst_Tm sigma_Ty sigma_Tm))
    (subst_Tm (funcomp (subst_Ty tau_Ty tau_Tm) sigma_Ty)
       (funcomp (subst_Tm tau_Ty tau_Tm) sigma_Tm)).
Proof.
exact (fun s =>
       compSubstSubst_Tm sigma_Ty sigma_Tm tau_Ty tau_Tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_Ty_Ty (xi : nat -> nat) (sigma : nat -> Ty)
  (Eq : forall x, funcomp (TyVar) xi x = sigma x) :
  forall x, funcomp (TyVar) (upRen_Ty_Ty xi) x = up_Ty_Ty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Ty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma rinstInst_up_Ty_Tm (xi : nat -> nat) (sigma : nat -> Tm)
  (Eq : forall x, funcomp (TmVar) xi x = sigma x) :
  forall x, funcomp (TmVar) (upRen_Ty_Tm xi) x = up_Ty_Tm sigma x.
Proof.
exact (fun n => ap (ren_Tm shift id) (Eq n)).
Qed.

Lemma rinstInst_up_Tm_Ty (xi : nat -> nat) (sigma : nat -> Ty)
  (Eq : forall x, funcomp (TyVar) xi x = sigma x) :
  forall x, funcomp (TyVar) (upRen_Tm_Ty xi) x = up_Tm_Ty sigma x.
Proof.
exact (fun n => ap (ren_Ty id shift) (Eq n)).
Qed.

Lemma rinstInst_up_Tm_Tm (xi : nat -> nat) (sigma : nat -> Tm)
  (Eq : forall x, funcomp (TmVar) xi x = sigma x) :
  forall x, funcomp (TmVar) (upRen_Tm_Tm xi) x = up_Tm_Tm sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_Tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (TyVar) xi_Ty x = sigma_Ty x)
(Eq_Tm : forall x, funcomp (TmVar) xi_Tm x = sigma_Tm x) (s : Ki) {struct s}
   :
ren_Ki xi_Ty xi_Tm s = subst_Ki sigma_Ty sigma_Tm s :=
  match s with
  | KiStar => congr_KiStar
  | KiPi s0 s1 =>
      congr_KiPi (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (rinstInst_up_Tm_Ty _ _ Eq_Ty) (rinstInst_up_Tm_Tm _ _ Eq_Tm) s1)
  | KiTPi s0 s1 =>
      congr_KiTPi
        (rinst_inst_Ki xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (rinstInst_up_Ty_Ty _ _ Eq_Ty) (rinstInst_up_Ty_Tm _ _ Eq_Tm) s1)
  | KiList s0 =>
      congr_KiList
        (rinst_inst_Ki xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  end
with rinst_inst_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (TyVar) xi_Ty x = sigma_Ty x)
(Eq_Tm : forall x, funcomp (TmVar) xi_Tm x = sigma_Tm x) (s : Ty) {struct s}
   :
ren_Ty xi_Ty xi_Tm s = subst_Ty sigma_Ty sigma_Tm s :=
  match s with
  | TyVar s0 => Eq_Ty s0
  | TyPi s0 s1 =>
      congr_TyPi (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (rinstInst_up_Tm_Ty _ _ Eq_Ty) (rinstInst_up_Tm_Tm _ _ Eq_Tm) s1)
  | TyAbs s0 s1 =>
      congr_TyAbs
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (rinstInst_up_Tm_Ty _ _ Eq_Ty) (rinstInst_up_Tm_Tm _ _ Eq_Tm) s1)
  | TyTmApp s0 s1 =>
      congr_TyTmApp
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyForall s0 s1 =>
      congr_TyForall
        (rinst_inst_Ki xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (rinstInst_up_Ty_Ty _ _ Eq_Ty) (rinstInst_up_Ty_Tm _ _ Eq_Tm) s1)
  | TyTAbs s0 s1 =>
      congr_TyTAbs
        (rinst_inst_Ki xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (rinstInst_up_Ty_Ty _ _ Eq_Ty) (rinstInst_up_Ty_Tm _ _ Eq_Tm) s1)
  | TyTApp s0 s1 =>
      congr_TyTApp
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyList s0 =>
      congr_TyList
        (list_ext (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm)
           s0)
  | TyListApp s0 s1 =>
      congr_TyListApp
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TyProd s0 =>
      congr_TyProd
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  | TySum s0 =>
      congr_TySum
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
  | TyUnit => congr_TyUnit
  end
with rinst_inst_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat)
(sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm)
(Eq_Ty : forall x, funcomp (TyVar) xi_Ty x = sigma_Ty x)
(Eq_Tm : forall x, funcomp (TmVar) xi_Tm x = sigma_Tm x) (s : Tm) {struct s}
   :
ren_Tm xi_Ty xi_Tm s = subst_Tm sigma_Ty sigma_Tm s :=
  match s with
  | TmVar s0 => Eq_Tm s0
  | TmAbs s0 s1 =>
      congr_TmAbs
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm)
           (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm)
           (rinstInst_up_Tm_Ty _ _ Eq_Ty) (rinstInst_up_Tm_Tm _ _ Eq_Tm) s1)
  | TmApp s0 s1 =>
      congr_TmApp
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmTAbs s0 s1 =>
      congr_TmTAbs
        (rinst_inst_Ki xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm)
           (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm)
           (rinstInst_up_Ty_Ty _ _ Eq_Ty) (rinstInst_up_Ty_Tm _ _ Eq_Tm) s1)
  | TmTApp s0 s1 =>
      congr_TmTApp
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (rinst_inst_Ty xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmTuple s0 =>
      congr_TmTuple
        (list_ext (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm)
           s0)
  | TmProj s0 s1 =>
      congr_TmProj (eq_refl s0)
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmInj s0 s1 =>
      congr_TmInj (eq_refl s0)
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s1)
  | TmCase s0 s1 =>
      congr_TmCase
        (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm s0)
        (list_ext (rinst_inst_Tm xi_Ty xi_Tm sigma_Ty sigma_Tm Eq_Ty Eq_Tm)
           s1)
  | TmUnit => congr_TmUnit
  end.

Lemma rinstInst'_Ki (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Ki) :
  ren_Ki xi_Ty xi_Tm s =
  subst_Ki (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm) s.
Proof.
exact (rinst_inst_Ki xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_Ki_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) :
  pointwise_relation _ eq (ren_Ki xi_Ty xi_Tm)
    (subst_Ki (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm)).
Proof.
exact (fun s =>
       rinst_inst_Ki xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Ty) :
  ren_Ty xi_Ty xi_Tm s =
  subst_Ty (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm) s.
Proof.
exact (rinst_inst_Ty xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_Ty_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) :
  pointwise_relation _ eq (ren_Ty xi_Ty xi_Tm)
    (subst_Ty (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm)).
Proof.
exact (fun s =>
       rinst_inst_Ty xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (s : Tm) :
  ren_Tm xi_Ty xi_Tm s =
  subst_Tm (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm) s.
Proof.
exact (rinst_inst_Tm xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_Tm_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) :
  pointwise_relation _ eq (ren_Tm xi_Ty xi_Tm)
    (subst_Tm (funcomp (TyVar) xi_Ty) (funcomp (TmVar) xi_Tm)).
Proof.
exact (fun s =>
       rinst_inst_Tm xi_Ty xi_Tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Ki (s : Ki) : subst_Ki (TyVar) (TmVar) s = s.
Proof.
exact (idSubst_Ki (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Ki_pointwise :
  pointwise_relation _ eq (subst_Ki (TyVar) (TmVar)) id.
Proof.
exact (fun s =>
       idSubst_Ki (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Ty (s : Ty) : subst_Ty (TyVar) (TmVar) s = s.
Proof.
exact (idSubst_Ty (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Ty_pointwise :
  pointwise_relation _ eq (subst_Ty (TyVar) (TmVar)) id.
Proof.
exact (fun s =>
       idSubst_Ty (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Tm (s : Tm) : subst_Tm (TyVar) (TmVar) s = s.
Proof.
exact (idSubst_Tm (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_Tm_pointwise :
  pointwise_relation _ eq (subst_Tm (TyVar) (TmVar)) id.
Proof.
exact (fun s =>
       idSubst_Tm (TyVar) (TmVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_Ki (s : Ki) : ren_Ki id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_Ki s) (rinstInst'_Ki id id s)).
Qed.

Lemma rinstId'_Ki_pointwise : pointwise_relation _ eq (@ren_Ki id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_Ki s) (rinstInst'_Ki id id s)).
Qed.

Lemma rinstId'_Ty (s : Ty) : ren_Ty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_Ty s) (rinstInst'_Ty id id s)).
Qed.

Lemma rinstId'_Ty_pointwise : pointwise_relation _ eq (@ren_Ty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_Ty s) (rinstInst'_Ty id id s)).
Qed.

Lemma rinstId'_Tm (s : Tm) : ren_Tm id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_Tm s) (rinstInst'_Tm id id s)).
Qed.

Lemma rinstId'_Tm_pointwise : pointwise_relation _ eq (@ren_Tm id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_Tm s) (rinstInst'_Tm id id s)).
Qed.

Lemma varL'_Ty (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) (x : nat) :
  subst_Ty sigma_Ty sigma_Tm (TyVar x) = sigma_Ty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_Ty_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) :
  pointwise_relation _ eq (funcomp (subst_Ty sigma_Ty sigma_Tm) (TyVar))
    sigma_Ty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varL'_Tm (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) (x : nat) :
  subst_Tm sigma_Ty sigma_Tm (TmVar x) = sigma_Tm x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_Tm_pointwise (sigma_Ty : nat -> Ty) (sigma_Tm : nat -> Tm) :
  pointwise_relation _ eq (funcomp (subst_Tm sigma_Ty sigma_Tm) (TmVar))
    sigma_Tm.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_Ty (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (x : nat) :
  ren_Ty xi_Ty xi_Tm (TyVar x) = TyVar (xi_Ty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_Ty_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_Ty xi_Ty xi_Tm) (TyVar))
    (funcomp (TyVar) xi_Ty).
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_Tm (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) (x : nat) :
  ren_Tm xi_Ty xi_Tm (TmVar x) = TmVar (xi_Tm x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_Tm_pointwise (xi_Ty : nat -> nat) (xi_Tm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_Tm xi_Ty xi_Tm) (TmVar))
    (funcomp (TmVar) xi_Tm).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_Tm X Y :=
    up_Tm : X -> Y.

Class Up_Ty X Y :=
    up_Ty : X -> Y.

Class Up_Ki X Y :=
    up_Ki : X -> Y.

#[global] Instance Subst_Tm : (Subst2 _ _ _ _) := @subst_Tm.

#[global] Instance Subst_Ty : (Subst2 _ _ _ _) := @subst_Ty.

#[global] Instance Subst_Ki : (Subst2 _ _ _ _) := @subst_Ki.

#[global] Instance Up_Tm_Tm : (Up_Tm _ _) := @up_Tm_Tm.

#[global] Instance Up_Tm_Ty : (Up_Ty _ _) := @up_Tm_Ty.

#[global] Instance Up_Ty_Tm : (Up_Tm _ _) := @up_Ty_Tm.

#[global] Instance Up_Ty_Ty : (Up_Ty _ _) := @up_Ty_Ty.

#[global] Instance Ren_Tm : (Ren2 _ _ _ _) := @ren_Tm.

#[global] Instance Ren_Ty : (Ren2 _ _ _ _) := @ren_Ty.

#[global] Instance Ren_Ki : (Ren2 _ _ _ _) := @ren_Ki.

#[global] Instance VarInstance_Tm : (Var _ _) := @TmVar.

#[global]
Instance VarInstance_Ty : (Var _ _) := @TyVar.

Notation "s [ sigma_Ty ; sigma_Tm ]" := (subst_Tm sigma_Ty sigma_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__Tm" := up_Tm (only printing)  : subst_scope.

Notation "s [ sigma_Ty ; sigma_Tm ]" := (subst_Ty sigma_Ty sigma_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__Ty" := up_Ty (only printing)  : subst_scope.

Notation "s [ sigma_Ty ; sigma_Tm ]" := (subst_Ki sigma_Ty sigma_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__Ki" := up_Ki (only printing)  : subst_scope.

Notation "↑__Tm" := up_Tm_Tm (only printing)  : subst_scope.

Notation "↑__Ty" := up_Tm_Ty (only printing)  : subst_scope.

Notation "↑__Tm" := up_Ty_Tm (only printing)  : subst_scope.

Notation "↑__Ty" := up_Ty_Ty (only printing)  : subst_scope.

Notation "s ⟨ xi_Ty ; xi_Tm ⟩" := (ren_Tm xi_Ty xi_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_Ty ; xi_Tm ⟩" := (ren_Ty xi_Ty xi_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_Ty ; xi_Tm ⟩" := (ren_Ki xi_Ty xi_Tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := TmVar ( at level 1, only printing)  : subst_scope.

Notation "x '__Tm'" := (@ids _ _ VarInstance_Tm x)
( at level 5, format "x __Tm", only printing)  : subst_scope.

Notation "x '__Tm'" := (TmVar x) ( at level 5, format "x __Tm")  :
subst_scope.

Notation "'var'" := TyVar ( at level 1, only printing)  : subst_scope.

Notation "x '__Ty'" := (@ids _ _ VarInstance_Ty x)
( at level 5, format "x __Ty", only printing)  : subst_scope.

Notation "x '__Ty'" := (TyVar x) ( at level 5, format "x __Ty")  :
subst_scope.

#[global]
Instance subst_Tm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_Tm)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => subst_Tm f_Ty f_Tm s = subst_Tm g_Ty g_Tm t')
         (ext_Tm f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance subst_Tm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_Tm)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       ext_Tm f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

#[global]
Instance subst_Ty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_Ty)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => subst_Ty f_Ty f_Tm s = subst_Ty g_Ty g_Tm t')
         (ext_Ty f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance subst_Ty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_Ty)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       ext_Ty f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

#[global]
Instance subst_Ki_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_Ki)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => subst_Ki f_Ty f_Tm s = subst_Ki g_Ty g_Tm t')
         (ext_Ki f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance subst_Ki_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_Ki)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       ext_Ki f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

#[global]
Instance ren_Tm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_Tm)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => ren_Tm f_Ty f_Tm s = ren_Tm g_Ty g_Tm t')
         (extRen_Tm f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance ren_Tm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_Tm)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       extRen_Tm f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

#[global]
Instance ren_Ty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_Ty)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => ren_Ty f_Ty f_Tm s = ren_Ty g_Ty g_Tm t')
         (extRen_Ty f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance ren_Ty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_Ty)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       extRen_Ty f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

#[global]
Instance ren_Ki_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_Ki)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s t Eq_st =>
       eq_ind s (fun t' => ren_Ki f_Ty f_Tm s = ren_Ki g_Ty g_Tm t')
         (extRen_Ki f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s) t Eq_st).
Qed.

#[global]
Instance ren_Ki_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_Ki)).
Proof.
exact (fun f_Ty g_Ty Eq_Ty f_Tm g_Tm Eq_Tm s =>
       extRen_Ki f_Ty f_Tm g_Ty g_Tm Eq_Ty Eq_Tm s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_Ty, Var, ids, VarInstance_Tm, Var,
                      ids, Ren_Ki, Ren2, ren2, Ren_Ty, Ren2, ren2, Ren_Tm,
                      Ren2, ren2, Up_Ty_Ty, Up_Ty, up_Ty, Up_Ty_Tm, Up_Tm,
                      up_Tm, Up_Tm_Ty, Up_Ty, up_Ty, Up_Tm_Tm, Up_Tm, up_Tm,
                      Subst_Ki, Subst2, subst2, Subst_Ty, Subst2, subst2,
                      Subst_Tm, Subst2, subst2.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_Ty, Var, ids,
                                            VarInstance_Tm, Var, ids, Ren_Ki,
                                            Ren2, ren2, Ren_Ty, Ren2, ren2,
                                            Ren_Tm, Ren2, ren2, Up_Ty_Ty,
                                            Up_Ty, up_Ty, Up_Ty_Tm, Up_Tm,
                                            up_Tm, Up_Tm_Ty, Up_Ty, up_Ty,
                                            Up_Tm_Tm, Up_Tm, up_Tm, Subst_Ki,
                                            Subst2, subst2, Subst_Ty, Subst2,
                                            subst2, Subst_Tm, Subst2, subst2
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_Tm_pointwise
                 | progress setoid_rewrite substSubst_Tm
                 | progress setoid_rewrite substSubst_Ty_pointwise
                 | progress setoid_rewrite substSubst_Ty
                 | progress setoid_rewrite substSubst_Ki_pointwise
                 | progress setoid_rewrite substSubst_Ki
                 | progress setoid_rewrite substRen_Tm_pointwise
                 | progress setoid_rewrite substRen_Tm
                 | progress setoid_rewrite substRen_Ty_pointwise
                 | progress setoid_rewrite substRen_Ty
                 | progress setoid_rewrite substRen_Ki_pointwise
                 | progress setoid_rewrite substRen_Ki
                 | progress setoid_rewrite renSubst_Tm_pointwise
                 | progress setoid_rewrite renSubst_Tm
                 | progress setoid_rewrite renSubst_Ty_pointwise
                 | progress setoid_rewrite renSubst_Ty
                 | progress setoid_rewrite renSubst_Ki_pointwise
                 | progress setoid_rewrite renSubst_Ki
                 | progress setoid_rewrite renRen'_Tm_pointwise
                 | progress setoid_rewrite renRen_Tm
                 | progress setoid_rewrite renRen'_Ty_pointwise
                 | progress setoid_rewrite renRen_Ty
                 | progress setoid_rewrite renRen'_Ki_pointwise
                 | progress setoid_rewrite renRen_Ki
                 | progress setoid_rewrite varLRen'_Tm_pointwise
                 | progress setoid_rewrite varLRen'_Tm
                 | progress setoid_rewrite varLRen'_Ty_pointwise
                 | progress setoid_rewrite varLRen'_Ty
                 | progress setoid_rewrite varL'_Tm_pointwise
                 | progress setoid_rewrite varL'_Tm
                 | progress setoid_rewrite varL'_Ty_pointwise
                 | progress setoid_rewrite varL'_Ty
                 | progress setoid_rewrite rinstId'_Tm_pointwise
                 | progress setoid_rewrite rinstId'_Tm
                 | progress setoid_rewrite rinstId'_Ty_pointwise
                 | progress setoid_rewrite rinstId'_Ty
                 | progress setoid_rewrite rinstId'_Ki_pointwise
                 | progress setoid_rewrite rinstId'_Ki
                 | progress setoid_rewrite instId'_Tm_pointwise
                 | progress setoid_rewrite instId'_Tm
                 | progress setoid_rewrite instId'_Ty_pointwise
                 | progress setoid_rewrite instId'_Ty
                 | progress setoid_rewrite instId'_Ki_pointwise
                 | progress setoid_rewrite instId'_Ki
                 | progress
                    unfold up_Tm_Tm, up_Tm_Ty, up_Ty_Tm, up_Ty_Ty,
                     upRen_Tm_Tm, upRen_Tm_Ty, upRen_Ty_Tm, upRen_Ty_Ty,
                     up_ren
                 | progress
                    cbn[subst_Tm subst_Ty subst_Ki ren_Tm ren_Ty ren_Ki]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_Ty, Var, ids, VarInstance_Tm, Var, ids,
                  Ren_Ki, Ren2, ren2, Ren_Ty, Ren2, ren2, Ren_Tm, Ren2, ren2,
                  Up_Ty_Ty, Up_Ty, up_Ty, Up_Ty_Tm, Up_Tm, up_Tm, Up_Tm_Ty,
                  Up_Ty, up_Ty, Up_Tm_Tm, Up_Tm, up_Tm, Subst_Ki, Subst2,
                  subst2, Subst_Ty, Subst2, subst2, Subst_Tm, Subst2, subst2
                  in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_Tm_pointwise;
                  try setoid_rewrite rinstInst'_Tm;
                  try setoid_rewrite rinstInst'_Ty_pointwise;
                  try setoid_rewrite rinstInst'_Ty;
                  try setoid_rewrite rinstInst'_Ki_pointwise;
                  try setoid_rewrite rinstInst'_Ki.

Ltac renamify := auto_unfold; try setoid_rewrite_left rinstInst'_Tm_pointwise;
                  try setoid_rewrite_left rinstInst'_Tm;
                  try setoid_rewrite_left rinstInst'_Ty_pointwise;
                  try setoid_rewrite_left rinstInst'_Ty;
                  try setoid_rewrite_left rinstInst'_Ki_pointwise;
                  try setoid_rewrite_left rinstInst'_Ki.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_Tm: rewrite.

#[global] Hint Opaque subst_Ty: rewrite.

#[global] Hint Opaque subst_Ki: rewrite.

#[global] Hint Opaque ren_Tm: rewrite.

#[global] Hint Opaque ren_Ty: rewrite.

#[global] Hint Opaque ren_Ki: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

