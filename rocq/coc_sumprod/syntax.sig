nat : Type
list : Functor

Ki : Type
Ty(TyVar) : Type
Tm(TmVar) : Type

KiStar : Ki
KiPi : Ty -> (bind Tm in Ki) -> Ki
KiTPi : Ki -> (bind Ty in Ki) -> Ki
KiList : Ki -> Ki

TyPi : Ty -> (bind Tm in Ty) -> Ty
TyAbs : Ty -> (bind Tm in Ty) -> Ty
TyTmApp : Ty -> Tm -> Ty
TyForall : Ki -> (bind Ty in Ty) -> Ty
TyTAbs : Ki -> (bind Ty in Ty) -> Ty
TyTApp : Ty -> Ty -> Ty
TyList : "list" (Ty) -> Ty
TyListApp : Ty -> Ty -> Ty
TyProd : Ty -> Ty
TySum : Ty -> Ty
TyUnit : Ty

TmAbs : Ty -> (bind Tm in Tm) -> Tm
TmApp : Tm -> Tm -> Tm
TmTAbs : Ki -> (bind Ty in Tm) -> Tm
TmTApp : Tm -> Ty -> Tm
TmTuple : "list" (Tm) -> Tm
TmProj : nat -> Tm -> Tm
TmInj : nat -> Tm -> Tm
TmCase : Tm -> "list" (Tm) -> Tm
TmUnit : Tm
