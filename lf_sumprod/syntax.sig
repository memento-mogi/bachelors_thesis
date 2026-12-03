nat : Type
list : Functor

Ki : Type
Ty(TyVar) : Type
Tm(TmVar) : Type

KiStar : Ki
KiPi : Ty -> (bind Tm in Ki) -> Ki

TyVar : nat -> Ty
TyPi : Ty -> (bind Tm in Ty) -> Ty
TyAbs : Ty -> (bind Tm in Ty) -> Ty
TyTmApp : Ty -> Tm -> Ty
TyProd : "list" (Ty) -> Ty
TySum : "list" (Ty) -> Ty
TyUnit : Ty

TmAbs : Ty -> (bind Tm in Tm) -> Tm
TmApp : Tm -> Tm -> Tm
TmTuple : "list" (Tm) -> Tm
TmProj : nat -> Tm -> Tm
TmInj : nat -> Tm -> Tm
TmCase : Tm -> "list" (Tm) -> Tm
TmUnit : Tm
