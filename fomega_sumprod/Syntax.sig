Ki : Type
Ty(TyVar) : Type
Tm(TmVar) : Type
list : Functor
nat : Type

KiStar : Ki
KiArr : Ki -> Ki -> Ki

TyAbs : Ki -> (bind Ty in Ty) -> Ty
TyApp : Ty -> Ty -> Ty
TyFun : Ty -> Ty -> Ty
TyForall : Ki -> (bind Ty in Ty) -> Ty
TyProd : "list" (Ty) -> Ty
TySum : "list" (Ty) -> Ty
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
