Ki : Type
Ty(TyVar) : Type
Tm(TmVar) : Type
list : Functor
nat : Type

KiStar : Ki
KiArr : Ki -> Ki -> Ki
KiList : Ki -> Ki

TyAbs : Ki -> (bind Ty in Ty) -> Ty
TyApp : Ty -> Ty -> Ty
TyFun : Ty -> Ty -> Ty
TyForall : Ki -> (bind Ty in Ty) -> Ty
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
