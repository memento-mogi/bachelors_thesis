Ty(TyVar) : Type
Tm(TmVar) : Type
list : Functor
nat : Type

TyArrow : Ty -> Ty -> Ty
TyForall : (bind Ty in Ty) -> Ty
TyProd : "list" (Ty) -> Ty
TySum : "list" (Ty) -> Ty
TyUnit : Ty

TmAbs : Ty -> (bind Tm in Tm) -> Tm
TmApp : Tm -> Tm -> Tm
TmTAbs : (bind Ty in Tm) -> Tm
TmTApp : Tm -> Ty -> Tm
TmTuple : "list" (Tm) -> Tm
TmProj : nat -> Tm -> Tm
TmInj: nat -> Tm -> Tm
TmCase : Tm -> "list" (Tm) -> Tm 
TmUnit : Tm