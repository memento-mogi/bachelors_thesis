Ty(TyVar) : Type
Tm(TmVar) : Type

TyArrow : Ty -> Ty -> Ty
TyForall : (bind Ty in Ty) -> Ty
TyUnit : Ty

TmAbs : Ty -> (bind Tm in Tm) -> Tm
TmApp : Tm -> Tm -> Tm
TmTAbs : (bind Ty in Tm) -> Tm
TmTApp : Tm -> Ty -> Tm
TmUnit : Tm