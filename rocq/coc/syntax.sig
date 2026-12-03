Ki : Type
Ty(TyVar) : Type
Tm(TmVar) : Type

KiStar : Ki
KiPi : Ty -> (bind Tm in Ki) -> Ki
KiTPi : Ki -> (bind Ty in Ki) -> Ki

TyPi : Ty -> (bind Tm in Ty) -> Ty
TyAbs : Ty -> (bind Tm in Ty) -> Ty
TyTmApp : Ty -> Tm -> Ty
TyForall : Ki -> (bind Ty in Ty) -> Ty
TyTAbs : Ki -> (bind Ty in Ty) -> Ty
TyTApp : Ty -> Ty -> Ty
TyUnit : Ty

TmAbs : Ty -> (bind Tm in Tm) -> Tm
TmApp : Tm -> Tm -> Tm
TmTAbs : Ki -> (bind Ty in Tm) -> Tm
TmTApp : Tm -> Ty -> Tm
TmUnit : Tm
