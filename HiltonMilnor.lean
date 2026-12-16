import HiltonMilnor.ConnectivityLimit
import HiltonMilnor.Whitehead
import HiltonMilnor.ModelCategoryWhitehead

namespace HiltonMilnor

/-- The C9 limit map gives an equivalence of profiles under the stability
assumption in S. No topological inverse is claimed. -/
theorem limit_profile_equivalence (S : HomotopyColimitSystem)
    (hconn : ConnectivityTendsToInfinity S.connectivity) :
    ∃ e : ProfileEquivalence ⟨S.SourceColimit⟩ ⟨S.TargetColimit⟩,
      e.toMap = ⟨S.colimitMap⟩ := by
  apply (profileEquiv_iff_weakHomotopyEquiv _).mpr
  exact colimit_map_bijective_of_connectivity_tends_to_infinity S hconn

end HiltonMilnor
