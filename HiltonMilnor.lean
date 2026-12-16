import HiltonMilnor.TopologicalLimit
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

namespace HiltonMilnor.Limit

/-- Connect the numerical C8 bound to the stable range of actual restrictions. -/
theorem growing_of_bounds {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Filtration X) (f : C(X, Y)) (c : ℕ → ℕ)
    (hc : ConnectivityTendsToInfinity c)
    (stages : ∀ n, 0 < c n → StableThrough (f.comp (inc (F.stage n))) (c n - 1)) :
    Growing F f := by
  intro d
  obtain ⟨N, hN⟩ := hc d
  refine ⟨N, ?_⟩
  intro n hn
  have hb := hN n hn
  have hs := stages n (by omega)
  exact ⟨hs.1, fun x k hk => hs.2 x k (by omega)⟩

end HiltonMilnor.Limit
