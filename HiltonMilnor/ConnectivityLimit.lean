import Mathlib.Logic.Equiv.Basic

/-!
# C9: passage from connectivity tending to infinity to the colimit

This file isolates the exact abstract input needed for the limiting step.
It does NOT identify this abstract colimit with a topological homotopy
colimit.  That identification/stability theorem is represented by the
field `colimit_bijective_of_eventual` and must be proved in a future
formalization of pointed homotopy theory.
-/

namespace HiltonMilnor

/-- A numerical connectivity bound tends to infinity. -/
def ConnectivityTendsToInfinity (c : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → k < c n

/-- Abstract homotopy-group data at each finite stage and at the colimit. -/
structure HomotopyColimitSystem where
  SourceStage : Nat → Nat → Type
  TargetStage : Nat → Nat → Type
  SourceColimit : Nat → Type
  TargetColimit : Nat → Type
  stageMap : ∀ n k, SourceStage n k → TargetStage n k
  colimitMap : ∀ k, SourceColimit k → TargetColimit k
  connectivity : Nat → Nat
  /-- Connectivity `c n` gives bijectivity in every degree `k < c n`. -/
  stage_bijective : ∀ n k, k < connectivity n → Function.Bijective (stageMap n k)
  /-- Stability/continuity of homotopy groups under the chosen colimit. -/
  colimit_bijective_of_eventual : ∀ k,
    (∃ N, ∀ n, N ≤ n → Function.Bijective (stageMap n k)) →
      Function.Bijective (colimitMap k)

/-- C9, abstract form: if the connectivity of the finite-stage maps tends
 to infinity and homotopy groups commute with the colimit, then the induced
 map on every colimit homotopy group is bijective. -/
theorem colimit_map_bijective_of_connectivity_tends_to_infinity
    (S : HomotopyColimitSystem)
    (hconn : ConnectivityTendsToInfinity S.connectivity) :
    ∀ k, Function.Bijective (S.colimitMap k) := by
  intro k
  obtain ⟨N, hN⟩ := hconn k
  apply S.colimit_bijective_of_eventual k
  refine ⟨N, ?_⟩
  intro n hn
  exact S.stage_bijective n k (hN n hn)

end HiltonMilnor
