import Mathlib.Logic.Equiv.Basic

/-!
# C10: weak homotopy equivalence

We model the homotopy groups (including components in degree zero) as
families of types.  A map is a weak homotopy equivalence precisely when it
induces bijections in every degree.  This is the algebraic content of C10;
the construction of these groups from pointed topological spaces remains
outside this file.
-/

namespace HiltonMilnor

/-- Homotopy invariants of a space, with degree zero interpreted as components. -/
structure HomotopyProfile where
  groupLikeInvariant : Nat → Type

/-- The maps induced by a continuous map on all homotopy invariants. -/
structure InducedHomotopyMap (X Y : HomotopyProfile) where
  map : ∀ n, X.groupLikeInvariant n → Y.groupLikeInvariant n

/-- A weak homotopy equivalence at the level of homotopy invariants. -/
def IsWeakHomotopyEquivalence {X Y : HomotopyProfile}
    (f : InducedHomotopyMap X Y) : Prop :=
  ∀ n, Function.Bijective (f.map n)

/-- If the induced maps on all homotopy groups/components are bijective,
then the map is a weak homotopy equivalence. -/
theorem weakHomotopyEquiv_of_all_degrees_bijective
    {X Y : HomotopyProfile} (f : InducedHomotopyMap X Y)
    (h : ∀ n, Function.Bijective (f.map n)) :
    IsWeakHomotopyEquivalence f := h

/-- Bijectivity degree-by-degree is equivalent to the weak-equivalence
predicate used in this development. -/
theorem weakHomotopyEquiv_iff
    {X Y : HomotopyProfile} (f : InducedHomotopyMap X Y) :
    IsWeakHomotopyEquivalence f ↔ ∀ n, Function.Bijective (f.map n) := Iff.rfl

end HiltonMilnor
