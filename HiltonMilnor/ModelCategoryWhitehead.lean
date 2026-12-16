import Mathlib.AlgebraicTopology.ModelCategory.Homotopy

/-!
# C12: Whitehead theorem in model categories

Mathlib proves the Whitehead theorem for any model category: a weak
 equivalence between objects that are both cofibrant and fibrant admits a
homotopy inverse. This module gives the result a project-local name.

The theorem below is genuine model-categorical homotopy equivalence data:
its two inverse laws are expressed by `RightHomotopyRel`, not merely by
pointwise inverse functions. Mathlib's theorem is the proof; this file
re-exports it for the Hilton--Milnor development.

This does not yet identify the classical `Topology.CWComplex` structures
with cofibrant objects of a model structure on `TopCat`. That bridge is a
separate missing formalization.
-/

universe v u

namespace HiltonMilnor

open CategoryTheory
open HomotopicalAlgebra

/-- Whitehead's theorem in a model category: a weak equivalence between
bifibrant objects has an inverse up to genuine right homotopy. -/
theorem whitehead_of_bifibrant_weakEquivalence
    {C : Type u} [Category.{v, u} C] [ModelCategory C]
    {X Y : C}
    [IsCofibrant X] [IsCofibrant Y]
    [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] :
    ∃ g : Y ⟶ X,
      RightHomotopyRel (f ≫ g) (𝟙 X) ∧
      RightHomotopyRel (g ≫ f) (𝟙 Y) := by
  exact RightHomotopyClass.whitehead f

/-- The corresponding statement using left homotopies. -/
theorem whitehead_of_bifibrant_weakEquivalence_left
    {C : Type u} [Category.{v, u} C] [ModelCategory C]
    {X Y : C}
    [IsCofibrant X] [IsCofibrant Y]
    [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] :
    ∃ g : Y ⟶ X,
      LeftHomotopyRel (f ≫ g) (𝟙 X) ∧
      LeftHomotopyRel (g ≫ f) (𝟙 Y) := by
  exact LeftHomotopyClass.whitehead f

end HiltonMilnor
