import Mathlib.Logic.Equiv.Basic
import HiltonMilnor.WeakHomotopy

/-!
# C12: Whitehead principle on homotopy profiles

This file proves the profile-level statement that a degreewise bijective
family of invariants has a degreewise inverse. This is deliberately not
identified with the classical topological Whitehead theorem: the profile
model does not itself contain spaces, CW structures, or actual homotopies.

A separate file, `ModelCategoryWhitehead.lean`, exposes Mathlib's genuine
model-categorical Whitehead theorem, with actual left/right homotopies.
-/

namespace HiltonMilnor

/-- An equivalence of homotopy profiles, degree by degree. -/
structure ProfileEquivalence (X Y : HomotopyProfile) where
  degreeEquiv : ∀ n, X.groupLikeInvariant n ≃ Y.groupLikeInvariant n

/-- The forward map underlying a profile equivalence. -/
def ProfileEquivalence.toMap {X Y : HomotopyProfile}
    (e : ProfileEquivalence X Y) : InducedHomotopyMap X Y where
  map := fun n => e.degreeEquiv n

/-- A weak equivalence induces an equivalence in every degree. -/
noncomputable def profileEquiv_of_weakHomotopyEquiv
    {X Y : HomotopyProfile} (f : InducedHomotopyMap X Y)
    (h : IsWeakHomotopyEquivalence f) :
    ProfileEquivalence X Y := by
  refine ⟨?_⟩
  intro n
  exact Equiv.ofBijective (f.map n) (h n)

/-- A profile equivalence gives a weak homotopy equivalence of profiles. -/
theorem weakHomotopyEquiv_of_profileEquiv
    {X Y : HomotopyProfile} (e : ProfileEquivalence X Y) :
    IsWeakHomotopyEquivalence e.toMap := by
  intro n
  exact (e.degreeEquiv n).bijective

/-- A weak equivalence is exactly a degreewise equivalence of profiles. -/
theorem profileEquiv_iff_weakHomotopyEquiv
    {X Y : HomotopyProfile} (f : InducedHomotopyMap X Y) :
    (∃ e : ProfileEquivalence X Y, e.toMap = f) ↔
      IsWeakHomotopyEquivalence f := by
  constructor
  · rintro ⟨e, rfl⟩
    exact weakHomotopyEquiv_of_profileEquiv e
  · intro h
    let e := profileEquiv_of_weakHomotopyEquiv f h
    refine ⟨e, ?_⟩
    cases f
    rfl

/-- Algebraic equivalence data on homotopy profiles. The inverse laws here
are equalities of functions on the invariant types, not topological
homotopies of maps of spaces. -/
structure HomotopyEquivalence (X Y : HomotopyProfile) where
  forward : InducedHomotopyMap X Y
  backward : InducedHomotopyMap Y X
  left_inverse : ∀ n (x : X.groupLikeInvariant n),
    backward.map n (forward.map n x) = x
  right_inverse : ∀ n (y : Y.groupLikeInvariant n),
    forward.map n (backward.map n y) = y

/-- The profile-level Whitehead property: degreewise bijections give a
pointwise inverse equivalence of invariant profiles. This definition has no
CW-space hypothesis, because the objects here are only abstract profiles. -/
structure CWWhiteheadProperty where
  upgrade : ∀ {X Y : HomotopyProfile}
    (f : InducedHomotopyMap X Y),
    IsWeakHomotopyEquivalence f → HomotopyEquivalence X Y

/-- Proof of `CWWhiteheadProperty` on the abstract profile layer.
For each degree, use the inverse of the bijection supplied by weak
homotopy equivalence. -/
noncomputable def cwWhiteheadProperty : CWWhiteheadProperty where
  upgrade := by
    intro X Y f h
    let e : ProfileEquivalence X Y := profileEquiv_of_weakHomotopyEquiv f h
    refine
      { forward := f
        backward := ⟨fun n => (e.degreeEquiv n).symm⟩
        left_inverse := ?_
        right_inverse := ?_ }
    · intro n x
      exact (e.degreeEquiv n).symm_apply_apply x
    · intro n y
      exact (e.degreeEquiv n).apply_symm_apply y

/-- The proved profile-level Whitehead upgrade. -/
noncomputable def homotopyEquiv_of_weakHomotopyEquiv
    {X Y : HomotopyProfile}
    (f : InducedHomotopyMap X Y)
    (h : IsWeakHomotopyEquivalence f) :
    HomotopyEquivalence X Y :=
  cwWhiteheadProperty.upgrade f h

end HiltonMilnor
