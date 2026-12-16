import Whitehead.Theorem

/-! Compact control for sequential weak topologies, and passage from
finite-stage connectivity to a homotopy equivalence of CW complexes. -/

open scoped Topology Topology.Homotopy unitInterval
open Whitehead
namespace HiltonMilnor.Limit
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Increasing subspaces with the final topology of the inclusions. -/
structure Filtration (X : Type u) [TopologicalSpace X] where
  stage : ℕ → Set X
  mono : Monotone stage
  cover : ∀ x, ∃ n, x ∈ stage n
  finalClosed : ∀ s : Set X, (∀ n, IsClosed ((Subtype.val : stage n → X) ⁻¹' s)) →
    IsClosed s

/-- An escaping sequence would have closed tails, whose complements
form an increasing cover with no single member covering K. -/
theorem compact_bounded [T1Space X] (F : Filtration X) {K : Set X} (hK : IsCompact K) :
    ∃ n, K ⊆ F.stage n := by
  classical
  by_contra h
  have esc : ∀ n, ∃ x ∈ K, x ∉ F.stage n := by
    intro n
    by_contra! hn
    exact h ⟨n, fun x hx => hn x hx⟩
  choose a ha he using esc
  let tail := fun n : ℕ => a '' Set.Ici n
  have closed : ∀ n, IsClosed (tail n) := by
    intro n
    apply F.finalClosed
    intro m
    apply Set.Finite.isClosed
    apply Set.Finite.preimage (f := (Subtype.val : F.stage m → X))
      Subtype.val_injective.injOn ((Set.finite_Iio m).image a) |>.subset
    intro x hx
    obtain ⟨i, _, hi⟩ := hx
    refine ⟨i, ?_, hi⟩
    exact lt_of_not_ge fun hmi => he i (F.mono hmi (hi.symm ▸ x.property))
  have cov : K ⊆ ⋃ n, (tail n)ᶜ := by
    intro x _
    obtain ⟨n, hn⟩ := F.cover x
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact he i (F.mono hi hn)
  have ant : Antitone tail := fun _ _ hnm => Set.image_mono (Set.Ici_subset_Ici.mpr hnm)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (tail n)ᶜ)
    (fun n => (closed n).isOpen_compl) cov
    (fun i j => ⟨max i j, Set.compl_subset_compl.mpr (ant (le_max_left i j)),
      Set.compl_subset_compl.mpr (ant (le_max_right i j))⟩)
  exact hn (ha n) ⟨n, Set.mem_Ici.mpr (le_refl n), rfl⟩

def inc (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

def piMap (f : C(X, Y)) (x : X) (k : ℕ) :=
  Whitehead.HomotopyGroup.map (N := Fin (k+1)) f (x := x) rfl

/-- Connectivity in the stable range, with degree zero treated separately. -/
def StableThrough (f : C(X, Y)) (d : ℕ) : Prop :=
  Function.Bijective (componentMap f) ∧
    ∀ x, ∀ k : ℕ, k + 1 ≤ d → Function.Bijective (piMap f x k)

def Growing (F : Filtration X) (f : C(X, Y)) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, StableThrough (f.comp (inc (F.stage n))) d

theorem components (F : Filtration X) (f : C(X, Y)) (h : Growing F f) :
    Function.Bijective (componentMap f) := by
  obtain ⟨N, hN⟩ := h 0
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨i, hi⟩ := F.cover x
    obtain ⟨j, hj⟩ := F.cover y
    let n := max N (max i j)
    let p : F.stage n := ⟨x, F.mono (by unfold n; omega : i ≤ n) hi⟩
    let q : F.stage n := ⟨y, F.mono (by unfold n; omega : j ≤ n) hj⟩
    have e : ZerothHomotopy.mk p = ZerothHomotopy.mk q :=
      (hN n (le_max_left _ _)).1.1 hab
    exact congrArg (componentMap (inc (F.stage n))) e
  · intro b
    obtain ⟨a, ha⟩ := (hN N le_rfl).1.2 b
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨ZerothHomotopy.mk x.val, ha⟩

/-- Restrict a representative to a stage containing the whole cube. -/
def restrictLoop {A : Set X} {x : X} (hx : x ∈ A) {N : Type}
    (p : Ω^ N X x) (hp : Set.range p.1 ⊆ A) : Ω^ N A (⟨x, hx⟩ : A) :=
  ⟨⟨fun t => ⟨p.1 t, hp ⟨t, rfl⟩⟩, p.1.continuous.subtype_mk _⟩,
    fun t ht => Subtype.ext (p.property t ht)⟩

/-- C9: for each positive degree the map of the union is bijective.
Only representatives in the source need to be bounded, since the target is fixed. -/
theorem pi_bijective [T1Space X] (F : Filtration X) (f : C(X, Y)) (h : Growing F f)
    (x : X) (k : ℕ) : Function.Bijective (piMap f x k) := by
  obtain ⟨N, hN⟩ := h (k+1)
  obtain ⟨i, hi⟩ := F.cover x
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q eq
    obtain ⟨j, hj⟩ := compact_bounded F
      ((isCompact_range p.1.continuous).union (isCompact_range q.1.continuous))
    let n := max N (max i j)
    have hx : x ∈ F.stage n := F.mono (show i ≤ n by unfold n; omega) hi
    have hc := hj.trans (F.mono (show j ≤ n by unfold n; omega))
    let p' := restrictLoop hx p (Set.Subset.trans Set.subset_union_left hc)
    let q' := restrictLoop hx q (Set.Subset.trans Set.subset_union_right hc)
    have e : (⟦p'⟧ : HomotopyGroup (Fin (k+1)) (F.stage n) ⟨x,hx⟩) = ⟦q'⟧ :=
      ((hN n (le_max_left _ _)).2 ⟨x,hx⟩ k le_rfl).1 eq
    exact congrArg (piMap (inc (F.stage n)) ⟨x,hx⟩ k) e
  · intro b
    let n := max N i
    let z : F.stage n := ⟨x, F.mono (le_max_right N i) hi⟩
    obtain ⟨a, ha⟩ := ((hN n (le_max_left _ _)).2 z k le_rfl).2 b
    refine ⟨piMap (inc (F.stage n)) z k a, ?_⟩
    exact (Whitehead.HomotopyGroup.map_comp (inc (F.stage n)) (x := z) rfl f rfl a).trans ha

/-- C10: actual path components and all positive degrees at every base point. -/
theorem weak [T1Space X] (F : Filtration X) (f : C(X, Y)) (h : Growing F f) :
    Whitehead.IsWeakHomotopyEquivalence f :=
  ⟨components F f h, pi_bijective F f h⟩

/-- C12: the continuous map itself has a two-sided homotopy inverse. -/
noncomputable def equivalence {A B : TopCat.{u}} [T1Space A]
    (cA : TopCat.CWComplex A) (cB : TopCat.CWComplex B)
    (F : Filtration A) (f : C(A, B)) (h : Growing F f) :
    ContinuousMap.HomotopyEquiv A B :=
  Whitehead.whiteheadEquiv cA cB f (weak F f h)

theorem equivalence_forward {A B : TopCat.{u}} [T1Space A]
    (cA : TopCat.CWComplex A) (cB : TopCat.CWComplex B)
    (F : Filtration A) (f : C(A, B)) (h : Growing F f) :
    (equivalence cA cB F f h).toFun = f := rfl

end HiltonMilnor.Limit
