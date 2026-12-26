import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# When infinite tests cannot occur

`Geometry.compact_outcomes`: infinite tests cannot occur when the outcomes carry a compact topology in which
every weight `δ_x` is continuous.  The proof is direct: near `z` the weight `δ_z` is greater than one half, and
a test has at most one outcome there.  It uses neither that the topology is Hausdorff nor (C), and from (S) only
`δ_x(x) = 1`.
-/

set_option autoImplicit false

namespace ChainLaw

open Set

/-- **A bound for the size of the tests**, for sets `E` whose finite parts have weight at most one -/
theorem tests_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X] (δ : X → X → ℝ) (self : ∀ x, δ x x = 1) (cont : ∀ x, Continuous (δ x)) :
    ∃ N : ℕ, ∀ E : Set X, (∀ x, ∀ s : Finset X, (s : Set X) ⊆ E → ∑ y ∈ s, δ x y ≤ 1) → E.Finite ∧ E.ncard ≤ N := by
  classical
  let U : X → Set X := fun x => {y | 1 / 2 < δ x y}
  have op : ∀ x, IsOpen (U x) := fun x => isOpen_lt continuous_const (cont x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U op fun x _ => mem_iUnion.2 ⟨x, by
    show 1 / 2 < δ x x; rw [self]; norm_num⟩
  refine ⟨t.card, fun E hE => ?_⟩
  -- every outcome of `E` lies near to a member of `t`, and two outcomes of `E` to different ones
  have ex : ∀ y : X, ∃ x ∈ t, 1 / 2 < δ x y := fun y => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 (ht (mem_univ y))
    obtain ⟨hx, h⟩ := mem_iUnion.1 hx
    exact ⟨x, hx, h⟩
  choose f hf near using ex
  have inj : InjOn f E := by
    intro y hy y' hy' e
    by_contra ne
    have := hE (f y) {y, y'} (by
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact hy
      · rw [Finset.mem_singleton.1 hz]; exact hy')
    rw [Finset.sum_pair ne] at this
    have h1 := near y
    have h2 := near y'
    rw [← e] at h2
    linarith
  have maps : MapsTo f E (t : Set X) := fun y _ => hf y
  have fin : E.Finite := Set.Finite.of_injOn maps inj t.finite_toSet
  refine ⟨fin, ?_⟩
  have := ncard_le_ncard_of_injOn f maps inj t.finite_toSet
  rwa [ncard_coe_finset] at this

/-- **`Geometry.compact_outcomes`**: let the outcomes carry a compact topology, and let every `δ_x` be a weight
    on the tests, of whatever size, with `δ_x(x) = 1`.  If every `δ_x` is continuous, the tests are finite, and
    there is a bound for their size. -/
theorem no_infinite_tests {X : Type*} [TopologicalSpace X] [CompactSpace X] (tests : Set (Set X)) (δ : X → X → ℝ) (nonneg : ∀ x y, 0 ≤ δ x y)
    (weight : ∀ x, ∀ E ∈ tests, HasSum (fun y : E => δ x y) 1) (self : ∀ x, δ x x = 1) (cont : ∀ x, Continuous (δ x)) :
    ∃ N : ℕ, ∀ E ∈ tests, E.Finite ∧ E.ncard ≤ N := by
  classical
  obtain ⟨N, h⟩ := tests_bounded δ self cont
  refine ⟨N, fun E hE => h E fun x s hs => ?_⟩
  have := sum_le_hasSum (s.subtype (· ∈ E)) (fun y _ => nonneg x y) (weight x E hE)
  have e : ∑ y ∈ s.subtype (· ∈ E), δ x y = ∑ y ∈ s, δ x y := by
    rw [← Finset.sum_subtype_map_embedding (p := (· ∈ E)) (s := s.subtype (· ∈ E)) (f := fun y => δ x y) (g := fun y => δ x y) (fun _ _ => rfl)]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs (Finset.mem_coe.2 h), h⟩⟩
  rwa [e] at this

end ChainLaw
