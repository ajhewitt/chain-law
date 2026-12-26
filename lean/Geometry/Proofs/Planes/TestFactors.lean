import Geometry.Proofs.Planes.Factors
import Geometry.Proofs.Planes.HeightTwo

/-!
# Every table with a test is the set of the points of a factor

If the probabilities of finitely many outcomes that exclude one another add up to one, the outcomes of a table are the
points of a two-element lattice (one outcome), of an `MO_κ` (two), of a classical plane (three) or of the lattice of
subspaces of a Hermitian space (four or more), and the numbers are a transition probability of it.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-! ### The lattice of height two over a set with partners -/

namespace MOLat

variable {X : Type u} {σ : X → X}

theorem isMO [Nonempty X] {σ : X → X} (inv : ∀ x, σ (σ x) = x) (ne : ∀ x, x ≠ σ x) (two : ∃ x y, y ≠ x ∧ y ≠ σ x) : (ortho σ inv ne).IsMO where
  rank P := by
    cases P with
    | bot => exact .inl rfl
    | pt x => exact .inr (.inl (isAtom_pt x))
    | top => exact .inr (.inr rfl)
  join P Q hP hQ PQ := by
    obtain ⟨x, rfl⟩ := isAtom_iff.1 hP
    obtain ⟨y, rfl⟩ := isAtom_iff.1 hQ
    exact sup_pt fun e => PQ (congrArg pt e)
  pairs := by
    obtain ⟨x, y, h1, h2⟩ := two
    exact ⟨pt x, pt y, isAtom_pt x, isAtom_pt y, fun e => h1 (pt.inj e), fun e => h2 (pt.inj e)⟩
  atom P hP := by obtain ⟨x, rfl⟩ := isAtom_iff.1 hP; exact isAtom_pt _

end MOLat

/-! ### The factor of a table -/

namespace Table

variable {X : Type u} (T : Table X)

/-- **the outcomes of a table with a test are the points of a factor, and the numbers are a transition
    probability** -/
def HasFactor : Prop :=
  ∃ (F : Type u) (_ : Lattice F) (_ : BoundedOrder F) (O : Ortho F) (w : Point F → F → ℝ) (e : X ≃ Point F), O.IsFactor ∧ O.IsTransition w ∧
    ∀ x y, w (e x) (e y).1 = T.p x y

variable {T}

/-- one outcome -/
theorem hasFactor_one {b : X} (sum : ∀ x, T.p x b = 1) : T.HasFactor := by
  classical
  have all : ∀ x, x = b := fun x => T.eq_of_one (sum x)
  -- the two-element lattice of the subsets of a point
  let O : Ortho (Set PUnit.{u + 1}) := ⟨fun P => Pᶜ, fun h => Set.compl_subset_compl.2 h, compl_compl, Set.inter_compl_self⟩
  have two : O.IsTwo := by
    refine ⟨fun k => ?_, fun P => ?_⟩
    · have : PUnit.unit ∈ (∅ : Set PUnit.{u + 1}) := by rw [show (∅ : Set PUnit) = ⊥ from rfl, k]; trivial
      exact this
    · rcases P.eq_empty_or_nonempty with k | k
      · exact .inl k
      · exact .inr (Subsingleton.eq_univ_of_nonempty k)
  refine ⟨Set PUnit.{u + 1}, inferInstance, inferInstance, O, _, Equiv.ofBijective (fun _ => ⟨⊤, two.top_atom⟩) ⟨fun x y _ => by rw [all x, all y], fun P =>
    ⟨b, Subtype.ext (two.pt P).symm⟩⟩, .inl two, two.trans, fun x y => ?_⟩
  show (if (⊤ : Set PUnit) = ⊤ then (1 : ℝ) else 0) = _
  rw [if_pos rfl, all x, all y, T.self]

/-- two outcomes -/
theorem hasFactor_two {a b : X} (ab : T.p a b = 0) (sum : ∀ x, T.p x a + T.p x b = 1) : T.HasFactor := by
  classical
  have ex : ∀ v, ∃ v', T.p v v' = 0 ∧ ∀ z, T.p z v + T.p z v' = 1 := fun v => by
    obtain ⟨v', h1, -, h3⟩ := T.opp ab (sum v)
    exact ⟨v', h1, fun z => (h3 z).2 (sum z)⟩
  choose σ h1 h2 using ex
  have uniq : ∀ {v u : X}, T.p v u = 0 → u = σ v := fun {v u} k => T.eq_of_one (by have := h2 v u; rw [T.symm0 k] at this; linarith)
  have inv : ∀ x, σ (σ x) = x := fun x => (uniq (T.symm0 (h1 x))).symm
  have ne : ∀ x, x ≠ σ x := fun x k => by have := h1 x; rw [← k, T.self] at this; exact one_ne_zero this
  have : Nonempty X := ⟨a⟩
  -- a second pair, since the outcomes are linked
  have two : ∃ x y, y ≠ x ∧ y ≠ σ x := by
    by_contra k
    push Not at k
    -- every outcome is `a` or `b`, and there is no way from `a` to `b`
    have stuck : ∀ {x y}, Relation.ReflTransGen (fun x y => T.p x y ≠ 0) x y → y = x := by
      intro x y r
      induction r with
      | refl => rfl
      | @tail y z _ s ih =>
        rw [ih] at s
        by_contra j
        exact s (by rw [k x z j]; exact h1 x)
    have e1 := stuck (T.reach a)
    have e2 := stuck (T.reach b)
    rw [e1, ← e2, T.self] at ab; exact one_ne_zero ab
  have mo := MOLat.isMO inv ne two
  let e := MOLat.ptEquiv (X := X) σ
  have e1 : ∀ x : X, (e x).1 = .pt x := fun x => rfl
  let g : Point (MOLat X σ) → Point (MOLat X σ) → ℝ := fun x y => T.p (e.symm x) (e.symm y)
  have tr := mo.trans (g := g) (fun x y => T.nonneg _ _) (fun x y => ⟨fun k => e.symm.injective (T.eq_of_one k), fun k => by rw [k]; exact T.self _⟩) (fun x y => by
    obtain ⟨y, rfl⟩ := e.surjective y
    have : (⟨(MOLat.ortho σ inv ne).perp (e y).1, mo.atom _ (e y).2⟩ : Point (MOLat X σ)) = e (σ y) := Subtype.ext rfl
    rw [this]
    show T.p _ (e.symm (e y)) + T.p _ (e.symm (e (σ y))) = 1
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact h2 _ _)
  refine ⟨MOLat X σ, inferInstance, inferInstance, MOLat.ortho σ inv ne, mo.ext g, e, .inr (.inl mo), tr, fun x y => ?_⟩
  rw [mo.ext_atom g (e x) (e y)]
  show T.p (e.symm (e x)) (e.symm (e y)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- three outcomes -/
theorem hasFactor_three {a b c : X} (h : T.Tri a b c) (sum : ∀ x, T.On3 a b c x) : T.HasFactor := by
  have rank : T.Rank3 := fun {a' b' c' d'} ab ca cb da db => by
    have h' : T.Tri a' b' c' := ⟨ab, T.symm0 ca, T.symm0 cb⟩
    have := h.change h' (sum _) (sum _) (sum _) (sum d')
    unfold On3 at this
    rw [da, db, zero_add, zero_add] at this
    exact (T.eq_of_one this).symm
  let G := T.plane h.three rank
  have orth : ∀ x y, G.orth x y ↔ T.p x y = 0 := fun x y => Iff.rfl
  have tr := G.prob_transition orth
  refine ⟨G.Lat, inferInstance, inferInstance, G.lat, G.prob T, G.pointEquiv, .inr (.inr (.inl ⟨G.isPlane, G.isPlane.main.1 ⟨_, tr⟩⟩)), tr, fun x y => ?_⟩
  show T.p (G.pointEquiv.symm (G.pointEquiv x)) y = _
  rw [G.pointEquiv.symm_apply_apply]

/-- **The factor theorem.** -/
theorem hasFactor {B : Finset X} (orth : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → T.p a b = 0) (sum : ∀ x, ∑ b ∈ B, T.p x b = 1) : T.HasFactor := by
  classical
  rcases Nat.lt_or_ge B.card 4 with lt | ge
  · have : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
    rcases this with k | k | k | k
    · have := sum T.own
      rw [Finset.card_eq_zero.1 k, Finset.sum_empty] at this
      exact absurd this zero_ne_one
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 k
      exact hasFactor_one fun x => by have := sum x; rwa [Finset.sum_singleton] at this
    · obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.1 k
      exact hasFactor_two (orth a (by simp) b (by simp) ab) fun x => by have := sum x; rwa [Finset.sum_pair ab] at this
    · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 k
      refine hasFactor_three ⟨orth a (by simp) b (by simp) ab, orth a (by simp) c (by simp) ac, orth b (by simp) c (by simp) bc⟩ fun x => ?_
      have := sum x
      rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc, ← add_assoc] at this
      exact this
  · obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ : ∃ a b c, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      obtain ⟨S, sub, hS⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hS
      exact ⟨a, b, c, sub (by simp), sub (by simp), sub (by simp), ab, ac, bc⟩
    have three : T.Three := ⟨a, b, c, orth a ha b hb ab, orth a ha c hc ac, orth b hb c hc bc⟩
    obtain ⟨D, V, _, _, _, _, _, H, p, e, dim, tr, val⟩ := T.exists_high three.sym orth sum ge
    refine ⟨Submodule Dᵐᵒᵖ V, inferInstance, inferInstance, H.ortho, p, e, .inr (.inr (.inr ⟨D, V, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, H, dim, ⟨p, tr⟩, OrderIso.refl _, fun P => rfl⟩)), tr, val⟩

end Table

end ChainLaw
