import Answers.Proofs.Sequences
import Answers.Words.Notions
import Answers.Words.PairsWorld

/-!
# States in pairs: `Answers.no_three_states`

If no three states exclude one another, there is only the own state, or the states come in pairs.
Conversely the numbers `p` between the pairs are arbitrary: every such table comes from a world
with (1).
-/

set_option autoImplicit false

namespace ChainLaw

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- **`Answers.no_three_states`, one half.** -/
theorem Premise1.pairs (H : W.Premise1 ans) (h3 : ¬ W.ThreeStates ans) :
    (∀ x : W.State, x = own W) ∨
      ∀ y : W.State, ∃ z : W.State, (∀ x, Excludes ans y x ↔ x = z) ∧
        ∀ x : W.State, x.prob [ans y] + x.prob [ans z] = 1 := by
  by_cases h : ∀ x : W.State, x = own W
  · exact Or.inl h
  refine Or.inr fun y => ?_
  obtain ⟨x, hx⟩ : ∃ x, x ≠ y := by
    by_contra k; push Not at k
    exact h fun x => (k x).trans (k (own W)).symm
  have lone : ∀ z₁ z₂ : W.State, H.table.p z₁ y = 0 → H.table.p z₂ y = 0 → z₁ = z₂ := by
    intro z₁ z₂ h1 h2
    by_contra k
    exact h3 ⟨z₂, y, H.table.lv z₂ z₁, h2, H.table.symm0 (H.table.lv_perp k),
      H.table.symm0 (H.table.perp_lv k (H.table.symm0 h2) h1)⟩
  have hz : H.table.p (H.table.lv y x) y = 0 := H.table.lv_perp hx
  refine ⟨H.table.lv y x, fun w => ⟨fun hw => ?_, ?_⟩, fun w => ?_⟩
  · exact lone w _ (H.table.symm0 hw) hz
  · rintro rfl; exact H.table.symm0 hz
  · by_cases hw : w = y
    · rw [hw]
      show H.table.p y y + H.table.p y _ = 1
      rw [H.table.self, H.table.symm0 hz, add_zero]
    · have e : H.table.lv y w = H.table.lv y x := lone _ _ (H.table.lv_perp hw) hz
      have := H.table.p_lv hw
      rw [e] at this
      show H.table.p w y + H.table.p w _ = 1
      rw [this]; ring

end World

namespace Pairs

variable {X : Type*} (D : Pairs X)

/-- The state that belongs to an element, if there is one besides `e` and `e*`. -/
theorem state {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) (x : X) :
    ∃ w, 0 < D.walk e w ∧ stop e w = x := by
  have pos : ∀ {x y : X}, y ≠ D.star x → 0 < D.p x y := fun {x y} h =>
    lt_of_le_of_ne (D.nonneg x y) fun k => h ((D.zero_iff x y).1 k.symm)
  by_cases hx : x = D.star e
  · refine ⟨[z, x], ?_, rfl⟩
    show 0 < D.p e z * (D.p z x * 1)
    have : x ≠ D.star z := by
      rw [hx]; intro k
      apply h1
      rw [← D.star_star z, ← k, D.star_star]
    have := pos h2; have := pos ‹x ≠ D.star z›
    positivity
  · exact ⟨[x], by show 0 < D.p e x * 1; rw [mul_one]; exact pos hx, rfl⟩

/-- **`Answers.pairs_are_arbitrary`**: every table of pairs with more than two elements is the table of
    a world with (1), whatever its numbers. -/
theorem exists_world {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) :
    ∃ st : X ≃ (D.world e).State, st e = World.own (D.world e) ∧
      (∀ x y, (st x).prob [y] = D.p x y) ∧ (D.world e).Premise1 st.symm := by
  let f : X → (D.world e).State := fun x => ⟨D.walk x, by
    obtain ⟨w, hw, hx⟩ := D.state h1 h2 x
    refine ⟨w, hw, fun v => ?_⟩
    show D.walk x v = D.walk e (w ++ v) / D.walk e w
    rw [D.walk_append, hx, mul_div_cancel_left₀ _ hw.ne']⟩
  have hf : ∀ x v, (f x).prob v = D.walk x v := fun _ _ => rfl
  have p1 : ∀ x y, (f x).prob [y] = D.p x y := fun x y => mul_one _
  have inj : Function.Injective f := by
    intro x y h
    have := p1 x x
    rw [h, p1, (D.one_iff x x).2 rfl] at this
    exact ((D.one_iff y x).1 this).symm
  have sur : Function.Surjective f := by
    rintro ⟨s, w, hw, hs⟩
    refine ⟨stop e w, World.State.ext fun v => ?_⟩
    show D.walk _ v = s v
    have hw' : 0 < D.walk e w := hw
    rw [hs]
    show _ = D.walk e (w ++ v) / D.walk e w
    rw [D.walk_append, mul_div_cancel_left₀ _ hw'.ne']
  let st := Equiv.ofBijective f ⟨inj, sur⟩
  have cert : ∀ (s : (D.world e).State) (Q : X), s.prob [Q] = 1 ↔ s = st Q := by
    intro s Q
    obtain ⟨x, rfl⟩ := sur s
    rw [p1, D.one_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => inj h⟩
  refine ⟨st, rfl, p1, ⟨fun x y => ?_, fun x Q hQ w => ?_⟩⟩
  · rw [cert, st.apply_symm_apply]
  · have : st.symm x = Q := by rw [(cert x Q).1 hQ, st.symm_apply_apply]
    rw [this]
    show D.walk e (w ++ [Q, Q]) = D.walk e (w ++ [Q])
    rw [D.walk_append, D.walk_append]
    show _ * (D.p _ Q * (D.p Q Q * 1)) = _ * (D.p _ Q * 1)
    rw [(D.one_iff Q Q).2 rfl]; ring

/-- In such a world no three states exclude one another. -/
theorem not_three {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) {st : X ≃ (D.world e).State}
    (hp : ∀ x y, (st x).prob [y] = D.p x y) : ¬ (D.world e).ThreeStates st.symm := by
  rintro ⟨a, b, c, ab, ac, bc⟩
  obtain ⟨a, rfl⟩ := st.surjective a
  obtain ⟨b, rfl⟩ := st.surjective b
  obtain ⟨c, rfl⟩ := st.surjective c
  unfold World.Excludes at ab ac bc
  rw [st.symm_apply_apply, hp, D.zero_iff] at ab ac bc
  have : c = b := ac.trans ab.symm
  rw [this] at bc
  exact D.star_ne b bc.symm

end Pairs

end ChainLaw
