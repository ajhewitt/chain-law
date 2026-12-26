import Shared.Table.Hurwitz
import Shared.Table.Numbers

/-!
# What the two parts of Premise (2) say about the numbers

The closing step in the proof of `Answers.what_order_tells`, for one triple of states.  The order of two
noes on the line of `a` and `b` makes no difference exactly if every number is its own conjugate, and
if round trips can be exchanged, the numbers commute.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E) {a b v₀ : X}

/-- The noes that belong to `u` and `v`, one after the other, as a map of the changes along `a`. -/
def Pair (a u v : X) : Module.End ℝ E := S.pr a * (S.pr u * (S.pr v * S.pr a))

/-- Two maps of the changes along `a` are the same if they are so there. -/
theorem eq_on (ha : T.p a c = 0) {A B : Module.End ℝ E} (hA : A * S.pr a = A) (hB : B * S.pr a = B)
    (h : ∀ y : S.Na a, A y = B y) : A = B := by
  ext x
  have e1 : A (S.pr a x) = A x := congrArg (fun C : Module.End ℝ E => C x) hA
  have e2 : B (S.pr a x) = B x := congrArg (fun C : Module.End ℝ E => C x) hB
  rw [← e1, ← e2]; exact h ⟨S.pr a x, ⟨x, rfl⟩⟩

section

variable (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
variable (hv : T.p v₀ a + T.p v₀ b = 1)
variable {C : LengthMul (S.Na a)}
variable (h1 : ∀ L ∈ S.maps a b v₀, ∃ m : S.Na a, ∀ y : S.Na a, L y = C.mul m y)
variable (h2 : ∀ m : S.Na a, ∃ L ∈ S.maps a b v₀, ∀ y : S.Na a, L y = C.mul m y)

include h2 in
/-- The values of the maps at the unit span everything. -/
theorem from_gens {Pr : S.Na a → Prop} (h0 : Pr 0) (hadd : ∀ m n, Pr m → Pr n → Pr (m + n))
    (hsmul : ∀ (r : ℝ) m, Pr m → Pr (r • m))
    (gen : ∀ v, T.p v a + T.p v b = 1 → ∀ m : S.Na a, S.G a b v₀ v C.one = m → Pr m) (m : S.Na a) :
    Pr m := by
  obtain ⟨L, hL, e⟩ := h2 m
  have e1 : L C.one = m := by rw [e, C.mul_one]
  have key : ∀ L ∈ S.maps a b v₀, ∃ m : S.Na a, L C.one = m ∧ Pr m := by
    intro L hL
    refine Submodule.span_induction (p := fun L _ => ∃ m : S.Na a, L (C.one : E) = (m : E) ∧ Pr m)
      ?_ ?_ ?_ ?_ hL
    · rintro _ ⟨v, hv, rfl⟩
      let m : S.Na a := ⟨S.G a b v₀ v C.one, ⟨_, rfl⟩⟩
      exact ⟨m, rfl, gen v hv m rfl⟩
    · exact ⟨0, rfl, h0⟩
    · rintro A B _ _ ⟨m, m1, m2⟩ ⟨n, n1, n2⟩
      exact ⟨m + n, by rw [LinearMap.add_apply, m1, n1]; rfl, hadd _ _ m2 n2⟩
    · rintro r A _ ⟨m, m1, m2⟩
      exact ⟨r • m, by rw [LinearMap.smul_apply, m1]; rfl, hsmul _ _ m2⟩
  obtain ⟨n, n1, n2⟩ := key L hL
  have : n = m := Subtype.ext (n1.symm.trans e1)
  rwa [← this]

include ha hb hab hv h1 h2 in
/-- If the order of two noes makes no difference, every number is its own conjugate. -/
theorem real_of_order (h : ∀ v, T.p v a + T.p v b = 1 → S.Pair a v₀ v = S.Pair a v v₀)
    (m : S.Na a) : C.conj m = m := by
  have vc := perp_of ha hb hab hv
  refine S.from_gens h2 (Pr := fun m => C.conj m = m) ?_ ?_ ?_ ?_ m
  · have := C.conj_smul 0 0; rwa [zero_smul, zero_smul] at this
  · intro m n e1 e2; rw [C.conj_add, e1, e2]
  · intro r m e1; rw [C.conj_smul, e1]
  · intro v hv' m hm
    have uc := perp_of ha hb hab hv'
    have e := h v hv'
    unfold Pair at e
    rw [S.C_eq ha hb hab vc hv', S.C_eq ha hb hab uc hv, mul_comm (T.p a v)] at e
    have e2 : S.G a b v₀ v = S.G a b v v₀ := add_left_cancel e
    obtain ⟨n, hn⟩ := h1 _ (Submodule.subset_span ⟨v, hv', rfl⟩)
    have nm : n = m := Subtype.ext (by rw [← hm, hn, C.mul_one])
    rw [nm] at hn
    -- the map is its own adjoint
    refine ext_inner_right ℝ fun y => ?_
    have s := S.G_adj ha hb vc uc (C.one : E) (y : E)
    rw [← e2, hn, hn] at s
    have s' : ⟪C.mul m C.one, y⟫_ℝ = ⟪C.one, C.mul m y⟫_ℝ := s
    rw [C.mul_one] at s'
    rw [s', real_inner_comm (C.mul m y), C.adj_left, C.mul_one, real_inner_comm]

include ha hb hab hv h1 in
/-- If every number is its own conjugate, the order of two noes makes no difference. -/
theorem order_of_real (hva : T.p v₀ a ≠ 0) (hvb : T.p v₀ b ≠ 0) (h : ∀ m : S.Na a, C.conj m = m)
    {u v : X} (hu : T.p u a + T.p u b = 1) (hv' : T.p v a + T.p v b = 1) :
    S.Pair a u v = S.Pair a v u := by
  have vc := perp_of ha hb hab hv
  have aa : S.pr a * S.pr a = S.pr a := S.idem ha
  -- the maps are numbers
  have num : ∀ v, T.p v a + T.p v b = 1 → ∃ r : ℝ, S.G a b v₀ v = r • S.pr a ∧
      S.G a b v v₀ = r • S.pr a := by
    intro v hv'
    have uc := perp_of ha hb hab hv'
    obtain ⟨m, hm⟩ := h1 _ (Submodule.subset_span ⟨v, hv', rfl⟩)
    have e1 : m = ⟪m, C.one⟫_ℝ • C.one := by
      have := h m
      unfold LengthMul.conj at this
      have e : (2 : ℝ) • (m - ⟪m, C.one⟫_ℝ • C.one) = 0 := by
        linear_combination (norm := module) -this
      exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left two_ne_zero)
    have e2 : S.G a b v₀ v = ⟪m, C.one⟫_ℝ • S.pr a := by
      refine S.eq_on ha (S.GP ha _ _) (by rw [smul_mul_assoc, aa]) fun y => ?_
      rw [hm]
      conv_lhs => rw [e1]
      rw [map_smul, LinearMap.smul_apply, C.one_mul, LinearMap.smul_apply, (S.mem_Na ha).1 y.2]
      rfl
    refine ⟨_, e2, ?_⟩
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [S.G_adj ha hb uc vc, e2, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, S.adj ha]
  have uc := perp_of ha hb hab hu
  have vc' := perp_of ha hb hab hv'
  have n0 : T.p v₀ a * T.p b v₀ ≠ 0 := mul_ne_zero hva fun k => hvb (T.symm0 k)
  obtain ⟨r, r1, r2⟩ := num u hu
  obtain ⟨s, s1, s2⟩ := num v hv'
  have g1 := S.G_mul ha hb (w := u) (z := v) vc
  have g2 := S.G_mul ha hb (w := v) (z := u) vc
  rw [r2, s1, smul_mul_smul_comm, aa] at g1
  rw [s2, r1, smul_mul_smul_comm, aa, mul_comm s, g1] at g2
  have e := smul_right_injective (Module.End ℝ E) n0 g2
  unfold Pair
  rw [S.C_eq ha hb hab uc hv', S.C_eq ha hb hab vc' hu, mul_comm (T.p a u), e]

include ha hb hab hv h1 h2 in
/-- If round trips can be exchanged, the numbers commute. -/
theorem comm_of_exchange (hva : T.p v₀ a ≠ 0) (hvb : T.p v₀ b ≠ 0)
    (h : ∀ v w, T.p v a + T.p v b = 1 → T.p w a + T.p w b = 1 →
      S.Pair a v₀ v * S.Pair a v₀ w = S.Pair a v₀ w * S.Pair a v₀ v) (m n : S.Na a) :
    C.mul m n = C.mul n m := by
  have vc := perp_of ha hb hab hv
  refine S.from_gens h2 (Pr := fun m => C.mul m n = C.mul n m) ?_ ?_ ?_ ?_ m
  · rw [map_zero, map_zero]; rfl
  · intro m m' e1 e2; rw [map_add, map_add, LinearMap.add_apply, e1, e2]
  · intro r m e1; rw [map_smul, map_smul, LinearMap.smul_apply, e1]
  intro v hv' m hm
  refine S.from_gens h2 (Pr := fun n => C.mul m n = C.mul n m) ?_ ?_ ?_ ?_ n
  · rw [map_zero, map_zero]; rfl
  · intro m' n' e1 e2; rw [map_add, map_add, LinearMap.add_apply, e1, e2]
  · intro r m' e1; rw [map_smul, map_smul, LinearMap.smul_apply, e1]
  intro w hw n hn
  have e := h v w hv' hw
  unfold Pair at e
  rw [S.C_eq ha hb hab vc hv', S.C_eq ha hb hab vc hw] at e
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, S.PG ha, S.GP ha, S.idem ha,
    smul_add] at e
  have e2 : S.G a b v₀ v * S.G a b v₀ w = S.G a b v₀ w * S.G a b v₀ v := by
    linear_combination (norm := module) e
  obtain ⟨m', hm'⟩ := h1 _ (Submodule.subset_span ⟨v, hv', rfl⟩)
  obtain ⟨n', hn'⟩ := h1 _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have k1 : m' = m := Subtype.ext (by rw [← hm, hm', C.mul_one])
  have k2 : n' = n := Subtype.ext (by rw [← hn, hn', C.mul_one])
  rw [k1] at hm'; rw [k2] at hn'
  have k3 := congrArg (fun A : Module.End ℝ E => A (C.one : E)) e2
  simp only [Module.End.mul_apply] at k3
  rw [hn' C.one, hm' C.one, hm', hn', C.mul_one, C.mul_one] at k3
  exact Subtype.ext k3

include ha hb hab hv h1 in
/-- If the numbers commute, and are associative, round trips can be exchanged. -/
theorem exchange_of_comm (hva : T.p v₀ a ≠ 0) (hvb : T.p v₀ b ≠ 0)
    (com : ∀ m n : S.Na a, C.mul m n = C.mul n m)
    (assoc : ∀ m n y : S.Na a, C.mul m (C.mul n y) = C.mul (C.mul m n) y)
    {u v w z : X} (hu : T.p u a + T.p u b = 1) (hv' : T.p v a + T.p v b = 1)
    (hw : T.p w a + T.p w b = 1) (hz : T.p z a + T.p z b = 1) :
    S.Pair a u v * S.Pair a w z = S.Pair a w z * S.Pair a u v := by
  have vc := perp_of ha hb hab hv
  have aa : S.pr a * S.pr a = S.pr a := S.idem ha
  have n0 : T.p v₀ a * T.p b v₀ ≠ 0 := mul_ne_zero hva fun k => hvb (T.symm0 k)
  -- every product is a multiplication
  have key : ∀ u v, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
      ∃ m : S.Na a, ∀ y : S.Na a, S.Pair a u v y = C.mul m y := by
    intro u v hu hv'
    have uc := perp_of ha hb hab hu
    have vc' := perp_of ha hb hab hv'
    obtain ⟨m, hm⟩ := h1 _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    obtain ⟨n, hn⟩ := h1 _ (Submodule.subset_span ⟨v, hv', rfl⟩)
    have hm2 : ∀ y : S.Na a, S.G a b u v₀ y = C.mul (C.conj m) y := by
      intro y
      have e0 : S.G a b u v₀ y ∈ S.Na a := ⟨_, rfl⟩
      have : (⟨S.G a b u v₀ y, e0⟩ : S.Na a) = C.mul (C.conj m) y := by
        refine ext_inner_right ℝ fun x => ?_
        rw [C.adj_left, C.conj_conj]
        show ⟪S.G a b u v₀ y, (x : E)⟫_ℝ = ⟪(y : E), (C.mul m x : S.Na a)⟫_ℝ
        rw [S.G_adj ha hb uc vc, hm]
      exact congrArg Subtype.val this
    have g := S.G_mul ha hb (w := u) (z := v) vc
    refine ⟨(T.p a u * T.p a v) • C.one + (T.p v₀ a * T.p b v₀)⁻¹ • C.mul (C.conj m) n, fun y => ?_⟩
    have g2 : S.G a b u v y = (T.p v₀ a * T.p b v₀)⁻¹ • ((C.mul (C.conj m) (C.mul n y) : S.Na a) : E) := by
      have := congrArg (fun A : Module.End ℝ E => A y) g
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      rw [hn, hm2] at this
      rw [this, smul_smul, inv_mul_cancel₀ n0, one_smul]
    unfold Pair
    rw [S.C_eq ha hb hab uc hv', LinearMap.add_apply, g2, LinearMap.smul_apply, (S.mem_Na ha).1 y.2,
      assoc, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, C.one_mul]
    rfl
  obtain ⟨m, hm⟩ := key u v hu hv'
  obtain ⟨n, hn⟩ := key w z hw hz
  have P1 : ∀ u v, S.Pair a u v * S.pr a = S.Pair a u v := fun u v => by
    unfold Pair; simp only [mul_assoc, aa]
  refine S.eq_on ha (by rw [mul_assoc, P1]) (by rw [mul_assoc, P1]) fun y => ?_
  show S.Pair a u v (S.Pair a w z y) = S.Pair a w z (S.Pair a u v y)
  rw [hn, hm, hm, hn, assoc, assoc, com m n]

end

end ChainLaw.Sys
