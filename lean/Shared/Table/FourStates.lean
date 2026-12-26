import Shared.Table.Extend
import Shared.Table.Numbers
import Shared.Table.Planes

/-!
# If four states exclude one another, the numbers are associative

The second step in the proof of `Answers.from_premise1`.  To go from `a` to `b` by way of a state of
their line, and from `b` to `d` in the same way, is, up to a number, to go from `a` to `d` by way of
a state of their line (`through`).  With a fourth state `d` the way from `a` to `b`, back to `a` and
again to `b` can be made such a way from `a` to `b` (`thrice`).  So the maps of `N_a` are closed
under products, and its algebra is associative.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E)

/-- `A` is, up to a number, the way from `a` to `b` by a state of their line. -/
def Way (a b : X) (A : Module.End ℝ E) : Prop :=
  ∃ v, T.p v a + T.p v b = 1 ∧ ∃ μ : ℝ, A = μ • (S.pr b * (S.pr v * S.pr a))

variable {a b d : X}

theorem Way.smul {A : Module.End ℝ E} (h : S.Way a b A) (r : ℝ) : S.Way a b (r • A) := by
  obtain ⟨v, hv, μ, rfl⟩ := h
  exact ⟨v, hv, r * μ, by rw [smul_smul]⟩

/-- **Two ways are one.** -/
theorem through (ha : T.p a c = 0) (hb : T.p b c = 0) (hd : T.p d c = 0) (hab : T.p a b = 0)
    (had : T.p a d = 0) (hbd : T.p b d = 0) {A B : Module.End ℝ E} (hA : S.Way a b A)
    (hB : S.Way b d B) : S.Way a d (B * A) := by
  obtain ⟨v, hv, μ, rfl⟩ := hA
  obtain ⟨h, hh, ν, rfl⟩ := hB
  have hba := T.symm0 hab
  have vc := perp_of ha hb hab hv
  have hc := perp_of hb hd hbd hh
  have aon : T.p a a + T.p a d = 1 := by rw [T.self, had, add_zero]
  have don : T.p d a + T.p d d = 1 := by rw [T.self, T.symm0 had, zero_add]
  have fold : (ν • (S.pr d * (S.pr h * S.pr b))) * (μ • (S.pr b * (S.pr v * S.pr a))) =
      (μ * ν) • (S.pr d * (S.pr h * (S.pr b * (S.pr v * S.pr a)))) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, S.idem' hb]
  rw [fold]
  refine Way.smul S ?_ _
  by_cases vb : T.p v b = 0
  · refine ⟨a, aon, 0, ?_⟩
    rw [← mul_assoc (S.pr b), S.nul hb vc vb]; simp
  by_cases h0 : T.p h b = 0
  · refine ⟨a, aon, 0, ?_⟩
    rw [← mul_assoc (S.pr h), S.nul hc hb (T.symm0 h0)]; simp
  have H : T.Tri b a d := ⟨hba, hbd, had⟩
  obtain ⟨z, z3, zb, zd, za, z1, z2⟩ := H.join (by linarith : T.p v b + T.p v a = 1) vb hh h0
  have zc : T.p z c = 0 :=
    T.symm0 ((H.on3_iff z).1 z3 c (T.symm0 hb) (T.symm0 ha) (T.symm0 hd))
  have vd : T.p v d = 0 := by rw [← z1]; exact T.lv_perp zd
  have ha0 : T.p h a = 0 := by rw [← z2]; exact T.lv_perp za
  have zv : T.p z v = 1 - T.p z d := by rw [← z1]; exact T.p_lv zd
  have zh : T.p z h = 1 - T.p z a := by rw [← z2]; exact T.p_lv za
  have zv0 : T.p v z ≠ 0 := fun k => by
    have := T.symm0 k; have := T.lt_one zd; linarith
  have zh0 : T.p h z ≠ 0 := fun k => by
    have := T.symm0 k; have := T.lt_one za; linarith
  have on1 : T.p z v + T.p z d = 1 := by linarith
  have on2 : T.p z h + T.p z a = 1 := by linarith
  have db := S.nul hd hb hbd
  have bd := S.nul hb hd (T.symm0 hbd)
  have da := S.nul hd ha had
  have ab := S.nul ha hb hba
  have e1 : S.pr b * S.pr z = S.pr b * (S.pr v * S.pr z) := by
    conv_lhs => rw [← S.line' vc hd vd on1]
    rw [mul_add, ← mul_assoc (S.pr b) (S.pr d), bd, zero_mul, add_zero]
  have e2 : S.pr z * S.pr a = S.pr z * (S.pr v * S.pr a) := by
    conv_lhs => rw [← S.line vc hd vd on1]
    rw [add_mul, mul_assoc, mul_assoc, da, mul_zero, add_zero]
  have e3 : S.pr d * S.pr z = S.pr d * (S.pr h * S.pr z) := by
    conv_lhs => rw [← S.line' hc ha ha0 on2]
    rw [mul_add, ← mul_assoc (S.pr d) (S.pr a), da, zero_mul, add_zero]
  have e4 : S.pr z * S.pr b = S.pr z * (S.pr h * S.pr b) := by
    conv_lhs => rw [← S.line hc ha ha0 on2]
    rw [add_mul, mul_assoc, mul_assoc, ab, mul_zero, add_zero]
  have e5 : S.pr b * (S.pr z * S.pr a) = T.p v z • (S.pr b * (S.pr v * S.pr a)) := by
    rw [e2, ← mul_assoc, e1]
    simp only [mul_assoc]
    rw [S.sand vc zc, mul_smul_comm]
  have e6 : S.pr d * (S.pr z * S.pr b) = T.p h z • (S.pr d * (S.pr h * S.pr b)) := by
    rw [e4, ← mul_assoc, e3]
    simp only [mul_assoc]
    rw [S.sand hc zc, mul_smul_comm]
  have e7 : (T.p v z * T.p h z) • (S.pr d * (S.pr h * (S.pr b * (S.pr v * S.pr a)))) =
      T.p z b • (S.pr d * (S.pr z * S.pr a)) := by
    calc _ = (T.p h z • (S.pr d * (S.pr h * S.pr b))) *
          (T.p v z • (S.pr b * (S.pr v * S.pr a))) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, S.idem' hb]
      _ = (S.pr d * (S.pr z * S.pr b)) * (S.pr b * (S.pr z * S.pr a)) := by rw [e5, e6]
      _ = _ := by
            simp only [mul_assoc, S.idem' hb]
            rw [S.sand zc hb, mul_smul_comm]
  obtain ⟨v', hv', κ, k, _⟩ := S.reduce ha hd had zc
  rw [k d don] at e7
  have n0 := mul_ne_zero zv0 zh0
  refine ⟨v', hv', (T.p v z * T.p h z)⁻¹ * (T.p z b * κ), ?_⟩
  rw [mul_smul, mul_smul, ← e7, smul_smul, inv_mul_cancel₀ n0, one_smul]

/-- With a fourth state the way from `a` to `b`, back and again to `b` is one way from `a` to `b`. -/
theorem thrice (ha : T.p a c = 0) (hb : T.p b c = 0) (hd : T.p d c = 0) (hab : T.p a b = 0)
    (had : T.p a d = 0) (hbd : T.p b d = 0) {A B C : Module.End ℝ E} (hA : S.Way a b A)
    (hB : S.Way b a B) (hC : S.Way a b C) : S.Way a b (C * (B * A)) := by
  have hba := T.symm0 hab
  have hda := T.symm0 had
  have hdb := T.symm0 hbd
  obtain ⟨h, hh, hhb, hhd⟩ := T.third hbd
  have hc := perp_of hb hd hbd hh
  -- from `b` to `d` and back
  let D := S.pr d * (S.pr h * S.pr b)
  let D' := S.pr b * (S.pr h * S.pr d)
  have wD : S.Way b d D := ⟨h, hh, 1, by rw [one_smul]⟩
  have wD' : S.Way d b D' := ⟨h, by linarith, 1, by rw [one_smul]⟩
  have DD : D' * D = (T.p h d * T.p b h) • S.pr b := by
    simp only [D, D', mul_assoc, S.idem' hd, S.sand hc hd, S.pr_mul hb hc, mul_smul_comm, smul_smul]
  have n0 : T.p h d * T.p b h ≠ 0 := mul_ne_zero hhd fun k => hhb (T.symm0 k)
  have Ab : S.pr b * A = A := by
    obtain ⟨v, _, μ, rfl⟩ := hA
    rw [mul_smul_comm, S.idem' hb]
  have key : C * (B * A) = (T.p h d * T.p b h)⁻¹ • ((C * (B * D')) * (D * A)) := by
    have : (C * (B * D')) * (D * A) = (T.p h d * T.p b h) • (C * (B * A)) := by
      calc _ = C * (B * ((D' * D) * A)) := by simp only [mul_assoc]
        _ = _ := by rw [DD, smul_mul_assoc, Ab, mul_smul_comm, mul_smul_comm]
    rw [this, smul_smul, inv_mul_cancel₀ n0, one_smul]
  rw [key]
  have w1 : S.Way a d (D * A) := S.through ha hb hd hab had hbd hA wD
  have w2 : S.Way d a (B * D') := S.through hd hb ha hdb hda hba wD' hB
  have w3 : S.Way d b (C * (B * D')) := S.through hd ha hb hda hdb hab w2 hC
  exact Way.smul S (S.through ha hd hb had hab hdb w1 w3) _

variable {v₀ : X}

/-- So the maps by way of `v₀` and `b` are closed under products. -/
theorem maps_mul (ha : T.p a c = 0) (hb : T.p b c = 0) (hd : T.p d c = 0) (hab : T.p a b = 0)
    (had : T.p a d = 0) (hbd : T.p b d = 0) (hv : T.p v₀ a + T.p v₀ b = 1)
    {L M : Module.End ℝ E} (hL : L ∈ S.maps a b v₀) (hM : M ∈ S.maps a b v₀) :
    L * M ∈ S.maps a b v₀ := by
  refine Submodule.span_induction (p := fun L _ => L * M ∈ S.maps a b v₀) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction (p := fun M _ => S.G a b v₀ u * M ∈ S.maps a b v₀)
      ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv', μ, e⟩ := S.thrice ha hb hd hab had hbd
        (A := S.pr b * (S.pr w * S.pr a)) (B := S.pr a * (S.pr v₀ * S.pr b))
        (C := S.pr b * (S.pr u * S.pr a)) ⟨w, hw, 1, by rw [one_smul]⟩
        ⟨v₀, by linarith, 1, by rw [one_smul]⟩ ⟨u, hu, 1, by rw [one_smul]⟩
      have : S.G a b v₀ u * S.G a b v₀ w = μ • S.G a b v₀ v := by
        have e' : S.G a b v₀ u * S.G a b v₀ w = S.pr a * (S.pr v₀ *
            ((S.pr b * (S.pr u * S.pr a)) * ((S.pr a * (S.pr v₀ * S.pr b)) *
              (S.pr b * (S.pr w * S.pr a))))) := by
          unfold G; simp only [mul_assoc, S.idem' hb]
        rw [e', e]; unfold G; simp only [mul_smul_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv', rfl⟩)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro A B _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r A _ h1; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro A B _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r A _ h1; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1

/-- **If four states exclude one another, the algebra is associative.** -/
theorem assoc (ha : T.p a c = 0) (hb : T.p b c = 0) (hd : T.p d c = 0) (hab : T.p a b = 0)
    (had : T.p a d = 0) (hbd : T.p b d = 0) (hv : T.p v₀ a + T.p v₀ b = 1)
    {C : LengthMul (S.Na a)}
    (h1 : ∀ L ∈ S.maps a b v₀, ∃ m : S.Na a, ∀ y : S.Na a, L y = C.mul m y)
    (h2 : ∀ m : S.Na a, ∃ L ∈ S.maps a b v₀, ∀ y : S.Na a, L y = C.mul m y) (m n y : S.Na a) :
    C.mul m (C.mul n y) = C.mul (C.mul m n) y := by
  obtain ⟨L, hL, eL⟩ := h2 m
  obtain ⟨M, hM, eM⟩ := h2 n
  obtain ⟨k, ek⟩ := h1 _ (S.maps_mul ha hb hd hab had hbd hv hL hM)
  have all : ∀ y : S.Na a, C.mul m (C.mul n y) = C.mul k y := by
    intro y
    refine Subtype.ext ?_
    rw [← ek y, ← eL (C.mul n y), ← eM y]; rfl
  have hk := all C.one
  rw [C.mul_one, C.mul_one] at hk
  rw [all, hk]

end ChainLaw.Sys
