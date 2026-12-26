import Shared.Table.Extend
import Shared.Table.Hurwitz
import Shared.Table.Numbers
import Shared.Words.RightMul

/-!
# The changes are a space over the numbers

The third step in the proof of `Answers.from_premise1`.  If the algebra on the changes along `a` is an
associative one, `K`, its multiplications from the right commute with the maps of `N_a`.  So they
extend to all changes (`Shared/Table/Extend.lean`), which become a right vector space over `K`, and the changes along
any state are one ray of it.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E) {a b v₀ : X}

/-- The multiplication of the part along `a` by `z` from the right. -/
def J (a : X) (C : LengthMul (S.Na a)) (z : S.Na a) : Module.End ℝ E :=
  (S.Na a).subtype ∘ₗ (C.mul.flip z) ∘ₗ ((S.pr a).codRestrict (S.Na a) fun x => ⟨x, rfl⟩)

theorem J_apply (C : LengthMul (S.Na a)) (z : S.Na a) (x : E) :
    S.J a C z x = (C.mul ⟨S.pr a x, ⟨x, rfl⟩⟩ z : S.Na a) := rfl

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]

theorem scalars (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    (hv : T.p v₀ a + T.p v₀ b = 1) (hva : T.p v₀ a ≠ 0) (hvb : T.p v₀ b ≠ 0)
    {C : LengthMul (S.Na a)}
    (h1 : ∀ L ∈ S.maps a b v₀, ∃ m : S.Na a, ∀ y : S.Na a, L y = C.mul m y)
    (F : LengthMul.Into (A := K) (· * ·) star 1 C) (sur : Function.Surjective F.f) :
    ∃ R : RightMul K E, (∀ q v, T.p v c = 0 → R.rt q * S.pr v = S.pr v * R.rt q) ∧
      ∀ v, T.p v c = 0 → ∀ ω ω', S.pr v ω = ω → ω ≠ 0 → S.pr v ω' = ω' → ∃ q, ω' = R.rt q ω := by
  have vc := perp_of ha hb hab hv
  have aa : ∀ x, S.pr a (S.pr a x) = S.pr a x := fun x =>
    congrArg (fun A : Module.End ℝ E => A x) (S.idem ha)
  have assoc : ∀ m x y, C.mul m (C.mul x y) = C.mul (C.mul m x) y := by
    intro m x y
    obtain ⟨m, rfl⟩ := sur m
    obtain ⟨x, rfl⟩ := sur x
    obtain ⟨y, rfl⟩ := sur y
    rw [← F.map_mul, ← F.map_mul, ← F.map_mul, ← F.map_mul, mul_assoc]
  have PJ : ∀ z, S.pr a * S.J a C z = S.J a C z := fun z => LinearMap.ext fun x =>
    (S.mem_Na ha).1 (Subtype.property _)
  have JP : ∀ z, S.J a C z * S.pr a = S.J a C z := fun z => LinearMap.ext fun x => by
    show S.J a C z (S.pr a x) = S.J a C z x
    rw [J_apply, J_apply]
    congr 3; exact Subtype.ext (aa x)
  -- the extension of one multiplication
  have ex : ∀ q : K, ∃ I : Module.End ℝ E, (∀ x y, ⟪I x, I y⟫_ℝ = ‖q‖ ^ 2 * ⟪x, y⟫_ℝ) ∧
      (∀ v, T.p v c = 0 → I * S.pr v = S.pr v * I) ∧ I * S.pr a = S.J a C (F.f q) := by
    intro q
    let V : Submodule ℝ (Module.End ℝ E) :=
      { carrier := {A | S.J a C (F.f q) * A = A * S.J a C (F.f q)}
        zero_mem' := by show _ * 0 = 0 * _; rw [mul_zero, zero_mul]
        add_mem' := fun {A B} h1 h2 => by
          show S.J a C (F.f q) * (A + B) = (A + B) * S.J a C (F.f q)
          rw [mul_add, add_mul, show S.J a C (F.f q) * A = A * S.J a C (F.f q) from h1,
            show S.J a C (F.f q) * B = B * S.J a C (F.f q) from h2]
        smul_mem' := fun r A h1 => by
          show S.J a C (F.f q) * (r • A) = (r • A) * S.J a C (F.f q)
          rw [mul_smul_comm, smul_mul_assoc,
            show S.J a C (F.f q) * A = A * S.J a C (F.f q) from h1] }
    have VP : S.pr a ∈ V := show _ * S.pr a = S.pr a * _ by rw [JP, PJ]
    have Vmul : ∀ {A B}, A ∈ V → B ∈ V → A * B ∈ V := by
      intro A B h1 h2
      show S.J a C (F.f q) * (A * B) = (A * B) * S.J a C (F.f q)
      rw [← mul_assoc, show S.J a C (F.f q) * A = A * S.J a C (F.f q) from h1, mul_assoc,
        show S.J a C (F.f q) * B = B * S.J a C (F.f q) from h2, mul_assoc]
    have VL : ∀ L ∈ S.maps a b v₀, L ∈ V := by
      intro L hL
      obtain ⟨m, hm⟩ := h1 L hL
      obtain ⟨PL, LP⟩ := S.maps_P ha hL
      show S.J a C (F.f q) * L = L * S.J a C (F.f q)
      ext x
      show S.J a C (F.f q) (L x) = L (S.J a C (F.f q) x)
      have e1 : L x = (C.mul m ⟨S.pr a x, ⟨x, rfl⟩⟩ : S.Na a) := by
        rw [← hm]; exact (congrArg (fun A : Module.End ℝ E => A x) LP).symm
      have e2 : (⟨S.pr a (L x), ⟨L x, rfl⟩⟩ : S.Na a) = C.mul m ⟨S.pr a x, ⟨x, rfl⟩⟩ := by
        refine Subtype.ext ?_
        rw [← e1]; exact congrArg (fun A : Module.End ℝ E => A x) PL
      rw [J_apply, e2, ← assoc, J_apply, hm]
    have num : ∀ u v, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
        S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V := by
      intro u v hu hv'
      have uc := perp_of ha hb hab hu
      obtain ⟨r, hr⟩ := S.G_symm ha hb hab hu hv
      have g1 : S.G a b v₀ v ∈ V := VL _ (Submodule.subset_span ⟨v, hv', rfl⟩)
      have g2 : S.G a b u v₀ ∈ V := by
        have : S.G a b u v₀ = r • S.pr a - S.G a b v₀ u := by rw [← hr]; abel
        rw [this]
        exact V.sub_mem (V.smul_mem _ VP) (VL _ (Submodule.subset_span ⟨u, hu, rfl⟩))
      have g3 := S.G_mul ha hb (w := u) (z := v) vc
      have n0 : T.p v₀ a * T.p b v₀ ≠ 0 := mul_ne_zero hva fun k => hvb (T.symm0 k)
      have g4 : S.G a b u v = (T.p v₀ a * T.p b v₀)⁻¹ • (S.G a b u v₀ * S.G a b v₀ v) := by
        rw [g3, smul_smul, inv_mul_cancel₀ n0, one_smul]
      rw [S.C_eq ha hb hab uc hv', g4]
      exact V.add_mem (V.smul_mem _ VP) (V.smul_mem _ (Vmul g2 g1))
    refine S.extend ha (PJ _) (JP _) (fun x y => ?_) (fun u v hu hv => S.all_in ha hb hab VP num u v hu hv)
    rw [J_apply, J_apply, ← Submodule.coe_inner, C.inner_right, F.f.norm_map]; rfl
  choose I iso com IP using ex
  have uniq : ∀ {A B : Module.End ℝ E}, (∀ v, T.p v c = 0 → A * S.pr v = S.pr v * A) →
      (∀ v, T.p v c = 0 → B * S.pr v = S.pr v * B) → A * S.pr a = B * S.pr a → A = B :=
    fun h1 h2 h => S.unique ha h1 h2 h
  have onA : ∀ q (x : S.Na a), I q x = (C.mul x (F.f q) : S.Na a) := by
    intro q x
    have := congrArg (fun A : Module.End ℝ E => A x.1) (IP q)
    simp only [Module.End.mul_apply, (S.mem_Na ha).1 x.2] at this
    rw [this, J_apply]
    congr 3; exact Subtype.ext ((S.mem_Na ha).1 x.2)
  let R : RightMul K E :=
    { rt :=
        { toFun := I
          map_add' := fun p q => uniq (com _)
            (fun v hv => by rw [add_mul, mul_add, com p v hv, com q v hv]) (by
              rw [add_mul, IP, IP, IP]
              ext x
              show ((C.mul _ (F.f (p + q)) : S.Na a) : E) = (C.mul _ (F.f p) : S.Na a) + (C.mul _ (F.f q) : S.Na a)
              rw [map_add, map_add]; rfl)
          map_smul' := fun r q => uniq (com _)
            (fun v hv => by
              show (r • I q) * _ = _ * (r • I q)
              rw [smul_mul_assoc, mul_smul_comm, com q v hv]) (by
              show _ = (r • I q) * _
              rw [smul_mul_assoc, IP, IP]
              ext x
              show ((C.mul _ (F.f (r • q)) : S.Na a) : E) = r • ((C.mul _ (F.f q) : S.Na a) : E)
              rw [map_smul, map_smul]; rfl) }
      one := fun v => by
        have : I 1 = 1 := uniq (com _) (fun v _ => by rw [one_mul, mul_one]) (by
          rw [IP, one_mul]
          ext x
          show ((C.mul _ (F.f 1) : S.Na a) : E) = _
          rw [F.map_one, C.mul_one]; rfl)
        show I 1 v = v
        rw [this]; rfl
      mul := fun p q v => by
        have : I (p * q) = I q * I p := uniq (com _)
          (fun v hv => by rw [mul_assoc, com p v hv, ← mul_assoc, com q v hv, mul_assoc]) (by
            rw [IP, mul_assoc, IP]
            ext x
            show ((C.mul _ (F.f (p * q)) : S.Na a) : E) = I q ((C.mul _ (F.f p) : S.Na a) : E)
            rw [onA, F.map_mul, assoc])
        show I (p * q) v = I q (I p v)
        rw [this]; rfl
      norm := fun q v => by
        have h := iso q v v
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow, mul_comm] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h }
  refine ⟨R, com, S.spread ha (Pr := fun v => ∀ ω ω', S.pr v ω = ω → ω ≠ 0 → S.pr v ω' = ω' →
    ∃ q, ω' = R.rt q ω) ?_ ?_⟩
  · intro ω ω' h1 h0 h2
    obtain ⟨p, hp⟩ := sur ⟨ω, (S.mem_Na ha).2 h1⟩
    obtain ⟨p', hp'⟩ := sur ⟨ω', (S.mem_Na ha).2 h2⟩
    have p0 : p ≠ 0 := by
      rintro rfl
      rw [map_zero] at hp
      exact h0 (congrArg Subtype.val hp).symm
    refine ⟨p⁻¹ * p', ?_⟩
    show ω' = I (p⁻¹ * p') (⟨ω, (S.mem_Na ha).2 h1⟩ : S.Na a)
    rw [onA, ← hp, ← F.map_mul, mul_inv_cancel_left₀ p0, hp']
  · intro v w hv hw hwv h ω ω' h1 h0 h2
    have e : ∀ z, S.pr w z = z → S.pr w (S.pr v z) = T.p w v • z := by
      intro z hz
      have := congrArg (fun A : Module.End ℝ E => A z) (S.pr_mul hw hv)
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hz] at this
      exact this
    have fixv : ∀ z, S.pr v (S.pr v z) = S.pr v z := fun z =>
      congrArg (fun A : Module.End ℝ E => A z) (S.idem hv)
    have n0 : S.pr v ω ≠ 0 := by
      intro k
      have := e ω h1
      rw [k, map_zero] at this
      exact (smul_ne_zero hwv h0) this.symm
    obtain ⟨q, hq⟩ := h _ _ (fixv ω) n0 (fixv ω')
    refine ⟨q, smul_right_injective E hwv ?_⟩
    show T.p w v • ω' = T.p w v • I q ω
    have c1 : I q (S.pr w (S.pr v ω)) = S.pr w (I q (S.pr v ω)) :=
      congrArg (fun A : Module.End ℝ E => A (S.pr v ω)) (com q w hw)
    rw [← e ω' h2, hq, ← map_smul, ← e ω h1, c1]; rfl

end ChainLaw.Sys
