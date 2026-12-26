import Geometry.Proofs.Planes.FrameUnique
import Geometry.Proofs.Planes.JTransition
import Geometry.Proofs.Spaces.Diag
import Geometry.Proofs.Spaces.Ratio

/-!
# Every transition probability on an octonion plane of Hermitian type is `φ(tr(x ∘ P))`

`Geometry.octonion_weight_only`.  For `a, b ≠ 0` in `C` the points with the coordinates `(r, a s, b t)`,
`r, s, t` in `F`, form a subplane that is the plane of `F³` with the form `γ₁ r² + γ₂ n(a) s² + γ₃ n(b) t²`.
`Geometry.spaces` gives an embedding of `F` in `ℝ` for each of these subplanes, all these embeddings are the
same, and a transition probability is determined by its values from the frame, which all the subplanes
contain.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v

namespace ChainLaw

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

/-- two homomorphisms of a field into `ℝ` that agree on the multiples of one element by squares are equal -/
theorem hom_eq_of_squares {φ ψ : F →+* ℝ} {s : F} (hs : s ≠ 0) (h2 : (2 : F) ≠ 0) (h : ∀ t : F, φ (s * t ^ 2) = ψ (s * t ^ 2)) : φ = ψ := by
  have h1 := h 1
  rw [one_pow, mul_one] at h1
  have s0 : ψ s ≠ 0 := (map_ne_zero ψ).2 hs
  have sq : ∀ t : F, φ (t ^ 2) = ψ (t ^ 2) := fun t => by
    have := h t
    rw [map_mul, map_mul, h1] at this
    exact mul_left_cancel₀ s0 this
  refine RingHom.ext fun t => ?_
  have a := sq (t + 1)
  have b := sq t
  rw [show (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 by ring, map_add, map_add, map_add, map_add, b, map_one, map_one, map_mul, map_mul, map_ofNat, map_ofNat] at a
  linarith

namespace JData

variable (J : JData F C)

section sub

variable {a b : C} (ha : a ≠ 0) (hb : b ≠ 0)

/-- the coefficients `γ₁`, `γ₂ n(a)`, `γ₃ n(b)` -/
def dd (a b : C) (i : Fin 3) : F := J.g i * J.n (J.vec (.aff a b) i)

include ha hb in
theorem vec_ne (i : Fin 3) : J.vec (.aff a b) i ≠ 0 := by
  fin_cases i
  · show (1 : F) • J.one ≠ 0; rw [one_smul]; exact J.one_ne
  · exact ha
  · exact hb

include ha hb in
theorem dd_aniso (v : Fin 3 → F) (h : ∑ i, J.dd a b i * (v i * v i) = 0) : v = 0 := by
  have := J.form (fun i => v i • J.vec (.aff a b) i) (by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    show J.g i * J.n (v i • J.vec (.aff a b) i) = J.g i * J.n _ * (v i * v i)
    rw [J.n_smul]; ring)
  funext i
  exact (smul_eq_zero.1 (congrFun this i)).resolve_right (J.vec_ne ha hb i)

variable [StarRing F] [TrivialStar F]

/-- the Hermitian space `F³` with the form `γ₁ r² + γ₂ n(a) s² + γ₃ n(b) t²` -/
def H3 : Herm F (Fin 3 → F) := Herm.diag (J.dd a b) (J.dd_aniso ha hb)

theorem H3_q (v : Fin 3 → F) : (J.H3 ha hb).q v = ∑ i, J.dd a b i * (v i * v i) := rfl

/-- the matrix of the point with the coordinates `v₀`, `v₁ a`, `v₂ b` -/
def smat (v : Fin 3 → F) (i j : Fin 3) : C :=
  (J.g j * (v i * v j) * ((J.H3 ha hb).q v)⁻¹) • J.mul (J.vec (.aff a b) i) (J.conj (J.vec (.aff a b) j))

theorem smat_idem {v : Fin 3 → F} (hv : v ≠ 0) : J.jordan (J.smat ha hb v) (J.smat ha hb v) = J.smat ha hb v := by
  have q := (J.H3 ha hb).q_ne hv
  funext i j
  rw [jordan_self]
  have e : ∀ k, J.mul (J.smat ha hb v i k) (J.smat ha hb v k j) = (J.dd a b k * (v k * v k)) •
      ((((J.H3 ha hb).q v)⁻¹ * (J.g j * (v i * v j) * ((J.H3 ha hb).q v)⁻¹)) • J.mul (J.vec (.aff a b) i) (J.conj (J.vec (.aff a b) j))) := by
    intro k
    unfold smat
    rw [J.smul_mul, J.mul_smul, J.middle, smul_smul, smul_smul, smul_smul]
    congr 1; unfold dd; ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ← J.H3_q ha hb, smul_smul, ← mul_assoc, mul_inv_cancel₀ q, one_mul]
  rfl

theorem smat_herm (v : Fin 3 → F) (i j : Fin 3) : J.smat ha hb v i j = (J.g j / J.g i) • J.conj (J.smat ha hb v j i) := by
  have := J.g_ne i
  unfold smat
  rw [J.conj_smul, J.conj_mul, J.conj_conj, smul_smul]
  congr 1
  field_simp

theorem smat_tr {v : Fin 3 → F} (hv : v ≠ 0) : J.tr (J.smat ha hb v) = 1 := by
  have q := (J.H3 ha hb).q_ne hv
  unfold tr
  have e : ∀ i, J.smat ha hb v i i = (J.dd a b i * (v i * v i)) • ((J.H3 ha hb).q v)⁻¹ • J.one := fun i => by
    unfold smat; rw [J.mul_conj_self, smul_smul, smul_smul]; congr 1; unfold dd; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul, ← J.H3_q ha hb, smul_smul, mul_inv_cancel₀ q, one_smul, J.one_one]

/-- the trace form on the subplane is the squared cosine of `F³` -/
theorem tr_smat {v w : Fin 3 → F} (hv : v ≠ 0) (hw : w ≠ 0) : J.tr (J.jordan (J.smat ha hb v) (J.smat ha hb w)) =
    (J.H3 ha hb).ratio (line F v hv) (line F w hw).1 := by
  rw [Herm.ratio_line, tr_jordan]
  have e : ∀ i k, J.B (J.mul (J.smat ha hb v i k) (J.smat ha hb w k i)) J.one =
      (((J.H3 ha hb).q v)⁻¹ * ((J.H3 ha hb).q w)⁻¹) * ((J.dd a b i * (w i * v i)) * (J.dd a b k * (w k * v k))) := by
    intro i k
    unfold smat
    rw [J.smul_mul, J.mul_smul, J.B_smul, J.B_smul, J.adj_right, J.one_mul, J.conj_mul, J.conj_conj]
    have : J.B (J.mul (J.vec (.aff a b) i) (J.conj (J.vec (.aff a b) k))) (J.mul (J.vec (.aff a b) i) (J.conj (J.vec (.aff a b) k))) =
        J.n (J.vec (.aff a b) i) * J.n (J.vec (.aff a b) k) := by
      rw [← J.n_conj (J.vec (.aff a b) k)]; exact J.n_mul _ _
    rw [this]; unfold dd; ring
  simp only [e, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have f : (J.H3 ha hb).form w v = ∑ i, J.dd a b i * (w i * v i) := rfl
  rw [f, div_eq_mul_inv, mul_inv]; ring

/-- the subplane, on the points -/
def sub (x : Point (Submodule Fᵐᵒᵖ (Fin 3 → F))) : Point (JIdem J) :=
  ⟨⟨⟨J.smat ha hb (exists_line x).choose, J.smat_herm ha hb _⟩, J.smat_idem ha hb (exists_line x).choose_spec.choose⟩,
    (JIdem.isAtom_iff_tr _).2 (J.smat_tr ha hb (exists_line x).choose_spec.choose)⟩

theorem sub_val {v : Fin 3 → F} (hv : v ≠ 0) : (J.sub ha hb (line F v hv)).1.x = J.smat ha hb v := by
  have hw := (exists_line (line F v hv)).choose_spec.choose
  have e := (exists_line (line F v hv)).choose_spec.choose_spec
  show J.smat ha hb (exists_line (line F v hv)).choose = _
  obtain ⟨c, hc, h⟩ := line_eq hw hv e.symm
  rw [h]
  have q := (J.H3 ha hb).q_ne hv
  funext i j
  unfold smat
  congr 1
  rw [Herm.q_smul, star_trivial]
  show J.g j * (v i * c * (v j * c)) * (c * (J.H3 ha hb).q v * c)⁻¹ = _
  field_simp

theorem sub_tr (x y : Point (Submodule Fᵐᵒᵖ (Fin 3 → F))) : J.tr (J.jordan (J.sub ha hb x).1.x (J.sub ha hb y).1.x) = (J.H3 ha hb).ratio x y.1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line y
  rw [sub_val, sub_val, tr_smat]

/-- **On each of these subplanes a transition probability is `φ(tr(x ∘ y))` for some `φ`.** -/
theorem exists_hom {p : Point (JIdem J) → JIdem J → ℝ} (hp : (JIdem.ortho J).IsTransition p) :
    ∃ φ : F →+* ℝ, (∀ v w, v ≠ 0 → w ≠ 0 → 0 < φ (((J.H3 ha hb).q w)⁻¹ * (J.H3 ha hb).q v)) ∧
      ∀ x y, p (J.sub ha hb x) (J.sub ha hb y).1 = φ ((J.H3 ha hb).ratio x y.1) := by
  have dim : Module.finrank Fᵐᵒᵖ (Fin 3 → F) = 3 := Herm.diag_dim 3
  have h3 : (J.H3 ha hb).ortho.IsPlane := Herm.isPlane (H := J.H3 ha hb) dim
  have hJ : (JIdem.ortho J).IsPlane := JIdem.isPlane J
  have orth : ∀ x y : Point (Submodule Fᵐᵒᵖ (Fin 3 → F)), x.1 ≤ (J.H3 ha hb).ortho.perp y.1 ↔
      (J.sub ha hb x).1 ≤ (JIdem.ortho J).perp (J.sub ha hb y).1 := by
    intro x y
    rw [← Herm.ratio_zero_iff, ← sub_tr]
    obtain ⟨u, hu⟩ := (JIdem.ptEquiv J).surjective (J.sub ha hb x)
    obtain ⟨v, hv⟩ := (JIdem.ptEquiv J).surjective (J.sub ha hb y)
    rw [← hu, ← hv]
    show _ ↔ J.jordan (J.mat u) (J.id3 - J.mat v) = J.mat u
    rw [J.jordan_sub, J.jordan_id, sub_eq_self, J.jordan_orth_iff, ← J.tr_zero_iff]; exact Iff.rfl
  have inj : Function.Injective (J.sub ha hb) := by
    intro x y e
    have h1 := J.sub_tr ha hb x y
    rw [e] at h1
    have h2 := J.sub_tr ha hb y y
    rw [Herm.ratio_top (H := J.H3 ha hb) y le_rfl] at h2
    rw [h2] at h1
    have h3 := Herm.ratio_add (H := J.H3 ha hb) x y.1
    rw [← h1, add_eq_left] at h3
    rw [Herm.ratio_zero_iff, Ortho.invol] at h3
    exact point_le h3
  have e := h3.ext_emb hJ inj orth
  have t := e.restrict h3 hJ hp
  obtain ⟨φ, h1, h2⟩ := Herm.transition_ratio (H := J.H3 ha hb) (by rw [dim]) t
  refine ⟨φ, h1, fun x y => ?_⟩
  rw [← h2]
  have ex : ∀ x : Point (Submodule Fᵐᵒᵖ (Fin 3 → F)), Ortho.IsPlane.ext (J.H3 ha hb).ortho (JIdem.ortho J) (J.sub ha hb) x.1 = (J.sub ha hb x).1 :=
    Ortho.IsPlane.ext_pt
  show _ = p ⟨_, _⟩ _
  rw [ex y]
  congr 1
  exact Subtype.ext (ex x).symm

end sub

/-! ### The points of a subplane -/

/-- a point is in the subplane if its matrix has the right form -/
theorem sub_eq [StarRing F] [TrivialStar F] {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) {v : Fin 3 → F} (hv : v ≠ 0) {x : JPt C} {l : F} (hl : l ≠ 0)
    (h : ∀ i j, J.mul (J.vec x i) (J.conj (J.vec x j)) = (l * (v i * v j)) • J.mul (J.vec (.aff a b) i) (J.conj (J.vec (.aff a b) j))) :
    J.sub ha hb (line F v hv) = JIdem.ptEquiv J x := by
  refine Subtype.ext (JIdem.ext' ?_)
  rw [sub_val]
  show _ = J.mat x
  have n : ∀ i, J.n (J.vec x i) = l * (v i * v i) * J.n (J.vec (.aff a b) i) := by
    intro i
    have := h i i
    rw [J.mul_conj_self, J.mul_conj_self, smul_smul] at this
    exact J.smul_one_inj this
  have q : J.q x = l * (J.H3 ha hb).q v := by
    rw [J.q_sum, H3_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [n]; unfold dd; ring
  have q0 := (J.H3 ha hb).q_ne hv
  funext i j
  unfold smat mat
  rw [h, q, smul_smul]
  congr 1
  field_simp

/-- **Existence.** -/
theorem exists_admissible [Module.Finite F C] {p : Point (JIdem J) → JIdem J → ℝ} (hp : (JIdem.ortho J).IsTransition p) :
    ∃ φ : F →+* ℝ, J.Admissible φ ∧ p = J.pPhi φ := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  have o : J.one ≠ 0 := J.one_ne
  have g0 := J.g_ne 0
  have g1 := J.g_ne 1
  have g2 := J.g_ne 2
  -- a homomorphism for each subplane
  have ex : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), ∃ φ : F →+* ℝ, (∀ v w, v ≠ 0 → w ≠ 0 → 0 < φ (((J.H3 ha hb).q w)⁻¹ * (J.H3 ha hb).q v)) ∧
      ∀ {x y : JPt C}, (∃ u, J.sub ha hb u = JIdem.ptEquiv J x) → (∃ u, J.sub ha hb u = JIdem.ptEquiv J y) →
        p (JIdem.ptEquiv J x) (JIdem.ptEquiv J y).1 = φ (J.tr (J.jordan (J.mat x) (J.mat y))) := by
    intro a b ha hb
    obtain ⟨φ, h1, h2⟩ := J.exists_hom ha hb hp
    refine ⟨φ, h1, ?_⟩
    rintro x y ⟨u, hu⟩ ⟨u', hu'⟩
    rw [← hu, ← hu', h2, ← sub_tr, hu, hu']; rfl
  -- the frame is in every subplane
  have single : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → F) ≠ 0 := fun i k => by
    have := congrFun k i; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  have f0 : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), ∃ u, J.sub ha hb u = JIdem.ptEquiv J (.aff 0 0) := fun {a b} ha hb =>
    ⟨_, J.sub_eq ha hb (single 0) one_ne_zero fun i j => by
      fin_cases i <;> fin_cases j <;> simp [vec, JData.a, JData.b, J.conj_zero, J.mul_zero, J.zero_mul, r]⟩
  have f1 : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), ∃ u, J.sub ha hb u = JIdem.ptEquiv J (.mid 0) := fun {a b} ha hb =>
    ⟨_, J.sub_eq ha hb (single 1) (inv_ne_zero (J.n_ne ha)) fun i j => by
      have := J.n_ne ha
      fin_cases i <;> fin_cases j <;> simp [vec, JData.a, JData.b, J.conj_zero, J.mul_zero, J.zero_mul, r, J.mul_conj_self, J.n_one, smul_smul, this]⟩
  have f2 : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), ∃ u, J.sub ha hb u = JIdem.ptEquiv J .tip := fun {a b} ha hb =>
    ⟨_, J.sub_eq ha hb (single 2) (inv_ne_zero (J.n_ne hb)) fun i j => by
      have := J.n_ne hb
      fin_cases i <;> fin_cases j <;> simp [vec, JData.a, JData.b, J.conj_zero, J.mul_zero, J.zero_mul, r, J.mul_conj_self, J.n_one, smul_smul, this]⟩
  -- the points `(1, a s, b t)`
  have pt : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) (s t : F), ∃ u, J.sub ha hb u = JIdem.ptEquiv J (.aff (s • a) (t • b)) := fun {a b} ha hb s t =>
    ⟨_, J.sub_eq ha hb (v := ![1, s, t]) (fun k => one_ne_zero (congrFun k 0)) one_ne_zero fun i j => by
      have e : ∀ i, J.vec (.aff (s • a) (t • b)) i = (![1, s, t] : Fin 3 → F) i • J.vec (.aff a b) i := fun i => by
        fin_cases i
        · show (1 : F) • J.one = (1 : F) • (1 : F) • J.one; rw [one_smul, one_smul]
        · rfl
        · rfl
      rw [e, e, J.conj_smul, J.smul_mul, J.mul_smul, smul_smul, one_mul]⟩
  -- the value from two points of the frame
  have val1 : ∀ c : C, J.tr (J.jordan (J.mat (.aff 0 0)) (J.mat (.aff c 0))) = J.g 0 / (J.g 0 + J.g 1 * J.n c) := by
    intro c
    have q1 : J.q (.aff 0 0) = J.g 0 := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
    have q2 : J.q (.aff c 0) = J.g 0 + J.g 1 * J.n c := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
    have E1 : J.E (.aff 0 0) (.aff c 0) = J.g 0 ^ 2 := by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B]
    have q3 := J.q_ne (.aff c 0)
    rw [J.tr_mat, q1, E1]
    rw [q2] at q3 ⊢
    field_simp
  have val2 : ∀ c : C, J.tr (J.jordan (J.mat (.aff 0 0)) (J.mat (.aff 0 c))) = J.g 0 / (J.g 0 + J.g 2 * J.n c) := by
    intro c
    have q1 : J.q (.aff 0 0) = J.g 0 := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
    have q2 : J.q (.aff 0 c) = J.g 0 + J.g 2 * J.n c := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
    have E1 : J.E (.aff 0 0) (.aff 0 c) = J.g 0 ^ 2 := by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B]
    have q3 := J.q_ne (.aff 0 c)
    rw [J.tr_mat, q1, E1]
    rw [q2] at q3 ⊢
    field_simp
  -- a homomorphism is determined by these values
  have det : ∀ {φ ψ : F →+* ℝ} {g : F} (_ : g ≠ 0) {c : C} (_ : c ≠ 0) (_ : ∀ t : F, J.g 0 + g * J.n (t • c) ≠ 0),
      (∀ t : F, φ (J.g 0 / (J.g 0 + g * J.n (t • c))) = ψ (J.g 0 / (J.g 0 + g * J.n (t • c)))) → φ = ψ := by
    intro φ ψ g hg c hc nz h
    refine hom_eq_of_squares (s := g * J.n c / J.g 0) (div_ne_zero (mul_ne_zero hg (J.n_ne hc)) g0) J.two fun t => ?_
    have h1 := congrArg (fun z => z⁻¹) (h t)
    beta_reduce at h1
    rw [← map_inv₀, ← map_inv₀, inv_div, J.n_smul] at h1
    have e : (J.g 0 + g * (t ^ 2 * J.n c)) / J.g 0 = 1 + g * J.n c / J.g 0 * t ^ 2 := by field_simp
    rw [e, map_add, map_add, map_one, map_one] at h1
    linarith
  have z0 : ∀ c : C, (0 : F) • c = 0 := fun c => zero_smul F c
  -- the homomorphism does not depend on the subplane
  choose φ hφ1 hφ2 using @ex
  have same : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), φ ha hb = φ o o := by
    intro a b ha hb
    have s1 : φ ha hb = φ ha o := by
      refine det g1 ha (fun t => ?_) fun t => ?_
      · have := J.q_ne (.aff (t • a) 0)
        have q2 : J.q (.aff (t • a) 0) = J.g 0 + J.g 1 * J.n (t • a) := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
        rwa [q2] at this
      · rw [← val1, ← hφ2 ha hb (f0 ha hb) (by have := pt ha hb t 0; rwa [z0] at this), hφ2 ha o (f0 ha o) (by have := pt ha o t 0; rwa [z0] at this)]
    have s2 : φ ha o = φ o o := by
      refine det g2 o (fun t => ?_) fun t => ?_
      · have := J.q_ne (.aff 0 (t • J.one))
        have q2 : J.q (.aff 0 (t • J.one)) = J.g 0 + J.g 2 * J.n (t • J.one) := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
        rwa [q2] at this
      · rw [← val2, ← hφ2 ha o (f0 ha o) (by have := pt ha o 0 t; rwa [z0] at this), hφ2 o o (f0 o o) (by have := pt o o 0 t; rwa [z0] at this)]
    rw [s1, s2]
  set ψ := φ o o with hψ
  -- admissible
  have adm : J.Admissible ψ := by
    have q1 : ∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 3), (J.H3 ha hb).q (Pi.single i 1) = J.g i * J.n (J.vec (.aff a b) i) := fun ha hb i => Herm.diag_q_single i
    have e0 : ∀ a b : C, J.n (J.vec (.aff a b) 0) = 1 := fun a b => by show J.n ((1 : F) • J.one) = 1; rw [one_smul, J.n_one]
    have h1 : ∀ {a : C}, a ≠ 0 → 0 < ψ ((J.g 0)⁻¹ * (J.g 1 * J.n a)) := by
      intro a ha
      have := hφ1 ha o (Pi.single 1 1) (Pi.single 0 1) (single 1) (single 0)
      rw [q1, q1, e0, mul_one, same] at this
      exact this
    have h2 : 0 < ψ ((J.g 0)⁻¹ * J.g 2) := by
      have := hφ1 o o (Pi.single 2 1) (Pi.single 0 1) (single 2) (single 0)
      rw [q1, q1, e0, mul_one] at this
      have e : J.n (J.vec (.aff J.one J.one) 2) = 1 := J.n_one
      rwa [e, mul_one] at this
    have h3 : 0 < ψ ((J.g 0)⁻¹ * J.g 1) := by have := h1 o; rwa [J.n_one, mul_one] at this
    refine ⟨fun c hc => ?_, ?_⟩
    · have := h1 hc
      rw [← mul_assoc, map_mul] at this
      exact (mul_pos_iff_of_pos_left h3).1 this
    · have n0 : ψ (J.g 0) ≠ 0 := (map_ne_zero ψ).2 g0
      rw [map_mul, map_inv₀] at h2 h3
      rcases lt_or_gt_of_ne n0 with k | k
      · refine Or.inr fun i => ?_
        have k' : (ψ (J.g 0))⁻¹ < 0 := inv_lt_zero.2 k
        fin_cases i
        · exact k
        · exact not_le.1 fun n => absurd h3 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg k'.le n))
        · exact not_le.1 fun n => absurd h2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg k'.le n))
      · refine Or.inl fun i => ?_
        have k' : 0 < (ψ (J.g 0))⁻¹ := inv_pos.2 k
        fin_cases i
        · exact k
        · exact (mul_pos_iff_of_pos_left k').1 h3
        · exact (mul_pos_iff_of_pos_left k').1 h2
  refine ⟨ψ, adm, ?_⟩
  -- every point lies in a subplane
  have cover : ∀ x : JPt C, ∃ (a b : C) (ha : a ≠ 0) (hb : b ≠ 0) (u : _), J.sub ha hb u = JIdem.ptEquiv J x := by
    intro x
    cases x with
    | aff c d =>
      by_cases hc : c = 0
      · by_cases hd : d = 0
        · obtain ⟨u, hu⟩ := f0 o o; exact ⟨_, _, o, o, u, by rw [hu, hc, hd]⟩
        · obtain ⟨u, hu⟩ := pt o hd 0 1; exact ⟨_, _, o, hd, u, by rw [hu, z0, one_smul, hc]⟩
      · by_cases hd : d = 0
        · obtain ⟨u, hu⟩ := pt hc o 1 0; exact ⟨_, _, hc, o, u, by rw [hu, z0, one_smul, hd]⟩
        · obtain ⟨u, hu⟩ := pt hc hd 1 1; exact ⟨_, _, hc, hd, u, by rw [hu, one_smul, one_smul]⟩
    | mid d =>
      by_cases hd : d = 0
      · obtain ⟨u, hu⟩ := f1 o o; exact ⟨_, _, o, o, u, by rw [hu, hd]⟩
      · refine ⟨_, _, o, hd, _, J.sub_eq o hd (v := ![0, 1, 1]) (fun k => one_ne_zero (congrFun k 1)) one_ne_zero fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [vec, JData.a, JData.b, J.conj_zero, J.mul_zero, J.zero_mul, r]
    | tip => obtain ⟨u, hu⟩ := f2 o o; exact ⟨_, _, o, o, u, hu⟩
  have row : ∀ e : JPt C, (∀ {a b : C} (ha : a ≠ 0) (hb : b ≠ 0), ∃ u, J.sub ha hb u = JIdem.ptEquiv J e) →
      ∀ z : Point (JIdem J), p (JIdem.ptEquiv J e) z.1 = J.pPhi ψ (JIdem.ptEquiv J e) z.1 := by
    intro e he z
    obtain ⟨z, rfl⟩ := (JIdem.ptEquiv J).surjective z
    obtain ⟨a, b, ha, hb, u, hu⟩ := cover z
    rw [hφ2 ha hb (he ha hb) ⟨u, hu⟩, same]; rfl
  have orth : ∀ {x y : JPt C}, J.E x y = 0 → (JIdem.ptEquiv J x).1 ≤ (JIdem.ortho J).perp (JIdem.ptEquiv J y).1 := by
    intro x y h
    show J.jordan (J.mat x) (J.id3 - J.mat y) = J.mat x
    rw [J.jordan_sub, J.jordan_id, J.jordan_orth h, sub_zero]
  exact (JIdem.isPlane J).eq_of_frame hp (adm.restricts J).1
    (a := JIdem.ptEquiv J (.aff 0 0)) (b := JIdem.ptEquiv J (.mid 0)) (c := JIdem.ptEquiv J .tip)
    (orth (by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B]))
    (orth (by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B]))
    (orth (by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B, J.conj_zero, J.mul_zero, J.B_zero]))
    (row _ f0) (row _ f1) (row _ f2)

/-- **Uniqueness.** -/
theorem admissible_unique {φ ψ : F →+* ℝ} (h : J.pPhi φ = J.pPhi ψ) : φ = ψ := by
  have g0 := J.g_ne 0
  refine hom_eq_of_squares (s := J.g 1 / J.g 0) (div_ne_zero (J.g_ne 1) g0) J.two fun t => ?_
  have h1 := congrFun (congrFun h (JIdem.ptEquiv J (.aff 0 0))) (JIdem.ofPt J (.aff (t • J.one) 0))
  rw [J.pPhi_pt, J.pPhi_pt] at h1
  have q1 : J.q (.aff 0 0) = J.g 0 := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero]
  have q2 : J.q (.aff (t • J.one) 0) = J.g 0 + J.g 1 * t ^ 2 := by unfold q q0; simp [r, JData.a, JData.b, J.n_zero, J.n_smul, J.n_one]
  have E1 : J.E (.aff 0 0) (.aff (t • J.one) 0) = J.g 0 ^ 2 := by unfold E E0; simp [r, JData.a, JData.b, J.n_zero, J.zero_mul, J.zero_B]
  have q3 := J.q_ne (.aff (t • J.one) 0)
  have v : J.tr (J.jordan (J.mat (.aff 0 0)) (J.mat (.aff (t • J.one) 0))) = J.g 0 / (J.g 0 + J.g 1 * t ^ 2) := by
    rw [J.tr_mat, q1, E1]
    rw [q2] at q3 ⊢
    field_simp
  rw [v] at h1
  have h1 := congrArg (fun z => z⁻¹) h1
  beta_reduce at h1
  rw [← map_inv₀, ← map_inv₀, inv_div] at h1
  have e : (J.g 0 + J.g 1 * t ^ 2) / J.g 0 = 1 + J.g 1 / J.g 0 * t ^ 2 := by field_simp
  rw [e, map_add, map_add, map_one, map_one] at h1
  linarith

/-- **`Geometry.octonion_weight_only`**: every transition probability on the lattice of idempotents of
    `H₃(C, Γ)` is `φ(tr(x ∘ P))` for exactly one admissible `φ`. -/
theorem transition_iff [Module.Finite F C] (p : Point (JIdem J) → JIdem J → ℝ) :
    (JIdem.ortho J).IsTransition p ↔ ∃! φ : F →+* ℝ, J.Admissible φ ∧ p = J.pPhi φ := by
  constructor
  · intro hp
    obtain ⟨φ, h1, h2⟩ := J.exists_admissible hp
    exact ⟨φ, ⟨h1, h2⟩, fun ψ h => J.admissible_unique (h.2.symm.trans h2)⟩
  · rintro ⟨φ, ⟨h1, h2⟩, -⟩
    rw [h2]; exact (h1.restricts J).1

end JData

end ChainLaw
