import Geometry.Proofs.Grades.Sharp
import Geometry.Proofs.Planes.Translations
import Shared.Grade.ToLat

/-!
# The sharp plane

The proof of `Geometry.not_classical`.
-/

set_option autoImplicit false

noncomputable section

open Cardinal
open scoped Quaternion

universe u

namespace ChainLaw

namespace Ortho

/-! ### Grades and embeddings -/

section

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- two grades on a plane that agree at the points agree -/
theorem IsPlane.grade_ext (h : O.IsPlane) {g g' : Point L → L → ℝ} (hg : O.IsGrade g) (hg' : O.IsGrade g')
    (e : ∀ x y : Point L, g x y.1 = g' x y.1) (x : Point L) (P : L) : g x P = g' x P := by
  rcases h.cases P with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
  · rw [(hg.zero_iff x ⊥).2 (by rw [O.perp_bot]; exact le_top),
      (hg'.zero_iff x ⊥).2 (by rw [O.perp_bot]; exact le_top)]
  · exact e x y
  · by_cases xy : x = y
    · subst xy
      rw [(hg.zero_iff _ _).2 (by rw [O.invol]), (hg'.zero_iff _ _).2 (by rw [O.invol])]
    · have nx : ¬ x.1 ≤ O.perp (O.perp y.1) := fun k => xy (point_le (by rwa [O.invol] at k))
      let z : Point L := ⟨_, h.feet.atom x _ nx⟩
      rw [← hg.foot (y := z) h.modular nx rfl, ← hg'.foot (y := z) h.modular nx rfl, e]
  · rw [hg.of_le h.modular le_top, hg'.of_le h.modular le_top]

/-- a power of a transition probability is a grade -/
theorem IsTransition.pow {p : Point L → L → ℝ} (hp : O.IsTransition p) {γ : ℝ} (γ0 : 0 < γ) :
    O.IsGrade fun x P => p x P ^ γ where
  nonneg x P := Real.rpow_nonneg (hp.nonneg _ _) _
  le_one x P := Real.rpow_le_one (hp.nonneg _ _) (hp.le_one _ _) γ0.le
  zero_iff x P := by rw [Real.rpow_eq_zero (hp.nonneg _ _) γ0.ne', hp.zero_iff]
  chain x P Q hQ hx y hy := by
    show p x Q ^ γ = p x P ^ γ * p y Q ^ γ
    rw [hp.chain x P Q hQ hx y hy, Real.mul_rpow (hp.nonneg _ _) (hp.nonneg _ _)]

/-- a grade restricts to a part -/
theorem Emb.restrict_grade {L' : Type*} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'} {F : L → L'}
    (e : O.Emb O' F) (h : O.IsPlane) (h' : O'.IsPlane) {g : Point L' → L' → ℝ} (hg : O'.IsGrade g) :
    O.IsGrade fun x P => g ⟨F x.1, e.atom h h' x⟩ (F P) where
  nonneg x P := hg.nonneg _ _
  le_one x P := hg.le_one _ _
  zero_iff x P := (hg.zero_iff _ _).trans (by rw [← e.perp]; exact e.le_iff)
  chain x P Q hQ hx y hy := by
    refine hg.chain _ _ _ (e.le_iff.2 hQ) (fun k => hx ?_) _ ?_
    · rw [← e.perp] at k; exact e.le_iff.1 k
    · show F y.1 = _
      rw [hy, e.foot]

/-- from the points to the plane -/
theorem IsPlane.restricts_grade {L' : Type*} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'}
    (h : O.IsPlane) (h' : O'.IsPlane) {g : Point L → L → ℝ} {g' : Point L' → L' → ℝ} (hg : O.IsGrade g)
    (hg' : O'.IsGrade g') {f : Point L → Point L'} (inj : Function.Injective f)
    (e : ∀ x y, g x y.1 = g' (f x) (f y).1) : O.Restricts g O' g' := by
  have orth : ∀ x y : Point L, x.1 ≤ O.perp y.1 ↔ (f x).1 ≤ O'.perp (f y).1 := fun x y => by
    rw [← hg.zero_iff, ← hg'.zero_iff, e]
  have E := h.ext_emb h' inj orth
  refine ⟨_, f, E, IsPlane.ext_pt, fun x P => ?_⟩
  have r := E.restrict_grade h h' hg'
  have := h.grade_ext hg r (fun x y => by
    rw [e]
    congr 1
    · exact Subtype.ext (IsPlane.ext_pt x).symm
    · exact (IsPlane.ext_pt y).symm) x P
  rw [this]
  congr 1
  exact Subtype.ext (IsPlane.ext_pt x)

end

end Ortho

namespace CG

/-! ### The plane -/

/-- positive exponents -/
abbrev Pos : Type := {γ : ℝ // 0 < γ}

/-- **The parts**: the configuration, and the graphs of `ℝP²`, `ℂP²`, `ℍP²` and `𝕆P²` for all powers -/
def fam : Option (Fin 4 × Pos) → Σ V : Type, CG V
  | none => ⟨_, omega⟩
  | some (0, γ) => ⟨_, ofPlane (std_isPlane ℝ) stdProb_transition γ.2⟩
  | some (1, γ) => ⟨_, ofPlane (std_isPlane ℂ) stdProb_transition γ.2⟩
  | some (2, γ) => ⟨_, ofPlane (std_isPlane ℍ) stdProb_transition γ.2⟩
  | some (3, γ) => ⟨_, ofPlane OP2.plane.isPlane OP2.std_transition γ.2⟩

/-- the initial graph -/
def G₀ : CG (Σ i, (fam i).1) := sum (fun i => (fam i).1) fun i => (fam i).2

theorem G₀_quad : G₀.Quad := sum_quad _ _ (some (0, ⟨1, one_pos⟩))
  (ofPlane_quad (std_isPlane ℝ) stdProb_transition one_pos)

/-- **The points of the sharp plane** -/
abbrev Sh : PointPlane G₀.W := freePlane G₀_quad

/-- its lattice -/
abbrev ShL : Type := Sh.Lat

/-- **Its grade** -/
def shG : Point ShL → ShL → ℝ := (freeGrade G₀_quad).toLat

theorem shG_grade : Sh.lat.IsGrade shG := PGrade.toLat_grade

theorem shG_pt (x y : G₀.W) : shG ⟨.pt x, Sh.isAtom_pt x⟩ (.pt y) = G₀.gW x y :=
  PGrade.toLat_pt x (.pt y)

theorem shG_symm (x y : Point ShL) : shG x y.1 = shG y x.1 := by
  obtain ⟨a, rfl⟩ := PointPlane.exists_pt x
  obtain ⟨b, rfl⟩ := PointPlane.exists_pt y
  rw [shG_pt, shG_pt, gW_symm]

theorem shG_strict (x : Point ShL) (P : ShL) (e : shG x P = 1) : x.1 ≤ P := by
  obtain ⟨a, rfl⟩ := PointPlane.exists_pt x
  have e : (freeGrade G₀_quad).ext a P = 1 := by rw [← PGrade.toLat_pt]; exact e
  cases P with
  | bot => exact absurd e zero_ne_one
  | pt y => exact gW_one e
  | ln c =>
    by_cases ac : a = c
    · rw [ac, PGrade.ext_ln_self] at e; exact absurd e zero_ne_one
    · rw [PGrade.ext_ln ac] at e
      have h1 := gW_one e
      show Sh.orth a c
      rw [h1]; exact PointPlane.persp_on (Sh.irrefl c) ac
  | top => exact le_top

/-- **It is not a Moufang plane.** -/
theorem sh_not_moufang : ¬ IsMoufang ShL := by
  refine obstruction Sh (fun v => G₀.emb0 ⟨none, v⟩) (fun v w e => ?_) fun x y => ?_
  · have := emb0_inj (G := G₀) e
    exact eq_of_heq (Sigma.mk.inj this).2
  · exact (emb0_adj (G := G₀)).trans (sadj_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2)
      (i := none))

/-- **It contains each part.** -/
theorem sh_part {L : Type} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane)
    {p : Point L → L → ℝ} (hp : O.IsTransition p) {γ : ℝ} (γ0 : 0 < γ) (j : Point L → Σ i, (fam i).1)
    (inj : Function.Injective j) (adj : ∀ x y, G₀.adj (j x) (j y) ↔ x.1 ≤ O.perp y.1)
    (D : ∀ x y, G₀.D (j x) (j y) = -γ * Real.logb 2 (p x y.1)) :
    O.Restricts (fun x P => p x P ^ γ) Sh.lat shG := by
  refine h.restricts_grade Sh.isPlane (hp.pow γ0) shG_grade
    (f := fun x => ⟨.pt (G₀.emb0 (j x)), Sh.isAtom_pt _⟩) (fun x y e => ?_) fun x y => ?_
  · have := PointPlane.Lat.pt.inj (congrArg Subtype.val e)
    exact inj (emb0_inj (G := G₀) this)
  · show p x y.1 ^ γ = shG ⟨.pt (G₀.emb0 (j x)), _⟩ (.pt (G₀.emb0 (j y)))
    rw [shG_pt]
    by_cases k : G₀.adj (j x) (j y)
    · rw [gW_adj ((emb0_adj (G := G₀)).2 k), (hp.zero_iff _ _).2 ((adj x y).1 k),
        Real.zero_rpow γ0.ne']
    · have p0 : 0 < p x y.1 := lt_of_le_of_ne (hp.nonneg _ _) fun e =>
        k ((adj x y).2 ((hp.zero_iff _ _).1 e.symm))
      rw [gW_not fun k' => k ((emb0_adj (G := G₀)).1 k'), emb0_D, D, neg_mul, neg_neg, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
        (by norm_num) p0]

/-- the inclusion of a part -/
theorem part_inj (i : Option (Fin 4 × Pos)) :
    Function.Injective fun x : (fam i).1 => (⟨i, x⟩ : Σ i, (fam i).1) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

theorem sh_real {γ : ℝ} (γ0 : 0 < γ) :
    (std ℝ (Fin 3)).ortho.Restricts (fun x P => stdProb ℝ (Fin 3) x P ^ γ) Sh.lat shG :=
  sh_part (std_isPlane ℝ) stdProb_transition γ0 (fun x => ⟨some (0, ⟨γ, γ0⟩), x⟩)
    (part_inj (some (0, ⟨γ, γ0⟩)))
    (fun _ _ => sadj_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2))
    fun _ _ => sD_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2)

theorem sh_complex {γ : ℝ} (γ0 : 0 < γ) :
    (std ℂ (Fin 3)).ortho.Restricts (fun x P => stdProb ℂ (Fin 3) x P ^ γ) Sh.lat shG :=
  sh_part (std_isPlane ℂ) stdProb_transition γ0 (fun x => ⟨some (1, ⟨γ, γ0⟩), x⟩)
    (part_inj (some (1, ⟨γ, γ0⟩)))
    (fun _ _ => sadj_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2))
    fun _ _ => sD_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2)

theorem sh_quat {γ : ℝ} (γ0 : 0 < γ) :
    (std ℍ (Fin 3)).ortho.Restricts (fun x P => stdProb ℍ (Fin 3) x P ^ γ) Sh.lat shG :=
  sh_part (std_isPlane ℍ) stdProb_transition γ0 (fun x => ⟨some (2, ⟨γ, γ0⟩), x⟩)
    (part_inj (some (2, ⟨γ, γ0⟩)))
    (fun _ _ => sadj_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2))
    fun _ _ => sD_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2)

theorem sh_oct {γ : ℝ} (γ0 : 0 < γ) :
    OP2.plane.lat.Restricts (fun x P => OP2.std x P ^ γ) Sh.lat shG :=
  sh_part OP2.plane.isPlane OP2.std_transition γ0 (fun x => ⟨some (3, ⟨γ, γ0⟩), x⟩)
    (part_inj (some (3, ⟨γ, γ0⟩)))
    (fun _ _ => sadj_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2))
    fun _ _ => sD_mk (V := fun i => (fam i).1) (G := fun i => (fam i).2)

/-- **It has as many points as there are real numbers.** -/
theorem sh_card : #(Point ShL) = 𝔠 := by
  have pos : Small Pos := small_real.of_inj _ Subtype.val_injective
  have s : Small (Σ i, (fam i).1) := by
    refine Small.sigma ?_ fun i => ?_
    · have : Small (Unit ⊕ (Fin 4 × Pos)) :=
        (small_real.of_inj (fun _ => 0) fun _ _ _ => rfl).sumType ((small_fin 4).prod pos)
      exact this.of_surj (Sum.elim (fun _ => none) some) fun x => by
        cases x with
        | none => exact ⟨.inl (), rfl⟩
        | some y => exact ⟨.inr y, rfl⟩
    · rcases i with _ | ⟨k, γ⟩
      · exact (small_fin 11).sumType (small_fin 10)
      · fin_cases k
        · exact small_sub small_real
        · exact small_sub small_complex
        · exact small_sub small_quat
        · exact small_op2
  apply le_antisymm
  · exact ((small_W G₀ s).of_surj _ Sh.pointEquiv.surjective).le
  · -- one point for every exponent
    obtain ⟨x₀, -⟩ := (std_isPlane ℝ).points.quad
    have : #Pos = 𝔠 := mk_Ioi_real 0
    rw [← this]
    refine mk_le_of_injective (f := fun γ => (⟨.pt (G₀.emb0 ⟨some (0, γ), x₀⟩), Sh.isAtom_pt _⟩ :
      Point ShL)) fun γ δ e => ?_
    have e := PointPlane.Lat.pt.inj (congrArg Subtype.val e)
    have e := congrArg Sigma.fst (emb0_inj (G := G₀) e)
    exact congrArg Prod.snd (Option.some_injective _ e)

/-- **It is in the case (V).** -/
theorem sh_caseV : Sh.lat.CaseV shG := by
  rcases Sh.isPlane.trichotomy shG_grade with k | ⟨α, k⟩ | k
  · exact absurd k (Sh.isPlane.strict_not_max shG_grade shG_strict)
  · exact absurd (Sh.isPlane.moufang (Sh.isPlane.caseA_full shG_grade k).1) sh_not_moufang
  · exact k

end CG

end ChainLaw
