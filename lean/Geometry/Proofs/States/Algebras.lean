import Geometry.Proofs.States.ToPostulate
import Geometry.Proofs.Planes.ModelsOfFiniteHeight
import Geometry.Proofs.Spaces.StandardModel
import Geometry.Words.Algebras

/-!
# From the tests to the list of the algebras

`Geometry.algebras`: a state space of finite dimension with symmetric tests, with three pure states that exclude one another
and with no separate parts, is that of `H_n(ℝ)`, `H_n(ℂ)`, `H_n(ℍ)` with `n ≥ 3`, or of `H₃(𝕆)`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

namespace ChainLaw

universe u w

open StateSpace

/-! ### Chains are finite -/

namespace Postulate

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

/-- the span of the pure states below `a` -/
def below (a : L) : Submodule ℝ W := Submodule.span ℝ {w | ∃ x : Point L, x.1 ≤ a ∧ A.st x = w}

theorem below_strict : StrictMono A.below := by
  intro a b hab
  refine lt_of_le_of_ne (Submodule.span_mono fun w ⟨x, hx, e⟩ => ⟨x, hx.trans hab.le, e⟩) fun k => ?_
  -- an atom of what is left
  have ne : b ⊓ O.perp a ≠ ⊥ := fun z => by
    have := A.modular.split hab.le
    rw [z, sup_bot_eq] at this
    exact hab.ne this
  obtain ⟨α, hα, h1⟩ := A.exists_one ne
  obtain ⟨x, rfl⟩ := A.exists_st hα
  have hx : x.1 ≤ b ⊓ O.perp a := (A.p_one x _).1 h1
  have mem : A.st x ∈ A.below a := by rw [k]; exact Submodule.subset_span ⟨x, hx.trans inf_le_left, rfl⟩
  have zero : A.below a ≤ LinearMap.ker (A.eff (O.perp a)).toLinearMap := Submodule.span_le.2 fun w ⟨y, hy, e⟩ => by
    rw [← e]
    exact LinearMap.mem_ker.2 ((A.p_zero y (O.perp a)).2 (by rw [O.invol]; exact hy))
  have h0 : A.p x (O.perp a) = 0 := LinearMap.mem_ker.1 (zero mem)
  rw [(A.p_one x _).2 (hx.trans inf_le_right)] at h0
  exact one_ne_zero h0

include A in
/-- in finite dimension every chain of propositions is finite -/
theorem wf_of_finite [FiniteDimensional ℝ W] : WellFoundedGT L := A.below_strict.wellFoundedGT

include A in
/-- in finite dimension the lattice has a finite height, if its points are linked by points that are not orthogonal -/
theorem exists_height [FiniteDimensional ℝ W] (irr : O.IsIrred) : ∃ n : ℕ, Order.height (⊤ : L) = n := by
  classical
  have wf : WellFoundedGT L := A.wf_of_finite
  have reg : O.Regular := ⟨A.feet, A.atomistic, wf⟩
  obtain ⟨own⟩ : Nonempty (Point L) := by
    by_contra k
    exact irr.1 ((le_bot_iff.1 (A.atomistic ⊤ ⊥ fun x _ => absurd ⟨x⟩ k)).symm)
  obtain ⟨B, oB, sB⟩ := reg.exists_orth ⊤
  exact ⟨B.card, A.H_of_finite.transition.height_eq reg own (irr.linked A.atomistic) oB sB⟩

end Postulate

/-! ### The matrix of a pure state -/

namespace Postulate

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {A : Postulate M O}

/-- the filter of a point leaves its state as it is -/
theorem Φ_self (A : Postulate M O) (x : Point L) : A.Φ x.1 (A.st x) = A.st x :=
  (A.filter x.1).F1 _ (A.st_pure x) (by rw [← A.Φ_eff _ _ (A.st_pure x)]; exact A.st_one x)

/-- in a standard model the matrix of a pure state is the projection on its line -/
theorem _root_.ChainLaw.IsStandard.pure {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : L → Submodule Kᵐᵒᵖ (ι → K)} {Θ : W ≃ₗ[ℝ] HermMat K ι} (S : IsStandard A F Θ) (x : Point L) :
    Θ (A.st x) = prj (F x.1) := by
  have mono : ∀ {a b : L}, a ≤ b ↔ F a ≤ F b := fun {a b} => by
    rw [← sup_eq_right, ← sup_eq_right (a := F a), ← S.emb.sup]; exact S.emb.inj.eq_iff.symm
  have Fbot : F ⊥ = ⊥ := by
    have := congrArg F (O.disj (⊥ : L))
    rw [S.emb.inf, S.emb.perp] at this
    rw [← this]; exact (std K ι).ortho.disj _
  have ax : IsAtom (F x.1) := by
    refine ⟨fun k => x.2.1 (S.emb.inj (by rw [k, Fbot])), fun S' hS => ?_⟩
    obtain ⟨b, rfl⟩ := S.sur S'
    have : b < x.1 := lt_of_le_of_ne (mono.2 hS.le) fun k => hS.ne (by rw [k])
    rw [x.2.2 b this, Fbot]
  obtain ⟨u, hu, e⟩ := exists_line ⟨F x.1, ax⟩
  have e : F x.1 = (line K u hu).1 := congrArg Subtype.val e
  have h1 : Θ (A.st x) = sand (prj (F x.1)) (Θ (A.st x)) := Subtype.ext (by
    have := S.filter x.1 (A.st x)
    rw [A.Φ_self] at this; exact this)
  have h2 := LinearMap.congr_fun (luders_line u hu) (matL.symm (Θ (A.st x)))
  have h3 := congrArg matL h2
  rw [luders_mat, stdFil_apply, map_smul, rho_mat, LinearEquiv.apply_symm_apply, ← e, ← h1, inn_symm, ← S.eff] at h3
  rw [h3, show A.eff x.1 (A.st x) = 1 from A.st_one x, one_smul]

/-- in the octonion model a pure state is its idempotent -/
theorem IsOctonionic.pure {e : L ≃o JIdem octData} {Θ : W ≃ₗ[ℝ] HO} (S : IsOctonionic A e Θ) (x : Point L) :
    Θ (A.st x) = EO (e x.1) := by
  let q : OPt := ptMap e x
  have key : octSpectral.U q.1 = (innerₛₗ ℝ (EO q.1)).smulRight (EO q.1) := octSpectral.ext_lin fun y => by
    show Uo q.1 (EO y.1) = ⟪EO q.1, EO y.1⟫_ℝ • EO q.1
    by_cases h : y = q
    · rw [h, Uo_apply, jo_self, jo_self, EO_self]; module
    · by_cases o : y.1 ≤ OL.perp q.1
      · have z : ⟪EO y.1, EO q.1⟫_ℝ = 0 := (OL_transition.zero_iff y q.1).2 o
        rw [real_inner_comm, z, zero_smul]
        exact octSpectral.U_zero y q.1 o
      · have n : ¬ y.1 ≤ OL.perp (OL.perp q.1) := fun k => h (point_le (by rwa [OL.invol] at k))
        rw [(Uo_pt h (z := ⟨_, OL_feet.atom y _ n⟩) rfl).1, real_inner_comm]
  have h1 := S.filter x.1 (A.st x)
  rw [A.Φ_self] at h1
  have h2 : Θ (A.st x) = ⟪EO q.1, Θ (A.st x)⟫_ℝ • EO q.1 := h1.trans (LinearMap.congr_fun key (Θ (A.st x)))
  have h3 : ⟪EO q.1, Θ (A.st x)⟫_ℝ = 1 := by
    rw [real_inner_comm]; exact (S.eff x.1 (A.st x)).symm.trans (A.st_one x)
  rw [h3, one_smul] at h2
  exact h2

/-- tests that belong to a standard model -/
theorem _root_.ChainLaw.IsStandard.matrices {T : M.Tests} {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {n : ℕ} {F : L → Submodule Kᵐᵒᵖ (Fin n → K)} {Θ : W ≃ₗ[ℝ] HermMat K (Fin n)} (S : IsStandard A F Θ)
    (link : ∀ x ∈ M.pure, ∃ p : Point L, A.st p = x ∧ (∀ w, A.eff p.1 w = T.test x w) ∧ ∀ w, A.Φ (O.perp p.1) w = T.no x w) :
    T.IsMatrices Θ where
  states := S.states
  test x hx w := by
    obtain ⟨p, hq, h, -⟩ := link x hx
    rw [← h, S.eff, ← S.pure, hq]
  no x hx w := by
    obtain ⟨p, hq, -, h⟩ := link x hx
    rw [← h, S.filter, S.emb.perp]
    have : prj ((std K (Fin n)).ortho.perp (F p.1)) = unitH - Θ x := by rw [← hq, S.pure]; exact prj_perp _
    rw [this]; rfl

/-- tests that belong to the octonion model -/
theorem IsOctonionic.octonions {T : M.Tests} {e : L ≃o JIdem octData} {Θ : W ≃ₗ[ℝ] HO} (S : IsOctonionic A e Θ)
    (link : ∀ x ∈ M.pure, ∃ p : Point L, A.st p = x ∧ (∀ w, A.eff p.1 w = T.test x w) ∧ ∀ w, A.Φ (O.perp p.1) w = T.no x w) :
    T.IsOctonions Θ where
  states := S.states
  test x hx w := by
    obtain ⟨p, hq, h, -⟩ := link x hx
    rw [← h, S.eff, ← S.pure, hq]
  no x hx w := by
    obtain ⟨p, hq, -, h⟩ := link x hx
    rw [← h, S.filter, S.perp, EO_perp, ← S.pure, hq]

end Postulate

/-! ### All the way -/

namespace StateSpace.Tests

open EuclideanJordan

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

/-- the postulate, with an irreducible lattice of height at least three -/
theorem exists_irreducible (hS : T.Symmetric) (hw : T.Whole) (h3 : T.Three) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (J : EuclideanJordan V)
      (A : Postulate M (Idem.ortho (J := J))) (n : ℕ), (Idem.ortho (J := J)).IsIrred ∧ 3 ≤ n ∧ Order.height (⊤ : J.Idem) = n ∧
      ∀ x ∈ M.pure, ∃ p : Point J.Idem, A.st p = x ∧ (∀ w, A.eff p.1 w = T.test x w) ∧
        ∀ w, A.Φ (Idem.ortho.perp p.1) w = T.no x w := by
  classical
  obtain ⟨V, _, _, _, J, φ, A, hA, hp, link⟩ := exists_postulate hS
  -- the test for the state of a point
  have eff : ∀ (p : Point J.Idem) w, A.eff p.1 w = T.test (A.st p) w := fun p w => by
    obtain ⟨q, -, hq, h, -⟩ := link _ (A.st_pure p)
    have : q = p := by
      have := (A.st_iff p (A.st_pure q)).2 (by rw [hq])
      exact Subtype.ext ((p.2.le_iff.1 ((A.p_one q p.1).1 this)).resolve_left q.2.1)
    rw [← this, hq]; exact h w
  -- the lattice is irreducible
  have irr : (Idem.ortho (J := J)).IsIrred := by
    obtain ⟨x, hx, -⟩ := h3
    refine ⟨fun k => ?_, fun c hc => ?_⟩
    · have h0 := A.eff_bot
      rw [k, A.eff_top] at h0
      have := pure_e hx
      rw [h0] at this; exact zero_ne_one this
    · by_contra no
      rw [not_or] at no
      obtain ⟨α, hα, a1⟩ := A.exists_one no.1
      have nt : Idem.ortho.perp c ≠ ⊥ := fun k => no.2 (by rw [← Idem.ortho.invol c, k]; exact Idem.ortho.perp_bot)
      obtain ⟨β, hβ, b1⟩ := A.exists_one nt
      obtain ⟨a, rfl⟩ := A.exists_st hα
      obtain ⟨b, rfl⟩ := A.exists_st hβ
      obtain ⟨γ, hγ, g1, g2⟩ := hw _ hα _ hβ
      obtain ⟨g, rfl⟩ := A.exists_st hγ
      rw [← eff] at g1 g2
      have ac : a.1 ≤ c := (A.p_one a c).1 a1
      have bc : b.1 ≤ Idem.ortho.perp c := (A.p_one b _).1 b1
      -- the point `g` is below `c` or below its complement
      have gc : g.1 ⊓ c = ⊥ ∨ g.1 ⊓ c = g.1 := g.2.le_iff.1 inf_le_left
      rcases gc with k | k
      · have := hc g.1
        rw [k, bot_sup_eq] at this
        have gp : g.1 ≤ Idem.ortho.perp c := inf_eq_left.1 this
        exact g1 ((A.p_zero g a.1).2 (gp.trans (Idem.ortho.anti ac)))
      · have gp : g.1 ≤ c := inf_eq_left.1 k
        refine g2 ((A.p_zero g b.1).2 (gp.trans ?_))
        have := Idem.ortho.anti bc
        rwa [Idem.ortho.invol] at this
  obtain ⟨n, hn⟩ := A.exists_height irr
  -- three points that are orthogonal
  have n3 : 3 ≤ n := by
    obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := h3
    obtain ⟨a, rfl⟩ := A.exists_st hx
    obtain ⟨b, rfl⟩ := A.exists_st hy
    obtain ⟨c, rfl⟩ := A.exists_st hz
    rw [← eff] at xy xz yz
    have ba : b.1 ≤ Idem.ortho.perp a.1 := (A.p_zero b a.1).1 xy
    have ca : c.1 ≤ Idem.ortho.perp a.1 := (A.p_zero c a.1).1 xz
    have cb : c.1 ≤ Idem.ortho.perp b.1 := (A.p_zero c b.1).1 yz
    have cab : c.1 ≤ Idem.ortho.perp (a.1 ⊔ b.1) := by rw [Idem.ortho.perp_sup]; exact le_inf ca cb
    have l1 : (⊥ : J.Idem) < a.1 := bot_lt_iff_ne_bot.2 a.2.1
    have l2 : a.1 < a.1 ⊔ b.1 := lt_of_le_of_ne le_sup_left fun k => by
      have : b = a := point_le (by rw [k]; exact le_sup_right)
      rw [this] at ba
      exact Idem.ortho.point_ne ba
    have l3 : a.1 ⊔ b.1 < a.1 ⊔ b.1 ⊔ c.1 := lt_of_le_of_ne le_sup_left fun k => by
      have : c.1 ≤ a.1 ⊔ b.1 := by rw [k]; exact le_sup_right
      exact c.2.1 (le_bot_iff.1 (by rw [← Idem.ortho.disj (a.1 ⊔ b.1)]; exact le_inf this cab))
    have h1 := Order.height_add_one_le l1
    have h2 := Order.height_add_one_le l2
    have h4 := Order.height_add_one_le l3
    have h5 := Order.height_mono (le_top : a.1 ⊔ b.1 ⊔ c.1 ≤ ⊤)
    rw [hn] at h5
    have : (3 : ℕ∞) ≤ n := by
      calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
        _ ≤ Order.height (⊥ : J.Idem) + 1 + 1 + 1 := by gcongr; exact bot_le
        _ ≤ Order.height a.1 + 1 + 1 := by gcongr
        _ ≤ Order.height (a.1 ⊔ b.1) + 1 := by gcongr
        _ ≤ _ := h4.trans h5
    exact_mod_cast this
  refine ⟨V, _, _, _, J, A, n, irr, n3, hn, fun x hx => ?_⟩
  obtain ⟨p, -, h⟩ := link x hx
  exact ⟨p, h⟩

/-- **From the tests to the list of the algebras** -/
theorem algebras (hS : T.Symmetric) (hw : T.Whole) (h3 : T.Three) : ∃ n : ℕ, 3 ≤ n ∧
    ((∃ Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin n), T.IsMatrices Θ) ∨ (∃ Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin n), T.IsMatrices Θ) ∨
      (∃ Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin n), T.IsMatrices Θ) ∨ n = 3 ∧ ∃ Θ : W ≃ₗ[ℝ] HO, T.IsOctonions Θ) := by
  obtain ⟨V, _, _, _, J, A, n, irr, n3, hn, link'⟩ := exists_irreducible hS hw h3
  refine ⟨n, n3, ?_⟩
  rcases (A.irreducible_model irr n3 hn).2 with ⟨F, Θ, S⟩ | ⟨F, Θ, S⟩ | ⟨F, Θ, S⟩ | ⟨rfl, e, Θ, S⟩
  · exact .inl ⟨Θ, S.matrices link'⟩
  · exact .inr (.inl ⟨Θ, S.matrices link'⟩)
  · exact .inr (.inr (.inl ⟨Θ, S.matrices link'⟩))
  · exact .inr (.inr (.inr ⟨rfl, Θ, S.octonions link'⟩))

end StateSpace.Tests

end ChainLaw
