import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Geometry.Proofs.Planes.JEmbed
import Shared.Plane.Main

/-!
# The transition probabilities of the octonion planes of Hermitian type

`Geometry.octonion_weight` and `Geometry.octonion_weight_only`: for an
admissible embedding `φ` of the scalars `φ(tr(x ∘ P))` is a transition probability on the lattice of
idempotents of `H₃(C, Γ)`, the restriction of that of `𝕆P²` along an embedding; and every transition
probability is of this form, for exactly one admissible `φ`.

The coordinatization theorem of Jacobson is not needed for this: every point
lies with the frame in a subplane over `F`, and a transition probability is determined by its values from
one frame.
-/

set_option autoImplicit false

noncomputable section

universe u v w

namespace ChainLaw

section Comp

variable {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type v} [Lattice L'] [BoundedOrder L'] {L'' : Type w} [Lattice L''] [BoundedOrder L'']
  {O : Ortho L} {O' : Ortho L'} {O'' : Ortho L''}

/-- embeddings can be composed -/
theorem Ortho.Emb.trans {f : L → L'} {g : L' → L''} (hg : O'.Emb O'' g) (hf : O.Emb O' f) : O.Emb O'' (g ∘ f) where
  inj := hg.inj.comp hf.inj
  sup P Q := by show g (f _) = _; rw [hf.sup, hg.sup]; rfl
  inf P Q := by show g (f _) = _; rw [hf.inf, hg.inf]; rfl
  perp P := by show g (f _) = _; rw [hf.perp, hg.perp]; rfl

end Comp

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

namespace JData

variable (J : JData F C)

/-- the transition probability of the lattice of idempotents at the points and the lines -/
theorem pPhi_pt (φ : F →+* ℝ) (x y : JPt C) : J.pPhi φ (JIdem.ptEquiv J x) (JIdem.ofPt J y) = φ (J.tr (J.jordan (J.mat x) (J.mat y))) := rfl

theorem pPhi_compl (φ : F →+* ℝ) (x : JPt C) (P : JIdem J) : J.pPhi φ (JIdem.ptEquiv J x) P.compl = 1 - J.pPhi φ (JIdem.ptEquiv J x) P := by
  show φ (J.tr (J.jordan (J.mat x) (J.id3 - P.x))) = 1 - φ (J.tr (J.jordan (J.mat x) P.x))
  rw [J.jordan_sub, J.jordan_id, J.tr_sub, J.mat_tr, map_sub, map_one]

theorem pPhi_zero (φ : F →+* ℝ) (x : JPt C) : J.pPhi φ (JIdem.ptEquiv J x) (JIdem.zero J) = 0 := by
  show φ (J.tr (J.jordan (J.mat x) 0)) = 0
  rw [J.jordan_zero, J.tr_zero, map_zero]

/-- **An admissible `φ` gives an embedding in `𝕆P²` along which `φ(tr(x ∘ P))` is the standard transition
    probability.** -/
theorem Admissible.restricts [Module.Finite F C] {φ : F →+* ℝ} (h : J.Admissible φ) :
    (JIdem.ortho J).IsTransition (J.pPhi φ) ∧ (JIdem.ortho J).Restricts (J.pPhi φ) OP2.plane.lat OP2.std := by
  obtain ⟨f, hf⟩ := J.exists_points h
  have hO : OP2.plane.lat.IsPlane := OP2.plane.isPlane
  have hJ : (JIdem.ortho J).IsPlane := JIdem.isPlane J
  let g : Point (JIdem J) → Point OP2.plane.Lat := fun x => ⟨.pt (f ((JIdem.ptEquiv J).symm x)), OP2.plane.isAtom_pt _⟩
  have gx : ∀ x, g (JIdem.ptEquiv J x) = ⟨.pt (f x), OP2.plane.isAtom_pt _⟩ := fun x => by
    show (⟨.pt (f ((JIdem.ptEquiv J).symm (JIdem.ptEquiv J x))), _⟩ : Point OP2.plane.Lat) = _
    simp only [Equiv.symm_apply_apply]
  have p : ∀ x y, OP2.std (g (JIdem.ptEquiv J x)) (g (JIdem.ptEquiv J y)).1 = φ (J.tr (J.jordan (J.mat x) (J.mat y))) := fun x y => by
    rw [gx, gx]
    show OP2.table.p (OP2.plane.pointEquiv.symm _) (f y) = _
    rw [PointPlane.symm_pt, OP2.table_p, hf]
  have zero : ∀ x y : JPt C, (JIdem.ptEquiv J x).1 ≤ (JIdem.ortho J).perp (JIdem.ptEquiv J y).1 ↔ J.tr (J.jordan (J.mat x) (J.mat y)) = 0 := by
    intro x y
    show J.jordan (J.mat x) (J.id3 - J.mat y) = J.mat x ↔ _
    rw [J.jordan_sub, J.jordan_id, sub_eq_self, J.jordan_orth_iff, J.tr_zero_iff]
  have orth : ∀ x y : Point (JIdem J), x.1 ≤ (JIdem.ortho J).perp y.1 ↔ (g x).1 ≤ OP2.plane.lat.perp (g y).1 := by
    intro x y
    obtain ⟨x, rfl⟩ := (JIdem.ptEquiv J).surjective x
    obtain ⟨y, rfl⟩ := (JIdem.ptEquiv J).surjective y
    rw [zero, ← OP2.std_transition.zero_iff, p, map_eq_zero]
  have inj : Function.Injective g := by
    intro x y e
    by_contra xy
    -- a point orthogonal to `y` and not to `x`
    obtain ⟨u, v, -, uv, -, -, hu, hv, -⟩ := hJ.points.three_on y
    have : ∀ z, hJ.points.orth z y → hJ.points.orth z x := fun z hz => (orth z x).2 (by rw [e]; exact (orth z y).1 hz)
    exact xy ((hJ.points.unique uv (hJ.points.symm (this u hu)) (hJ.points.symm (this v hv))).trans
      (hJ.points.unique uv (hJ.points.symm hu) (hJ.points.symm hv)).symm)
  have e := hJ.ext_emb hO inj orth
  have t := e.restrict hJ hO OP2.std_transition
  -- the two numbers agree
  have ex : ∀ x : Point (JIdem J), Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g x.1 = (g x).1 := Ortho.IsPlane.ext_pt
  have eq : (fun x P => OP2.std ⟨Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g x.1, e.atom hJ hO x⟩ (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g P)) =
      J.pPhi φ := by
    have ea : ∀ x, (⟨Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g x.1, e.atom hJ hO x⟩ : Point OP2.plane.Lat) = g x := fun x => Subtype.ext (ex x)
    funext x P
    rw [ea]
    obtain ⟨x, rfl⟩ := (JIdem.ptEquiv J).surjective x
    have pt : ∀ y, OP2.std (g (JIdem.ptEquiv J x)) (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g (JIdem.ofPt J y)) =
        J.pPhi φ (JIdem.ptEquiv J x) (JIdem.ofPt J y) := fun y => by
      rw [J.pPhi_pt, ← p, ← ex]; rfl
    have cp : ∀ P : JIdem J, OP2.std (g (JIdem.ptEquiv J x)) (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g P.compl) =
        1 - OP2.std (g (JIdem.ptEquiv J x)) (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g P) := fun P => by
      have h1 := OP2.std_transition.add (g (JIdem.ptEquiv J x)) (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g P)
      have h2 : Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g P.compl = _ := e.perp P
      rw [h2]; linarith
    have z : OP2.std (g (JIdem.ptEquiv J x)) (Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g (JIdem.zero J)) = 0 := by
      have : Ortho.IsPlane.ext (JIdem.ortho J) OP2.plane.lat g (JIdem.zero J) = ⊥ := e.bot
      rw [this, OP2.std_transition.zero_iff, OP2.plane.lat.perp_bot]; exact le_top
    rcases P.cases with h | ⟨y, h⟩ | ⟨y, h⟩ | h
    · rw [h, z, J.pPhi_zero]
    · rw [h, pt]
    · rw [h, cp, pt, J.pPhi_compl]
    · rw [h, cp, z, J.pPhi_compl, J.pPhi_zero]
  refine ⟨by rw [← eq]; exact t, _, fun x => ⟨_, e.atom hJ hO x⟩, e, fun _ => rfl, fun x P => (congrFun (congrFun eq x) P).symm⟩

end JData

end ChainLaw
