import Shared.Plane.HermPlane
import Shared.Plane.Kinds
import Shared.Plane.OctPlane
import Shared.Plane.TableOf

/-!
# Transition probabilities on orthocomplemented projective planes

`Geometry.planes`, by way of tables (`Shared/Table/Table.lean`).  The classification of the tables with single
exclusion does all of it at once: no coordinates of the plane are used.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type*} [Lattice L'] [BoundedOrder L']

/-- **`p` is the restriction of `p'` along an embedding of the lattices.** -/
def Restricts (O : Ortho L) (p : Point L → L → ℝ) (O' : Ortho L') (p' : Point L' → L' → ℝ) : Prop :=
  ∃ (F : L → L') (f : Point L → Point L'), O.Emb O' F ∧ (∀ x, F x.1 = (f x).1) ∧
    ∀ x P, p x P = p' (f x) (F P)

/-- **A classical plane**: it embeds in `ℝP²`, `ℂP²`, `ℍP²` or `𝕆P²` -/
def Classical (O : Ortho L) : Prop :=
  (∃ F, O.Emb (std ℝ (Fin 3)).ortho F) ∨ (∃ F, O.Emb (std ℂ (Fin 3)).ortho F) ∨
    (∃ F, O.Emb (std ℍ (Fin 3)).ortho F) ∨ ∃ F, O.Emb OP2.plane.lat F

/-- **`p` is the restriction of a standard transition probability** -/
def IsStandard (O : Ortho L) (p : Point L → L → ℝ) : Prop :=
  O.Restricts p (std ℝ (Fin 3)).ortho (stdProb ℝ (Fin 3)) ∨
    O.Restricts p (std ℂ (Fin 3)).ortho (stdProb ℂ (Fin 3)) ∨
    O.Restricts p (std ℍ (Fin 3)).ortho (stdProb ℍ (Fin 3)) ∨
    O.Restricts p OP2.plane.lat OP2.std

theorem IsStandard.classical {O : Ortho L} {p : Point L → L → ℝ} (h : O.IsStandard p) :
    O.Classical := by
  rcases h with ⟨F, _, h, _⟩ | ⟨F, _, h, _⟩ | ⟨F, _, h, _⟩ | ⟨F, _, h, _⟩
  · exact Or.inl ⟨F, h⟩
  · exact Or.inr (Or.inl ⟨F, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨F, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨F, h⟩))

/-! ### Embeddings -/

namespace Emb

variable {O : Ortho L} {O' : Ortho L'} {F : L → L'} (e : O.Emb O' F)

include e

theorem bot : F ⊥ = ⊥ := by
  have := e.inf ⊥ (O.perp ⊥)
  rwa [O.disj, e.perp, O'.disj] at this

theorem top : F ⊤ = ⊤ := by
  rw [← O.perp_bot, e.perp, e.bot, O'.perp_bot]

theorem le_iff {P Q : L} : F P ≤ F Q ↔ P ≤ Q := by
  constructor
  · intro h
    have : F (P ⊓ Q) = F P := by rw [e.inf]; exact inf_eq_left.2 h
    exact inf_eq_left.1 (e.inj this)
  · intro h
    have : F (P ⊓ Q) = F P := by rw [inf_eq_left.2 h]
    rw [e.inf] at this
    exact inf_eq_left.1 this

theorem foot (x P : L) : F (O.foot x P) = O'.foot (F x) (F P) := by
  unfold Ortho.foot; rw [e.inf, e.sup, e.perp]

/-- points go to points -/
theorem atom (h : O.IsPlane) (h' : O'.IsPlane) (x : Point L) : IsAtom (F x.1) := by
  obtain ⟨y, -, xy, -⟩ := h.points.third (h.points.pole x x) x x
  obtain ⟨t, ht⟩ := h.points.exists_orth x
  have tx := h.points.ne_of_orth ht
  -- the line of `x` and `t` lies strictly between
  have l := h.join x.1 t.1 x.2 t.2 fun e => tx (Subtype.ext e.symm)
  have l1 : F x.1 < F (x.1 ⊔ t.1) := by
    refine lt_of_le_of_ne ((e.le_iff).2 le_sup_left) fun k => ?_
    have k := e.inj k
    exact h.not_both x.2 (by rw [k]; exact l)
  have l2 : F (x.1 ⊔ t.1) ≠ ⊤ := fun k => l.1 (e.inj (k.trans e.top.symm))
  rcases h'.rank (F x.1) with k | k | k | k
  · exact absurd (e.inj (k.trans e.bot.symm)) x.2.1
  · exact k
  · exact absurd (k.2 _ l1) l2
  · exact absurd (top_le_iff.1 (by rw [← k]; exact l1.le)) l2

/-- **A transition probability restricts to a part that is closed under `∨`, `∧` and `⊥`.** -/
theorem restrict (h : O.IsPlane) (h' : O'.IsPlane) {p' : Point L' → L' → ℝ}
    (hp : O'.IsTransition p') :
    O.IsTransition fun x P => p' ⟨F x.1, e.atom h h' x⟩ (F P) where
  nonneg x P := hp.nonneg _ _
  le_one x P := hp.le_one _ _
  one_iff x P := (hp.one_iff _ _).trans e.le_iff
  zero_iff x P := (hp.zero_iff _ _).trans (by rw [← e.perp]; exact e.le_iff)
  add x P := by rw [e.perp]; exact hp.add _ _
  chain x P Q hQ hx y hy := by
    refine hp.chain _ _ _ (e.le_iff.2 hQ) (fun k => hx ?_) _ ?_
    · rw [← e.perp] at k; exact e.le_iff.1 k
    · show F y.1 = _
      rw [hy, e.foot]

end Emb

/-- a classical plane carries a transition probability -/
theorem Classical.exists_transition {O : Ortho L} (h : O.IsPlane) (c : O.Classical) :
    ∃ p, O.IsTransition p := by
  rcases c with ⟨F, e⟩ | ⟨F, e⟩ | ⟨F, e⟩ | ⟨F, e⟩
  · exact ⟨_, e.restrict h (std_isPlane ℝ) stdProb_transition⟩
  · exact ⟨_, e.restrict h (std_isPlane ℂ) stdProb_transition⟩
  · exact ⟨_, e.restrict h (std_isPlane ℍ) stdProb_transition⟩
  · exact ⟨_, e.restrict h OP2.plane.isPlane OP2.std_transition⟩

/-! ### The main theorem -/

section

variable {O : Ortho L} (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p)

include h hp

/-- two transition probabilities that agree at the points agree -/
theorem IsPlane.prob_ext {p' : Point L → L → ℝ} (hp' : O.IsTransition p')
    (e : ∀ x y : Point L, p x y.1 = p' x y.1) (x : Point L) (P : L) : p x P = p' x P := by
  rcases h.cases P with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
  · rw [(hp.zero_iff x ⊥).2 (by rw [O.perp_bot]; exact le_top),
      (hp'.zero_iff x ⊥).2 (by rw [O.perp_bot]; exact le_top)]
  · exact e x y
  · rw [h.line_eq hp, h.line_eq hp', e]
  · rw [(hp.one_iff x ⊤).2 le_top, (hp'.one_iff x ⊤).2 le_top]

/-- from the points to the plane -/
theorem IsPlane.restricts {O' : Ortho L'} (h' : O'.IsPlane) {p' : Point L' → L' → ℝ}
    (hp' : O'.IsTransition p') {f : Point L → Point L'} (e : ∀ x y, p x y.1 = p' (f x) (f y).1) :
    O.Restricts p O' p' := by
  have inj : Function.Injective f := by
    intro x y k
    have h1 := e x y
    rw [k, (hp'.one_iff _ _).2 le_rfl] at h1
    exact point_le ((hp.one_iff _ _).1 h1)
  have orth : ∀ x y : Point L, x.1 ≤ O.perp y.1 ↔ (f x).1 ≤ O'.perp (f y).1 := fun x y => by
    rw [← hp.zero_iff, ← hp'.zero_iff, e]
  have E := h.ext_emb h' inj orth
  refine ⟨_, f, E, IsPlane.ext_pt, fun x P => ?_⟩
  have r := E.restrict h h' hp'
  have := h.prob_ext hp r (fun x y => by
    rw [e]
    congr 1
    · exact Subtype.ext (IsPlane.ext_pt x).symm
    · exact (IsPlane.ext_pt y).symm) x P
  rw [this]
  congr 1
  exact Subtype.ext (IsPlane.ext_pt x)

/-- **Every transition probability on an orthocomplemented projective plane is the restriction of a
    standard one.** -/
theorem IsPlane.standard : O.IsStandard p := by
  obtain ⟨T, hT⟩ := h.exists_table hp
  have orth : ∀ x y : Point L, T.p x y = 0 ↔ h.points.orth x y := fun x y => by
    rw [hT]; exact hp.zero_iff x y.1
  obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
  -- the probabilities of the three points add up to one
  have sum : ∀ x, T.p x a + T.p x b + T.p x c = 1 := by
    intro x
    by_contra k
    obtain ⟨le, -, ex⟩ := T.rem x [c, b, a] (T.triple ((orth _ _).2 (h.points.symm bc))
      ((orth _ _).2 (h.points.symm ac)) ((orth _ _).2 (h.points.symm ab)))
    obtain ⟨s, hs, -⟩ := ex (lt_of_le_of_ne le fun e => k (by
      simp only [Table.sum_cons, Table.sum_nil] at e; linarith))
    have sa := (orth _ _).1 (hs a (by simp))
    have sb := (orth _ _).1 (hs b (by simp))
    have sc := (orth _ _).1 (hs c (by simp))
    have nab := h.points.ne_of_orth ab
    have e1 := h.points.unique nab sa sb
    have e2 := h.points.unique nab (h.points.symm ac) (h.points.symm bc)
    rw [e1, ← e2] at sc
    exact h.points.irrefl _ sc
  have rays : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K],
      T.Rays K → O.Restricts p (std K (Fin 3)).ortho (stdProb K (Fin 3)) := by
    intro K _ _ _ _ ⟨H, _, _, _, R, ψ, V⟩
    obtain ⟨v, v1, v2, -⟩ := V.coords (a := ![a, b, c]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact (orth _ _).2 ab
        | exact (orth _ _).2 ac
        | exact (orth _ _).2 bc
        | exact (orth _ _).2 (h.points.symm ab)
        | exact (orth _ _).2 (h.points.symm ac)
        | exact (orth _ _).2 (h.points.symm bc)) (fun x => by
          rw [Fin.sum_univ_three]; exact sum x)
    have ne : ∀ x, v x ≠ 0 := fun x k => by
      have := v1 x
      rw [k] at this
      exact zero_ne_one (((std K (Fin 3)).zero_left _).symm.trans this)
    refine h.restricts hp (std_isPlane K) stdProb_transition (f := fun x => line K (v x) (ne x)) ?_
    intro x y
    rw [stdProb_line (ne x) (ne y) (v1 x) (v1 y), ← hT, ← v2]
    have : ‖(std K (Fin 3)).form (v y) (v x)‖ = ‖(std K (Fin 3)).form (v x) (v y)‖ := by
      rw [(std K (Fin 3)).symm (v x) (v y), Scalars.norm_star]
    rw [this]
  rcases T.kinds ((orth _ _).2 ab) ((orth _ _).2 ac) ((orth _ _).2 bc) with k | k | k | ⟨⟨Φ, hΦ⟩, -⟩
  · exact Or.inl (rays k)
  · exact Or.inr (Or.inl (rays k))
  · exact Or.inr (Or.inr (Or.inl (rays k)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    refine h.restricts hp OP2.plane.isPlane OP2.std_transition
      (f := fun x => OP2.plane.pointEquiv (Φ x)) fun x y => ?_
    rw [← hT, hΦ]
    show _ = OP2.table.p (OP2.plane.pointEquiv.symm (OP2.plane.pointEquiv (Φ x))) (Φ y)
    rw [Equiv.symm_apply_apply, OP2.table_p]

/-- **Every transition probability is symmetric.** -/
theorem IsPlane.symm (x y : Point L) : p x y.1 = p y x.1 := by
  have std_symm : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
      (x y : Point (Submodule Kᵐᵒᵖ (Fin 3 → K))), stdProb K (Fin 3) x y.1 = stdProb K (Fin 3) y x.1 := by
    intro K _ _ _ _ x y
    have b := (std_positive (K := K) (Fin 3)).exists_transition.choose_spec.1
    refine Herm.Fits.symm (H := std K (Fin 3)) (φ := RingHom.id K) ⟨Function.injective_id, ?_, ?_, ?_, b⟩ x y
    · exact Function.surjective_id.denseRange
    · exact std_positive _
    · intro v a hv; exact (std_positive (Fin 3)).star_eq hv a
  rcases h.standard hp with ⟨F, f, -, h1, h2⟩ | ⟨F, f, -, h1, h2⟩ | ⟨F, f, -, h1, h2⟩ | ⟨F, f, -, h1, h2⟩
  · rw [h2, h2, h1, h1, std_symm]
  · rw [h2, h2, h1, h1, std_symm]
  · rw [h2, h2, h1, h1, std_symm]
  · rw [h2, h2, h1, h1]
    obtain ⟨a, ha⟩ := PointPlane.exists_pt (f x)
    obtain ⟨b, hb⟩ := PointPlane.exists_pt (f y)
    rw [ha, hb]
    show OP2.table.p (OP2.plane.pointEquiv.symm _) b = OP2.table.p (OP2.plane.pointEquiv.symm _) a
    rw [PointPlane.symm_pt, PointPlane.symm_pt, OP2.table_p, OP2.table_p]
    unfold OP2.p
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => real_inner_comm _ _

end

/-- **`Geometry.planes`.**  An orthocomplemented projective plane carries a transition probability
    if and only if it is classical. -/
theorem IsPlane.main {O : Ortho L} (h : O.IsPlane) : (∃ p, O.IsTransition p) ↔ O.Classical :=
  ⟨fun ⟨_, hp⟩ => (h.standard hp).classical, fun c => c.exists_transition h⟩

end Ortho

end ChainLaw
