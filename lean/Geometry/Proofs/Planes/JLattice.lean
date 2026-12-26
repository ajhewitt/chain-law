import Geometry.Proofs.Planes.JIdem
import Shared.Plane.TableOf

/-!
# The octonion planes of Hermitian type, as lattices of idempotents

The idempotents of `H₃(C, Γ)`, with `P ≤ R` when `P ∘ R = P` and with `P^⊥ = 1 - P`, are a lattice with an
orthocomplement, isomorphic to the lattice of the plane of `Geometry/Proofs/Planes/JPlane.lean`; its points are the
idempotents of trace one and its lines are those of trace two.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

namespace JData

variable (J : JData F C)

theorem two_ne_one : (2 : F) ≠ 1 := fun h => one_ne_zero (α := F) (by linear_combination h)

/-- the trace form at a point and `1` minus a point -/
theorem tr_mat_compl (x y : JPt C) : J.tr (J.jordan (J.mat x) (J.id3 - J.mat y)) = 1 - J.tr (J.jordan (J.mat x) (J.mat y)) := by
  rw [J.jordan_sub, J.jordan_id, J.tr_sub, J.mat_tr]

theorem tr_self (x : JPt C) : J.tr (J.jordan (J.mat x) (J.mat x)) = 1 := by rw [J.mat_idem, J.mat_tr]

theorem tr_zero_iff (x y : JPt C) : J.tr (J.jordan (J.mat x) (J.mat y)) = 0 ↔ J.E x y = 0 := by
  rw [J.tr_mat, div_eq_zero_iff, or_iff_left (mul_ne_zero (J.q_ne x) (J.q_ne y))]

theorem jordan_orth_iff (x y : JPt C) : J.jordan (J.mat x) (J.mat y) = 0 ↔ J.E x y = 0 :=
  ⟨fun h => (J.tr_zero_iff x y).1 (by rw [h, J.tr_zero]), J.jordan_orth⟩

/-- a point below a point is that point -/
theorem jordan_pt_iff (x y : JPt C) : J.jordan (J.mat x) (J.mat y) = J.mat x ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h, J.mat_idem]⟩
  -- every point orthogonal to `y` is orthogonal to `x`
  have key : ∀ z, J.E z y = 0 → J.E z x = 0 := by
    intro z hz
    rw [← J.tr_zero_iff, ← h, J.jordan_symm (J.mat x), ← J.tr_assoc, J.jordan_orth hz, J.jordan_symm, J.jordan_zero, J.tr_zero]
  by_contra xy
  obtain ⟨u, v, uv, hu, hv⟩ : ∃ u v, u ≠ v ∧ J.E u y = 0 ∧ J.E v y = 0 := by
    obtain ⟨u, v, w, uv, -, -, hu, hv, -⟩ := J.plane.three_on y
    exact ⟨u, v, uv, hu, hv⟩
  have e1 := J.plane.unique uv (J.plane.symm hu) (J.plane.symm hv)
  have e2 := J.plane.unique uv (J.plane.symm (key u hu)) (J.plane.symm (key v hv))
  exact xy (e2.trans e1.symm)

theorem mat_inj {x y : JPt C} (h : J.mat x = J.mat y) : x = y := (J.jordan_pt_iff x y).1 (by rw [← h, J.mat_idem])

theorem mat_ne_zero (x : JPt C) : J.mat x ≠ 0 := fun h => one_ne_zero (α := F) (by rw [← J.mat_tr x, h, J.tr_zero])

/-- the idempotent of an element of the plane -/
def toIdem : J.plane.Lat → JIdem J
  | .bot => JIdem.zero J
  | .pt x => JIdem.ofPt J x
  | .ln x => (JIdem.ofPt J x).compl
  | .top => (JIdem.zero J).compl

theorem compl_zero : (JIdem.zero J).compl.x = J.id3 := by show J.id3 - 0 = _; rw [sub_zero]

/-- **The order of the plane is `P ∘ R = P`.** -/
theorem toIdem_le (P R : J.plane.Lat) : P ≤ R ↔ J.jordan (J.toIdem P).x (J.toIdem R).x = (J.toIdem P).x := by
  have T := J.two
  cases P with
  | bot =>
    refine iff_of_true (J.plane.bot_le' _) ?_
    show J.jordan 0 _ = 0
    rw [J.jordan_symm, J.jordan_zero]
  | pt x =>
    cases R with
    | bot =>
      refine iff_of_false id fun h => J.mat_ne_zero x ?_
      have h : J.jordan (J.mat x) 0 = J.mat x := h
      rw [← h, J.jordan_zero]
    | pt y => exact (J.jordan_pt_iff x y).symm
    | ln y =>
      show J.E x y = 0 ↔ J.jordan (J.mat x) (J.id3 - J.mat y) = J.mat x
      rw [J.jordan_sub, J.jordan_id, sub_eq_self, J.jordan_orth_iff]
    | top =>
      refine iff_of_true (J.plane.le_top' _) ?_
      show J.jordan (J.mat x) (JIdem.zero J).compl.x = J.mat x
      rw [J.compl_zero, J.jordan_id]
  | ln x =>
    cases R with
    | bot =>
      refine iff_of_false id fun h => ?_
      have h : J.jordan (J.id3 - J.mat x) 0 = J.id3 - J.mat x := h
      rw [J.jordan_zero] at h
      have := congrArg J.tr h
      rw [J.tr_zero, J.tr_sub, J.tr_id, J.mat_tr] at this
      exact T (by linear_combination -this)
    | pt y =>
      refine iff_of_false id fun h => ?_
      have h : J.jordan (J.id3 - J.mat x) (J.mat y) = J.id3 - J.mat x := h
      rw [J.sub_jordan, J.jordan_symm J.id3, J.jordan_id] at h
      -- a point orthogonal to both
      obtain ⟨z, zx, zy⟩ : ∃ z, J.E z x = 0 ∧ J.E z y = 0 := by
        by_cases k : x = y
        · obtain ⟨u, -, -, -, -, -, hu, -, -⟩ := J.plane.three_on y
          exact ⟨u, by rw [k]; exact hu, hu⟩
        · exact ⟨_, J.plane.left k, J.plane.right k⟩
      have := congrArg (fun M => J.tr (J.jordan (J.mat z) M)) h
      beta_reduce at this
      rw [J.jordan_sub, J.tr_sub, ← J.tr_assoc (J.mat z), J.jordan_orth zx, J.jordan_orth zy, J.jordan_symm 0, J.jordan_zero, J.tr_zero, J.tr_mat_compl,
        J.jordan_orth zx, J.tr_zero] at this
      exact one_ne_zero (α := F) (by linear_combination -this)
    | ln y =>
      show x = y ↔ J.jordan (J.id3 - J.mat x) (J.id3 - J.mat y) = J.id3 - J.mat x
      rw [J.jordan_sub, J.jordan_id, sub_eq_self, J.sub_jordan, J.jordan_symm J.id3, J.jordan_id, sub_eq_zero]
      constructor
      · intro h; rw [h, J.mat_idem]
      · intro h; exact ((J.jordan_pt_iff y x).1 (by rw [J.jordan_symm]; exact h.symm)).symm
    | top =>
      refine iff_of_true (J.plane.le_top' _) ?_
      show J.jordan _ (JIdem.zero J).compl.x = _
      rw [J.compl_zero, J.jordan_id]
  | top =>
    have e : ∀ X, J.jordan (JIdem.zero J).compl.x X = X := fun X => by rw [J.compl_zero, J.jordan_symm, J.jordan_id]
    show _ ↔ J.jordan (JIdem.zero J).compl.x _ = (JIdem.zero J).compl.x
    rw [e, J.compl_zero]
    cases R with
    | bot =>
      refine iff_of_false id fun h => ?_
      -- `1 ≠ 0`, by the entry in the corner
      have := congrFun (congrFun (h : (0 : Fin 3 → Fin 3 → C) = J.id3) 0) 0
      exact J.one_ne this.symm
    | pt y =>
      refine iff_of_false id fun h => ?_
      have h : J.mat y = J.id3 := h
      have := congrArg J.tr h
      rw [J.mat_tr, J.tr_id] at this
      exact T (by linear_combination -this)
    | ln y =>
      refine iff_of_false id fun h => J.mat_ne_zero y ?_
      have h : J.id3 - J.mat y = J.id3 := h
      rwa [sub_eq_self] at h
    | top => exact iff_of_true (J.plane.le_top' _) J.compl_zero

theorem toIdem_bij : Function.Bijective J.toIdem := by
  refine ⟨fun P R h => le_antisymm ((J.toIdem_le P R).2 (by rw [← h, (J.toIdem P).idem])) ((J.toIdem_le R P).2 (by rw [h, (J.toIdem R).idem])), fun X => ?_⟩
  rcases X.cases with h | ⟨y, h⟩ | ⟨y, h⟩ | h
  · exact ⟨.bot, h.symm⟩
  · exact ⟨.pt y, h.symm⟩
  · exact ⟨.ln y, h.symm⟩
  · exact ⟨.top, h.symm⟩

/-- the elements of the plane and the idempotents -/
def idemEquiv : J.plane.Lat ≃ JIdem J := Equiv.ofBijective _ J.toIdem_bij

end JData

/-! ### The lattice -/

namespace JIdem

variable {J : JData F C}

/-- `P ≤ R` when `P ∘ R = P` -/
instance : LE (JIdem J) := ⟨fun P R => J.jordan P.x R.x = P.x⟩

theorem le_def (P R : JIdem J) : P ≤ R ↔ J.jordan P.x R.x = P.x := Iff.rfl

theorem equiv_le (P R : JIdem J) : J.idemEquiv.symm P ≤ J.idemEquiv.symm R ↔ P ≤ R := by
  rw [J.toIdem_le]
  have e : ∀ P, J.toIdem (J.idemEquiv.symm P) = P := J.idemEquiv.apply_symm_apply
  rw [e, e]; exact Iff.rfl

theorem equiv_le' (P R : J.plane.Lat) : J.idemEquiv P ≤ J.idemEquiv R ↔ P ≤ R := (J.toIdem_le P R).symm

/-- **The idempotents are a lattice** for the order `P ∘ R = P`. -/
instance : Lattice (JIdem J) where
  le_refl P := P.idem
  le_trans P Q R h1 h2 := (equiv_le P R).1 (le_trans ((equiv_le P Q).2 h1) ((equiv_le Q R).2 h2))
  le_antisymm P Q h1 h2 := J.idemEquiv.symm.injective (le_antisymm ((equiv_le P Q).2 h1) ((equiv_le Q P).2 h2))
  sup P Q := J.idemEquiv (J.idemEquiv.symm P ⊔ J.idemEquiv.symm Q)
  inf P Q := J.idemEquiv (J.idemEquiv.symm P ⊓ J.idemEquiv.symm Q)
  le_sup_left P Q := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact le_sup_left)
  le_sup_right P Q := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact le_sup_right)
  sup_le P Q R h1 h2 := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact sup_le ((equiv_le _ _).2 h1) ((equiv_le _ _).2 h2))
  inf_le_left P Q := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact inf_le_left)
  inf_le_right P Q := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact inf_le_right)
  le_inf P Q R h1 h2 := (equiv_le _ _).1 (by rw [Equiv.symm_apply_apply]; exact le_inf ((equiv_le _ _).2 h1) ((equiv_le _ _).2 h2))

instance : BoundedOrder (JIdem J) where
  top := (zero J).compl
  bot := zero J
  le_top P := by show J.jordan P.x (zero J).compl.x = P.x; rw [J.compl_zero, J.jordan_id]
  bot_le P := by show J.jordan 0 P.x = 0; rw [J.jordan_symm, J.jordan_zero]

end JIdem

end ChainLaw
