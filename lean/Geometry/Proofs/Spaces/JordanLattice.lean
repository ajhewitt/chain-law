import Geometry.Proofs.Spaces.JordanSpectral
import Shared.Words.Lattices

/-!
# The lattice of idempotents of a Euclidean Jordan algebra

The rules of Peirce that are needed, and the lattice: `P ≤ Q` means `P ∘ Q = P`, and `P^⊥ = 1 - P`.  It is
orthomodular and atomistic, and its points are the minimal idempotents.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Polynomial

namespace ChainLaw

namespace EuclideanJordan

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : EuclideanJordan V)

/-! ### The rules of Peirce -/

section peirce

variable {J} {P : V} (hP : J.mul P P = P)

include hP

/-- the multiplications by `x` and by `P` commute, if `P ∘ x = x` or `P ∘ x = 0` -/
theorem peirce_comm {x : V} (h : J.mul P x = x ∨ J.mul P x = 0) (v : V) : J.mul x (J.mul P v) = J.mul P (J.mul x v) := by
  have k := J.lin1 P x v
  rw [hP] at k
  rcases h with h | h <;> rw [h] at k
  · linear_combination (norm := module) -k
  · rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at k
    linear_combination (norm := module) k

/-- `2 L_P³ = 3 L_P² - L_P` -/
theorem cubic (v : V) : (2 : ℝ) • J.mul P (J.mul P (J.mul P v)) = (3 : ℝ) • J.mul P (J.mul P v) - J.mul P v := by
  have k := J.op P P P v
  rw [hP, hP] at k
  linear_combination (norm := module) k

/-- the parts for the eigenvalues one and zero annihilate each other -/
theorem mul_eq_zero {x y : V} (hx : J.mul P x = x) (hy : J.mul P y = 0) : J.mul x y = 0 := by
  have h1 := peirce_comm hP (.inl hx) y
  have h2 := peirce_comm hP (.inr hy) x
  rw [hy, map_zero] at h1
  rw [hx] at h2
  rw [J.comm x y, h2, J.comm y x, ← h1]

/-- the multiplication by an idempotent is positive -/
theorem inner_mul (v : V) : ⟪J.mul P v, v⟫_ℝ = ‖J.mul P v‖ ^ 2 + 4 * ‖J.mul P v - J.mul P (J.mul P v)‖ ^ 2 := by
  have c := cubic hP
  have s : ∀ a b, ⟪J.mul P a, b⟫_ℝ = ⟪a, J.mul P b⟫_ℝ := J.symmetric P
  have e1 : ⟪J.mul P v, J.mul P v⟫_ℝ = ⟪J.mul P (J.mul P v), v⟫_ℝ := (s _ _).symm
  have e2 : 2 * ⟪J.mul P v, J.mul P (J.mul P v)⟫_ℝ = 3 * ⟪J.mul P (J.mul P v), v⟫_ℝ - ⟪J.mul P v, v⟫_ℝ := by
    have := congrArg (fun w => ⟪w, v⟫_ℝ) (c v)
    simp only [inner_sub_left, real_inner_smul_left] at this
    rw [← this, s, real_inner_comm, s]
  have e3 : 2 * ⟪J.mul P (J.mul P v), J.mul P (J.mul P v)⟫_ℝ = 3 * ⟪J.mul P v, J.mul P (J.mul P v)⟫_ℝ - ⟪J.mul P (J.mul P v), v⟫_ℝ := by
    have := congrArg (fun w => ⟪w, J.mul P v⟫_ℝ) (c v)
    simp only [inner_sub_left, real_inner_smul_left] at this
    rw [s (J.mul P (J.mul P v)) (J.mul P v)] at this
    rw [this, real_inner_comm (J.mul P v), e1]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e1]
  linarith

theorem inner_mul_nonneg (v : V) : 0 ≤ ⟪J.mul P v, v⟫_ℝ := by rw [inner_mul hP]; positivity

theorem mul_eq_zero_of_inner {v : V} (h : ⟪J.mul P v, v⟫_ℝ = 0) : J.mul P v = 0 := by
  rw [inner_mul hP] at h
  have h1 : ‖J.mul P v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖J.mul P v‖, sq_nonneg ‖J.mul P v - J.mul P (J.mul P v)‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

theorem compl_idem : J.mul (J.one - P) (J.one - P) = J.one - P := by
  simp only [map_sub, LinearMap.sub_apply, J.one_mul, J.mul_one, hP]; abel

end peirce

theorem inner_one (a b : V) : ⟪a, b⟫_ℝ = ⟪J.mul a b, J.one⟫_ℝ := by rw [J.assoc, J.mul_one, real_inner_comm]

variable {J}

theorem inner_idem {P K : V} (hP : J.mul P P = P) : ⟪P, K⟫_ℝ = ⟪J.mul K P, P⟫_ℝ := by
  rw [J.assoc, J.comm K P, ← J.assoc, hP]

theorem inner_idem_nonneg {P K : V} (hP : J.mul P P = P) (hK : J.mul K K = K) : 0 ≤ ⟪P, K⟫_ℝ := by
  rw [inner_idem hP]; exact inner_mul_nonneg hK P

theorem mul_idem_eq_zero {P K : V} (hP : J.mul P P = P) (hK : J.mul K K = K) (h : ⟪P, K⟫_ℝ = 0) : J.mul K P = 0 := by
  rw [inner_idem hP] at h; exact mul_eq_zero_of_inner hK h

variable (J)

/-- **the calculus and the parts of an idempotent**: if `T ∘ a = a`, the functions that vanish at zero stay in
    the part of `T` -/
theorem calculus_part [FiniteDimensional ℝ V] (a : V) : ∃ (S : Finset ℝ) (F : (ℝ → ℝ) →ₗ[ℝ] V), (∀ r s, J.mul (F r) (F s) = F (r * s)) ∧ F 1 = J.one ∧ F id = a ∧
    (∀ r s : ℝ → ℝ, (∀ μ ∈ S, r μ = s μ) → F r = F s) ∧ ∀ T, J.mul T T = T → J.mul T a = a → ∀ r : ℝ → ℝ, r 0 = 0 → J.mul T (F r) = F r := by
  classical
  obtain ⟨S, F, mul, one, id', ext, pol⟩ := J.calculus a
  refine ⟨S, F, mul, one, id', ext, ?_⟩
  intro T hT ha r r0
  have e : r = (fun x => r x / x) * id := by
    funext x
    by_cases x0 : x = 0
    · rw [x0, Pi.mul_apply, r0, id, mul_zero]
    · rw [Pi.mul_apply, id, div_mul_cancel₀ _ x0]
  obtain ⟨p, hp⟩ := pol fun x => r x / x
  have e1 : F r = Polynomial.aeval (J.mul a : Module.End ℝ V) p a := by
    have h1 := comm_aeval (T := J.mul a) (a := a) (fun _ => rfl) p J.one
    rw [J.mul_one] at h1
    conv_lhs => rw [e]
    rw [← mul, id', J.comm, hp]; exact h1
  rw [e1, comm_aeval (T := J.mul T) (a := a) (fun v => (peirce_comm hT (.inl ha) v).symm), ha]

/-- **the support** of an element: the least idempotent `R` with `R ∘ a = a` -/
theorem exists_supp [FiniteDimensional ℝ V] (a : V) : ∃ R, J.mul R R = R ∧ J.mul R a = a ∧ ∀ T, J.mul T T = T → J.mul T a = a → J.mul T R = R := by
  classical
  obtain ⟨S, F, mul, one, id', -, key⟩ := J.calculus_part a
  let r : ℝ → ℝ := fun x => if x = 0 then 0 else 1
  refine ⟨F r, ?_, ?_, fun T hT ha => key T hT ha r (if_pos rfl)⟩
  · rw [mul]; congr 1; funext x
    show r x * r x = r x
    by_cases x0 : x = 0
    · simp only [r, if_pos x0, mul_zero]
    · simp only [r, if_neg x0, _root_.mul_one]
  · conv_lhs => rw [← id']
    rw [mul]
    conv_rhs => rw [← id']
    congr 1; funext x
    show r x * x = x
    by_cases x0 : x = 0
    · rw [x0, mul_zero]
    · simp only [r, if_neg x0, _root_.one_mul]

/-! ### The lattice -/

namespace Idem

variable {J}

instance : PartialOrder J.Idem where
  le P Q := J.mul P.1 Q.1 = P.1
  le_refl P := P.2
  le_trans P Q R h h' := by
    have h : J.mul P.1 Q.1 = P.1 := h
    have h' : J.mul Q.1 R.1 = Q.1 := h'
    have := mul_eq_zero Q.2 (x := P.1) (y := J.one - R.1) (by rw [J.comm]; exact h) (by rw [map_sub, J.mul_one, h', sub_self])
    rw [map_sub, J.mul_one, sub_eq_zero] at this
    exact this.symm
  le_antisymm P Q h h' := by
    have h : J.mul P.1 Q.1 = P.1 := h
    have h' : J.mul Q.1 P.1 = Q.1 := h'
    exact Subtype.ext (by rw [← h, J.comm, h'])

theorem le_iff {P Q : J.Idem} : P ≤ Q ↔ J.mul P.1 Q.1 = P.1 := Iff.rfl

/-- the complement -/
def compl (P : J.Idem) : J.Idem := ⟨J.one - P.1, compl_idem P.2⟩

theorem compl_compl (P : J.Idem) : P.compl.compl = P := Subtype.ext (sub_sub_cancel _ _)

theorem le_compl {P Q : J.Idem} : P ≤ Q.compl ↔ J.mul P.1 Q.1 = 0 := by
  show J.mul P.1 (J.one - Q.1) = P.1 ↔ _
  rw [map_sub, J.mul_one, sub_eq_self]

theorem compl_anti {P Q : J.Idem} (h : P ≤ Q) : Q.compl ≤ P.compl := by
  have h : J.mul P.1 Q.1 = P.1 := h
  rw [le_compl]
  show J.mul (J.one - Q.1) P.1 = 0
  rw [J.comm, map_sub, J.mul_one, h, sub_self]

variable [FiniteDimensional ℝ V]

/-- the join -/
def join (P Q : J.Idem) : J.Idem := ⟨(J.exists_supp (P.1 + Q.1)).choose, (J.exists_supp (P.1 + Q.1)).choose_spec.1⟩

theorem join_spec (P Q : J.Idem) : J.mul (join P Q).1 (P.1 + Q.1) = P.1 + Q.1 ∧ ∀ T, J.mul T T = T → J.mul T (P.1 + Q.1) = P.1 + Q.1 → J.mul T (join P Q).1 = (join P Q).1 :=
  (J.exists_supp (P.1 + Q.1)).choose_spec.2

theorem le_join (P Q : J.Idem) : P ≤ join P Q ∧ Q ≤ join P Q := by
  set R := join P Q with hR
  have h := (join_spec P Q).1
  have K := R.compl.2
  have z : ⟪P.1, R.compl.1⟫_ℝ + ⟪Q.1, R.compl.1⟫_ℝ = 0 := by
    rw [← inner_add_left, J.inner_one]
    show ⟪J.mul (P.1 + Q.1) (J.one - R.1), J.one⟫_ℝ = 0
    rw [map_sub, J.mul_one, J.comm _ R.1, h, sub_self, inner_zero_left]
  have p := inner_idem_nonneg P.2 K
  have q := inner_idem_nonneg Q.2 K
  have key : ∀ T : J.Idem, ⟪T.1, R.compl.1⟫_ℝ = 0 → T ≤ R := fun T hT => by
    have := mul_idem_eq_zero T.2 K hT
    rw [J.comm] at this
    have := le_compl.2 this
    rwa [compl_compl] at this
  exact ⟨key P (by linarith), key Q (by linarith)⟩

theorem join_le {P Q R : J.Idem} (h : P ≤ R) (h' : Q ≤ R) : join P Q ≤ R := by
  have h : J.mul P.1 R.1 = P.1 := h
  have h' : J.mul Q.1 R.1 = Q.1 := h'
  have := (join_spec P Q).2 R.1 R.2 (by rw [map_add, J.comm R.1, J.comm R.1, h, h'])
  exact (J.comm _ _).trans this

instance : Lattice J.Idem where
  sup := join
  inf P Q := (join P.compl Q.compl).compl
  le_sup_left P Q := (le_join P Q).1
  le_sup_right P Q := (le_join P Q).2
  sup_le _ _ _ := join_le
  inf_le_left P Q := by have := compl_anti (le_join P.compl Q.compl).1; rwa [compl_compl] at this
  inf_le_right P Q := by have := compl_anti (le_join P.compl Q.compl).2; rwa [compl_compl] at this
  le_inf P Q R h h' := by have := compl_anti (join_le (compl_anti h) (compl_anti h')); rwa [compl_compl] at this

instance : BoundedOrder J.Idem where
  top := ⟨J.one, J.one_mul _⟩
  bot := ⟨0, map_zero _⟩
  le_top P := J.mul_one P.1
  bot_le P := by show J.mul 0 P.1 = 0; rw [map_zero, LinearMap.zero_apply]

theorem coe_top : (⊤ : J.Idem).1 = J.one := rfl
theorem coe_bot : (⊥ : J.Idem).1 = 0 := rfl

/-- **`P^⊥ = 1 - P`** -/
def ortho : Ortho J.Idem where
  perp := compl
  anti := compl_anti
  invol := compl_compl
  disj P := by
    refine le_bot_iff.1 ?_
    set X := P ⊓ P.compl with hX
    have h1 : J.mul X.1 P.1 = X.1 := (inf_le_left : X ≤ P)
    have h2 := le_compl.1 (inf_le_right : X ≤ P.compl)
    show J.mul X.1 0 = X.1
    rw [map_zero, ← h1, h2]

theorem coe_perp (P : J.Idem) : (ortho.perp P).1 = J.one - P.1 := rfl

theorem le_perp {P Q : J.Idem} : P ≤ ortho.perp Q ↔ J.mul P.1 Q.1 = 0 := le_compl

/-- orthogonal idempotents add up to their join -/
theorem coe_sup {P Q : J.Idem} (h : P ≤ ortho.perp Q) : (P ⊔ Q).1 = P.1 + Q.1 := by
  have o := le_perp.1 h
  have o' : J.mul Q.1 P.1 = 0 := (J.comm _ _).trans o
  let R : J.Idem := ⟨P.1 + Q.1, by simp only [map_add, LinearMap.add_apply, P.2, Q.2, o, o']; abel⟩
  have h1 : P ⊔ Q ≤ R := sup_le (by show J.mul P.1 (P.1 + Q.1) = P.1; rw [map_add, P.2, o, add_zero]) (by show J.mul Q.1 (P.1 + Q.1) = Q.1; rw [map_add, Q.2, o', zero_add])
  have h2 : R ≤ P ⊔ Q := by
    have p : J.mul P.1 (P ⊔ Q).1 = P.1 := (le_sup_left : P ≤ P ⊔ Q)
    have q : J.mul Q.1 (P ⊔ Q).1 = Q.1 := (le_sup_right : Q ≤ P ⊔ Q)
    show J.mul (P.1 + Q.1) (P ⊔ Q).1 = P.1 + Q.1
    rw [map_add, LinearMap.add_apply, p, q]
  have e : P ⊔ Q = R := le_antisymm h1 h2
  rw [e]

/-- **the lattice is orthomodular** -/
theorem modular : (ortho (J := J)).Modular := by
  intro P Q h
  have o := le_perp.1 h
  refine le_antisymm ?_ (le_inf le_sup_right h)
  set X := (P ⊔ Q) ⊓ ortho.perp P with hX
  have h1 : J.mul X.1 (P ⊔ Q).1 = X.1 := (inf_le_left : X ≤ P ⊔ Q)
  have h2 := le_perp.1 (inf_le_right : X ≤ ortho.perp P)
  rw [coe_sup (le_perp.2 ((J.comm _ _).trans o)), map_add, h2, zero_add] at h1
  exact h1

/-- the difference of comparable idempotents -/
def diff {P Q : J.Idem} (h : P ≤ Q) : J.Idem := ⟨Q.1 - P.1, by
  have h : J.mul P.1 Q.1 = P.1 := h
  simp only [map_sub, LinearMap.sub_apply, P.2, Q.2, h, J.comm Q.1 P.1]; abel⟩

theorem diff_perp {P Q : J.Idem} (h : P ≤ Q) : diff h ≤ ortho.perp P := by
  have h : J.mul P.1 Q.1 = P.1 := h
  rw [le_perp]; show J.mul (Q.1 - P.1) P.1 = 0
  rw [map_sub, LinearMap.sub_apply, J.comm, h, P.2, sub_self]

theorem diff_le {P Q : J.Idem} (h : P ≤ Q) : diff h ≤ Q := by
  have h : J.mul P.1 Q.1 = P.1 := h
  show J.mul (Q.1 - P.1) Q.1 = Q.1 - P.1
  rw [map_sub, LinearMap.sub_apply, Q.2, h]

/-! ### Points -/

/-- the elements with `P ∘ v = v` -/
def part (P : J.Idem) : Submodule ℝ V := LinearMap.eqLocus (J.mul P.1) LinearMap.id

theorem mem_part {P : J.Idem} {v : V} : v ∈ P.part ↔ J.mul P.1 v = v := Iff.rfl

theorem part_mono {P Q : J.Idem} (h : P ≤ Q) : P.part ≤ Q.part := fun v hv => by
  have h : J.mul P.1 Q.1 = P.1 := h
  have := mul_eq_zero P.2 (x := v) (y := J.one - Q.1) hv (by rw [map_sub, J.mul_one, h, sub_self])
  rw [map_sub, J.mul_one, sub_eq_zero] at this
  exact (J.comm _ _).trans this.symm

instance : WellFoundedLT J.Idem := by
  have : StrictMono fun P : J.Idem => Module.finrank ℝ P.part := fun P Q h => by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (part_mono h.le) fun e => h.ne ?_)
    have : Q.1 ∈ P.part := by rw [e]; exact Q.2
    exact Subtype.ext (((J.comm _ _).trans this).symm.trans (by have h : J.mul P.1 Q.1 = P.1 := h.le; rw [J.comm, h])).symm
  exact this.wellFoundedLT

/-- below every idempotent that is not zero there is a minimal one -/
theorem exists_point {P : J.Idem} (h : P ≠ ⊥) : ∃ x : Point J.Idem, x.1 ≤ P := by
  have : IsAtomic J.Idem := isAtomic_of_orderBot_wellFounded_lt wellFounded_lt
  obtain ⟨x, hx, le⟩ := (IsAtomic.eq_bot_or_exists_atom_le P).resolve_left h
  exact ⟨⟨x, hx⟩, le⟩

/-- **every idempotent is a sum of points that exclude one another** -/
theorem exists_points (P : J.Idem) : ∃ s : Finset (Point J.Idem), (∀ x ∈ s, ∀ y ∈ s, x ≠ y → J.mul x.1.1 y.1.1 = 0) ∧ (∀ x ∈ s, x.1 ≤ P) ∧ ∑ x ∈ s, x.1.1 = P.1 := by
  classical
  induction P using WellFoundedLT.induction with
  | ind P ih =>
    by_cases h : P = ⊥
    · exact ⟨∅, by simp, by simp, by rw [h]; rfl⟩
    · obtain ⟨x, hx⟩ := exists_point h
      have lt : diff hx < P := lt_of_le_of_ne (diff_le hx) fun e => x.2.1 (Subtype.ext (by
        have := congrArg Subtype.val e
        have this : P.1 - x.1.1 = P.1 := this
        rwa [sub_eq_self] at this))
      obtain ⟨s, h1, h2, h3⟩ := ih _ lt
      have o : ∀ y ∈ s, J.mul y.1.1 x.1.1 = 0 := fun y hy => le_perp.1 ((h2 y hy).trans (diff_perp hx))
      have nm : x ∉ s := fun k => x.2.1 (Subtype.ext (by have := o x k; rwa [x.1.2] at this))
      refine ⟨insert x s, ?_, ?_, ?_⟩
      · intro y hy z hz yz
        rcases Finset.mem_insert.1 hy with e | hy' <;> rcases Finset.mem_insert.1 hz with e' | hz'
        · exact absurd (e.trans e'.symm) yz
        · rw [e, J.comm]; exact o z hz'
        · rw [e']; exact o y hy'
        · exact h1 y hy' z hz' yz
      · intro y hy
        rcases Finset.mem_insert.1 hy with e | hy'
        · rw [e]; exact hx
        · exact (h2 y hy').trans (diff_le hx)
      · rw [Finset.sum_insert nm, h3]; exact add_sub_cancel _ _

/-- **the lattice is atomistic** -/
theorem atomistic (P Q : J.Idem) (h : ∀ x : Point J.Idem, x.1 ≤ P → x.1 ≤ Q) : P ≤ Q := by
  obtain ⟨s, -, h2, h3⟩ := P.exists_points
  show J.mul P.1 Q.1 = P.1
  rw [← h3, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x hx => h x (h2 x hx)

end Idem

end EuclideanJordan

end ChainLaw
