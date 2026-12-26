import Shared.Space.Coordinates
import Shared.Space.RealPart

/-!
# Extending an isometry from a dense set

An additive relation between two complete spaces that preserves lengths and has a dense domain and a dense
range is the graph of a part of an additive isometry of the spaces.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open RightMul

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)
variable {K' V' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K']
  [Scalars K'] [AddCommGroup V'] [Module K'ᵐᵒᵖ V'] {H' : Herm K' V'} (I' : H'.Inner)

omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem sub_smul' (v : V) (p q : K) : v <• p - v <• q = v <• (p - q) := by rw [MulOpposite.op_sub, sub_smul]

include I in
theorem len_neg (v : V) : H.len (-v) = H.len v := by
  have : -v = v <• (rk (-1) : K) := by
    have h : (rk (-1) : K) = -1 := by show algebraMap ℝ K _ = _; rw [map_neg, map_one]
    rw [h, MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]
  rw [this, len_smul I, rk_norm]; norm_num

include I in
theorem len_sub_le (u v w : V) : H.len (u - w) ≤ H.len (u - v) + H.len (v - w) := by
  have := len_add_le I (u - v) (v - w)
  rwa [sub_add_sub_cancel] at this

include I in
theorem len_sub_swap (u v : V) : H.len (u - v) = H.len (v - u) := by rw [← neg_sub, len_neg I]

include I in
theorem eq_of_len {u v : V} (h : ∀ ε > 0, H.len (u - v) ≤ ε) : u = v := by
  have : H.len (u - v) = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact h ε hε) (len_nonneg _)
  exact sub_eq_zero.1 ((len_zero I).1 this)

include I I' in
/-- **Extension of an isometry** -/
theorem extend (com : H.Complete) (com' : H'.Complete) {Q : V → V' → Prop}
    (add : ∀ {u u' v v'}, Q u u' → Q v v' → Q (u + v) (u' + v')) (neg : ∀ {v v'}, Q v v' → Q (-v) (-v'))
    (norm : ∀ {v v'}, Q v v' → H'.len v' = H.len v)
    (dom : ∀ v, ∀ ε > 0, ∃ h h', Q h h' ∧ H.len (v - h) < ε)
    (cod : ∀ v', ∀ ε > 0, ∃ h h', Q h h' ∧ H'.len (v' - h') < ε) :
    ∃ U : V → V', (∀ u v, U (u + v) = U u + U v) ∧ (∀ v, H'.len (U v) = H.len v) ∧
      (∀ h h', Q h h' → U h = h') ∧ Function.Surjective U := by
  have sub : ∀ {u u' v v'}, Q u u' → Q v v' → Q (u - v) (u' - v') := fun h h' => by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact add h (neg h')
  -- the closure of the relation
  let P : V → V' → Prop := fun v v' => ∀ ε > 0, ∃ h h', Q h h' ∧ H.len (v - h) < ε ∧ H'.len (v' - h') < ε
  have total : ∀ v, ∃ v', P v v' := by
    intro v
    choose s s' hs l using fun n : ℕ => dom v (1 / (n + 1)) (by positivity)
    obtain ⟨v', hv'⟩ := com' s' fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have e1 : H'.len (s' m - s' n) = H.len (s m - s n) := norm (sub (hs m) (hs n))
      have b : ∀ k, N ≤ k → (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) := fun k hk => by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have b1 := l m; have b2 := l n
      have := len_sub_le I (s m) v (s n)
      rw [e1]; rw [len_sub_swap I (s m) v] at this
      linarith [b m hm, b n hn]
    refine ⟨v', fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hv' ε hε
    obtain ⟨N', hN'⟩ := exists_nat_one_div_lt hε
    refine ⟨s (max N N'), s' (max N N'), hs _, (l _).trans_le ?_, ?_⟩
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
      have : (N' : ℝ) ≤ (max N N' : ℕ) := by exact_mod_cast le_max_right N N'
      linarith
    · rw [len_sub_swap I']; exact hN _ (le_max_left _ _)
  have total' : ∀ v', ∃ v, P v v' := by
    intro v'
    choose s s' hs l using fun n : ℕ => cod v' (1 / (n + 1)) (by positivity)
    obtain ⟨v, hv⟩ := com s fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have e1 : H'.len (s' m - s' n) = H.len (s m - s n) := norm (sub (hs m) (hs n))
      have b : ∀ k, N ≤ k → (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) := fun k hk => by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have b1 := l m; have b2 := l n
      have := len_sub_le I' (s' m) v' (s' n)
      rw [← e1]; rw [len_sub_swap I' (s' m) v'] at this
      linarith [b m hm, b n hn]
    refine ⟨v, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hv ε hε
    obtain ⟨N', hN'⟩ := exists_nat_one_div_lt hε
    refine ⟨s (max N N'), s' (max N N'), hs _, ?_, (l _).trans_le ?_⟩
    · rw [len_sub_swap I]; exact hN _ (le_max_left _ _)
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
      have : (N' : ℝ) ≤ (max N N' : ℕ) := by exact_mod_cast le_max_right N N'
      linarith
  have Padd : ∀ {u u' v v'}, P u u' → P v v' → P (u + v) (u' + v') := by
    intro u u' v v' h h' ε hε
    obtain ⟨a, a', q, b1, b2⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨c, c', q', b3, b4⟩ := h' (ε / 2) (half_pos hε)
    refine ⟨a + c, a' + c', add q q', ?_, ?_⟩
    · have := len_add_le I (u - a) (v - c)
      rw [show u - a + (v - c) = u + v - (a + c) by abel] at this; linarith
    · have := len_add_le I' (u' - a') (v' - c')
      rw [show u' - a' + (v' - c') = u' + v' - (a' + c') by abel] at this; linarith
  have Pneg : ∀ {v v'}, P v v' → P (-v) (-v') := by
    intro v v' h ε hε
    obtain ⟨a, a', q, b1, b2⟩ := h ε hε
    refine ⟨-a, -a', neg q, ?_, ?_⟩
    · rw [show -v - -a = -(v - a) by abel, len_neg I]; exact b1
    · rw [show -v' - -a' = -(v' - a') by abel, len_neg I']; exact b2
  have Pnorm : ∀ {v v'}, P v v' → H'.len v' = H.len v := by
    intro v v' h
    have key : ∀ ε > 0, |H'.len v' - H.len v| ≤ 2 * ε := by
      intro ε hε
      obtain ⟨a, a', q, b1, b2⟩ := h ε hε
      have e1 := norm q
      have c1 := len_add_le I (v - a) a
      have c2 := len_add_le I (a - v) v
      have c3 := len_add_le I' (v' - a') a'
      have c4 := len_add_le I' (a' - v') v'
      rw [sub_add_cancel] at c1 c2 c3 c4
      rw [len_sub_swap I] at c2
      rw [len_sub_swap I'] at c4
      rw [abs_le]; constructor <;> linarith
    by_contra ne
    have p : 0 < |H'.len v' - H.len v| := abs_pos.2 (sub_ne_zero.2 ne)
    have := key (|H'.len v' - H.len v| / 4) (by positivity)
    linarith
  have Pun : ∀ {v v' v''}, P v v' → P v v'' → v' = v'' := by
    intro v v' v'' h h'
    have h1 := Padd h (Pneg h')
    have h2 := Pnorm h1
    rw [add_neg_cancel, (len_zero I).2 rfl] at h2
    have := (len_zero I').1 h2
    rwa [← sub_eq_add_neg, sub_eq_zero] at this
  choose U hU using total
  refine ⟨U, fun u v => Pun (hU _) (Padd (hU u) (hU v)), fun v => Pnorm (hU v), fun h h' q => ?_, fun v' => ?_⟩
  · refine Pun (hU h) fun ε hε => ⟨h, h', q, ?_, ?_⟩
    · rw [sub_self, (len_zero I).2 rfl]; exact hε
    · rw [sub_self, (len_zero I').2 rfl]; exact hε
  · obtain ⟨v, hv⟩ := total' v'
    exact ⟨v, Pun (hU v) hv⟩

include I I' in
/-- **An additive isometry that is semilinear over a dense set of scalars is semilinear.** -/
theorem semilinear {e : V} {e' : V'} (ee : H.form e e = 1) (ee' : H'.form e' e' = 1) {U : V → V'}
    (add : ∀ u v, U (u + v) = U u + U v) (norm : ∀ v, H'.len (U v) = H.len v) (sur : Function.Surjective U) (Ue : U e = e')
    {C : Set K} (dense : ∀ z : K, ∀ ε > 0, ∃ c ∈ C, ‖z - c‖ < ε) {t : K → K'}
    (tn : ∀ z : K', ∀ ε > 0, ∃ c ∈ C, ‖z - t c‖ < ε) (lin : ∀ v, ∀ c ∈ C, U (v <• c) = U v <• t c) :
    ∃ θ : K → K', (∀ p q, θ (p + q) = θ p + θ q) ∧ (∀ p q, θ (p * q) = θ p * θ q) ∧ θ 1 = 1 ∧
      (∀ q, θ (star q) = star (θ q)) ∧ (∀ q, ‖θ q‖ = ‖q‖) ∧ Function.Surjective θ ∧
      (∀ v q, U (v <• q) = U v <• θ q) ∧ ∀ u v, H'.form (U u) (U v) = θ (H.form u v) := by
  have neg : ∀ v, U (-v) = -U v := fun v => by
    have h0 : U 0 = 0 := by have := add 0 0; rw [add_zero] at this; exact left_eq_add.1 this
    have := add v (-v)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have sub : ∀ u v, U (u - v) = U u - U v := fun u v => by rw [sub_eq_add_neg, add, neg, sub_eq_add_neg]
  let θ : K → K' := fun q => H'.form e' (U (e <• q))
  have near : ∀ q, ∀ c ∈ C, ‖t c - θ q‖ ≤ ‖q - c‖ := by
    intro q c hc
    have h1 : t c = H'.form e' (U (e <• c)) := by rw [lin e c hc, Ue, H'.smul_right, ee', one_mul]
    rw [h1, ← H'.sub_right, ← sub]
    refine (norm_form_le I' _ _).trans ?_
    rw [norm, len_eq_one I' ee', one_mul, sub_smul', len_smul I, len_eq_one I ee, one_mul, norm_sub_rev]
  have lin' : ∀ v q, U (v <• q) = U v <• θ q := by
    intro v q
    refine eq_of_len I' fun ε hε => ?_
    obtain ⟨c, hc, h1⟩ := dense q (ε / (2 * (H.len v + 1))) (by have := len_nonneg (H := H) v; positivity)
    have h2 := near q c hc
    have b1 : H'.len (U (v <• q) - U (v <• c)) = H.len v * ‖q - c‖ := by
      rw [← sub, norm, sub_smul', len_smul I]
    have b2 : H'.len (U (v <• c) - U v <• θ q) = H.len v * ‖t c - θ q‖ := by
      rw [lin v c hc, sub_smul', len_smul I', norm]
    have b3 := len_sub_le I' (U (v <• q)) (U (v <• c)) (U v <• θ q)
    have l0 := len_nonneg (H := H) v
    have n0 := norm_nonneg (q - c)
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [b1, b2] at b3
    have : H.len v * ‖t c - θ q‖ ≤ H.len v * ‖q - c‖ := mul_le_mul_of_nonneg_left h2 l0
    nlinarith
  have e0' : ∀ {p q : K'}, e' <• p = e' <• q → p = q := fun {p q} h => by
    have := congrArg (H'.form e') h
    rwa [H'.smul_right, H'.smul_right, ee', one_mul, one_mul] at this
  have θadd : ∀ p q, θ (p + q) = θ p + θ q := fun p q => by
    show H'.form e' (U (e <• (p + q))) = _
    rw [MulOpposite.op_add, add_smul, add, H'.add_right]
  have θmul : ∀ p q, θ (p * q) = θ p * θ q := fun p q => by
    apply e0'
    rw [← Ue, ← lin', smul_mul, lin', lin', smul_mul]
  have θnorm : ∀ q, ‖θ q‖ = ‖q‖ := fun q => by
    have := norm (e <• q)
    rwa [lin', len_smul I', len_smul I, norm, len_eq_one I ee, one_mul, one_mul] at this
  have θone : θ 1 = 1 := by apply e0'; rw [← Ue, ← lin', smul_one', smul_one']
  -- the real part is preserved
  have rip : ∀ u v, H'.rip (U u) (U v) = H.rip u v := by
    intro u v
    have h1 := H'.len_sub_sq I' (U u) (U v)
    have h2 := H.len_sub_sq I u v
    rw [← sub, norm, norm, norm] at h1
    linarith
  -- `θ` is onto
  have θsur : Function.Surjective θ := by
    intro q'
    obtain ⟨v, hv⟩ := sur (e' <• q')
    have : v = e <• H.form e v := by
      refine eq_of_len I fun ε hε => ?_
      obtain ⟨c, hc, h1⟩ := tn q' ε hε
      have h2 : H.len (v - e <• c) < ε := by
        rw [← norm, sub, hv, lin e c hc, Ue, sub_smul', len_smul I', len_eq_one I' ee', one_mul]; exact h1
      -- the projection is the nearest vector
      have er : H.form e (v - e <• H.form e v) = 0 := by rw [H.sub_right, H.smul_right, ee, one_mul, sub_self]
      have h3 : H.len (v - e <• c) ^ 2 = H.len (e <• (H.form e v - c)) ^ 2 + H.len (v - e <• H.form e v) ^ 2 := by
        apply rk_inj (K := K)
        have h4 : v - e <• c = e <• (H.form e v - c) + (v - e <• H.form e v) := by rw [← sub_smul']; abel
        rw [← q_eq I, h4, H.q_add (by rw [H.smul_left, er, mul_zero]), q_eq I, q_eq I]
        exact (map_add (algebraMap ℝ K) _ _).symm
      have h5 : H.len (v - e <• H.form e v) ^ 2 ≤ ε ^ 2 := by
        have := sq_nonneg (H.len (e <• (H.form e v - c)))
        have := pow_le_pow_left₀ (len_nonneg _) h2.le 2
        linarith
      exact le_of_sq_le_sq h5 hε.le
    refine ⟨H.form e v, ?_⟩
    apply e0'
    rw [← Ue, ← lin', ← this, hv, Ue]
  have form : ∀ u v, H'.form (U u) (U v) = θ (H.form u v) := by
    intro u v
    apply dot_ext
    intro k'
    obtain ⟨k, rfl⟩ := θsur k'
    rw [← H'.form_dot, ← lin', rip, H.form_dot]
    unfold dot; rw [← θadd, θnorm, θnorm, θnorm]
  refine ⟨θ, θadd, θmul, θone, fun q => ?_, θnorm, θsur, lin', form⟩
  have h1 := form (e <• q) e
  rw [lin', Ue, H'.smul_left, ee', mul_one, H.smul_left, ee, mul_one] at h1
  exact h1.symm

end ChainLaw.Herm
