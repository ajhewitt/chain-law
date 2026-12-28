import Answers.Proofs.Choice
import Answers.Proofs.ImaginaryUnit
import Answers.Proofs.Pairs
import Answers.Proofs.Projections
import Answers.Words.Cases

/-!
# The former half of (2) is needed: the real worlds

`Answers.needed_order`, and the case of `ℝ` in `Answers.what_order_tells`: in a real Hilbert space the order of
two noes never matters.  So the world of all projections of a real space of three dimensions has (1), has three
states that exclude one another, and does not have (2).  A world whose states come in pairs has (1) and not (2)
either.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

namespace World.Rep

variable {A : Type*} {W : World A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℝ] H} (R : Rep W e Qh)
include R

/-- **Over `ℝ`** (`Answers.what_order_tells`): the order of two noes never matters, and round trips can always be
    exchanged. -/
theorem real_row {a b c : W.State} (ab : Excludes R.ans a b) (ac : Excludes R.ans a c)
    (bc : Excludes R.ans b c) :
    ¬ OrderCanMatter R.ans a b c ∧ RoundTripsExchange R.ans a b c := by
  have hab : ⟪R.vec a, R.vec b⟫_ℝ = 0 := by
    rw [← inner_conj_symm, (R.excludes a b).1 ab, map_zero]
  have hac : ⟪R.vec a, R.vec c⟫_ℝ = 0 := by
    rw [← inner_conj_symm, (R.excludes a c).1 ac, map_zero]
  have hbc : ⟪R.vec b, R.vec c⟫_ℝ = 0 := by
    rw [← inner_conj_symm, (R.excludes b c).1 bc, map_zero]
  refine ⟨?_, R.exchange hab hac hbc⟩
  rintro ⟨x, y, z, hx, hy, hz, s, t, hs, ht, hne⟩
  apply hne
  have mem : ∀ {y z : W.State}, Between R.ans a b y → Between R.ans a b z →
      ∀ s ∈ [y, z], Between R.ans a b s := by
    intro y z hy hz s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hy
    · rwa [List.mem_singleton.1 hs]
  obtain ⟨l, la, lc⟩ := R.amplitude' hab hac hbc [y, z] (mem hy hz)
  obtain ⟨m, ma, mc⟩ := R.amplitude' hab hac hbc [z, y] (mem hz hy)
  have lm : l = m := by
    rw [R.amp hab la, R.amp hab ma, real_inner_comm (R.vec y) (R.vec a),
      real_inner_comm (R.vec z) (R.vec a), real_inner_comm (R.vec z) (R.vec y)]
    ring
  have ex := R.in_plane ((R.between_iff hac).1 hx)
  have same : apply Qh (noes R.ans [y, z] b) (R.vec x) = apply Qh (noes R.ans [z, y] b) (R.vec x) := by
    rw [ex]; simp only [apply_add, apply_smul, la, lc, ma, mc, lm]
  exact leads_unique (R.leads_same same hs) ht

/-- No real representation has (2), whatever answers are taken for the states. -/
theorem real_not_two {ans : W.State → A} (H1 : W.Premise1 ans) : ¬ W.Premise2 ans := by
  intro h
  obtain ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, m, -⟩ := Premise2.choice H1 R.one h
  exact (R.real_row ab ac bc).1 ⟨x, y, z, hx, hy, hz, m⟩

/-- A real world with three states that exclude one another is not complex. -/
theorem real_not_complex (h : W.ThreeStates R.ans) : ¬ W.IsComplex := by
  rintro ⟨_, _, _, _, _, _, R', -⟩
  obtain ⟨a, b, c, ab, ac, bc⟩ := h
  have ex := fun {x y : W.State} => (excludes_choice (x := x) (y := y) R.one R'.one).1
  exact (R.real_row ab ac bc).1 (can_choice R'.one R.one (R'.two_all (ex ab) (ex ac) (ex bc)).1)

end World.Rep

/-- **(1) without the former half of (2)**: the world of all projections of a real space of dimension
    at least three has (1) and three states that exclude one another, but not (2), whatever answers
    are taken for the states. -/
theorem real_world {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H) (he : ‖e‖ = 1) (hr : 3 ≤ Module.rank ℝ H) :
    ∃ ans, (allProj (𝕜 := ℝ) e he).Premise1 ans ∧ (allProj (𝕜 := ℝ) e he).ThreeStates ans ∧
      ∀ ans', (allProj (𝕜 := ℝ) e he).Premise1 ans' → ¬ (allProj (𝕜 := ℝ) e he).Premise2 ans' :=
  ⟨_, (allProj_rep e he).one, (allProj_rep e he).three hr,
    fun _ h => (allProj_rep e he).real_not_two h⟩

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- (2) needs three states that exclude one another. -/
theorem Premise2.three (h : W.Premise2 ans) : W.ThreeStates ans := by
  obtain ⟨a, b, c, -, -, -, h, -⟩ := h; exact ⟨a, b, c, h⟩

end World

/-- A table of pairs whose numbers are not symmetric: two pairs, `(i, s)* = (i, !s)`. -/
noncomputable def oddPairs : Pairs (Bool × Bool) where
  star y := (y.1, !y.2)
  star_star y := by simp
  star_ne y h := by have := congrArg Prod.snd h; simp at this
  p x y := if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
    else if x.1 then 1 / 2 else (if y.2 then 1 / 3 else 2 / 3)
  nonneg x y := by split_ifs <;> norm_num
  sum x y := by
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> norm_num
  one_iff x y := by
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> norm_num

/-- **A qubit by itself has no law**: some world with (1) has transition probabilities that are not
    symmetric, so no Hilbert space gives them, and it does not have (2). -/
theorem odd_world : ∃ (ans : (oddPairs.world (false, true)).State → Bool × Bool),
    (oddPairs.world (false, true)).Premise1 ans ∧ ¬ (oddPairs.world (false, true)).Premise2 ans ∧
      ∃ x y : (oddPairs.world (false, true)).State, x.prob [ans y] ≠ y.prob [ans x] := by
  have h1 : ((true, true) : Bool × Bool) ≠ (false, true) := by decide
  have h2 : ((true, true) : Bool × Bool) ≠ oddPairs.star (false, true) := by
    show ((true, true) : Bool × Bool) ≠ (false, !true); decide
  obtain ⟨st, -, hp, hone⟩ := oddPairs.exists_world h1 h2
  refine ⟨st.symm, hone, fun h => oddPairs.not_three h1 h2 hp h.three, st (false, true),
    st (true, true), ?_⟩
  rw [st.symm_apply_apply, st.symm_apply_apply, hp, hp]
  have e1 : oddPairs.p (false, true) (true, true) = 1 / 3 := by simp [oddPairs]
  have e2 : oddPairs.p (true, true) (false, true) = 1 / 2 := by simp [oddPairs]
  rw [e1, e2]; norm_num

end ChainLaw
