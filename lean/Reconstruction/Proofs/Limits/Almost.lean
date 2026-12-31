import Reconstruction.Proofs.Limits.Orders
import Reconstruction.Proofs.Limits.Power

/-!
# Infinitely small differences in three dimensions: `addsUp`

`Power.lean` for all projections in three dimensions.  States that come nearer and nearer to the start give a round trip that costs
something, but so little that no number of repetitions makes up for a third.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Plausibility.Three

open Reconstruction

/-- some state is reached from the start, and `y` from it -/
theorem two_steps (y : W.State) : ∃ z, Run M.next M.start [ans z, ans y] = some y := by
  obtain ⟨z, h1, h2⟩ := one.table.link (World.own W) y
  have h1' : z.prob [ans (World.own W)] ≠ 0 := h1
  have h2' : z.prob [ans y] ≠ 0 := h2
  have h3 : 0 < (World.own W).prob [ans z] :=
    lt_of_le_of_ne ((World.own W).prob_nonneg _) fun k => h1' (one.excludes_symm k.symm)
  refine ⟨z, ?_⟩
  show Run M.next M.start ([ans z] ++ [ans y]) = _
  rw [run_append_some (by rw [run_one]; exact Base.run_self one h3), run_one]
  exact Base.run_self one (lt_of_le_of_ne (z.prob_nonneg _) (Ne.symm h2'))

/-- states that come nearer and nearer to the start -/
theorem near (n : ℕ) : ∃ y : W.State, 1 - 1 / ((n : ℝ) + 2) < M.p M.start (ans y) ∧ M.p M.start (ans y) < 1 := by
  obtain ⟨b, hb⟩ := r.exists_b rank3 (World.own W)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact r.exists_between (World.own W) b hb (by linarith) le_rfl (by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                                                     linarith)

theorem p_symm (x y : W.State) : M.p x (ans y) = M.p y (ans x) := by
  show x.prob [ans y] = y.prob [ans x]
  have h1 : x.prob [ans y] = _ := r.prob_ans x y
  have h2 : y.prob [ans x] = _ := r.prob_ans y x
  rw [h1, h2, norm_inner_symm]

theorem minimalPower : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .addsUp → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  have F := Base.frame one
  have := (Base.fit one).ranked
  have K : M.ranking.Ranks := M.ranks again (ans M.start)
  have H : M.ranking.Premise1 (F.ask ans) := ⟨F.asks ans good.rel_iff, M.ranking_chain good F⟩
  obtain ⟨ab, ac, bc, om, rt⟩ := facts F rfl
  have two : ∀ x : M.ranking.State, ∃ Q S, Leads (ownOf M.ranking K.start) [Q, S] x := by
    intro x
    obtain ⟨y, rfl⟩ := F.states.surjective x
    obtain ⟨z, hz⟩ := two_steps y
    have : ownOf M.ranking K.start = F.states M.start := State.ext' fun _ _ => Iff.rfl
    rw [this]
    exact ⟨_, _, (F.leads_iff _ _ _).2 hz⟩
  have PK := Power.ranks K H
  obtain ⟨a', ha⟩ := Power.const K H two (F.states (s 0))
  obtain ⟨b', hb⟩ := Power.const K H two (F.states (s 1))
  obtain ⟨c', hc⟩ := Power.const K H two (F.states (s 2))
  obtain ⟨x', hx⟩ := Power.const K H two (F.states (q 0))
  obtain ⟨y', hy⟩ := Power.const K H two (F.states (q 1))
  obtain ⟨z', hz⟩ := Power.const K H two (F.states (q 2))
  refine ⟨_, Power.power M.ranking, ⟨Power.ansP (F.ask ans), a', b', c', x', y', z', Power.excludesP K H ha hb ab, Power.excludesP K H ha hc ac,
    Power.excludesP K H hb hc bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact PK.total
    | transitive => exact PK.transitive
    | start => exact PK.start
    | again => exact PK.again
    | reverse => exact PK.reverse
    | addsUp => exact absurd rfl hj
    | asks => exact Power.asksP H
    | chain => exact Power.chainP H
    | orderMatters => exact Power.orderP K H two ha hb hx hy hz om
    | exchanges => exact Power.exchangeP K H two ha hb hx hy hz rt
  · rintro ⟨_, _, _, _, _, _, h⟩
    choose y h1 h2 using near
    have pos : ∀ n, 0 < M.p M.start (ans (y n)) := fun n => by
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have := h1 n; linarith
    have run : ∀ n, Run M.next M.start [ans (y n), ans M.start] = some M.start := fun n => by
      show Run M.next M.start ([ans (y n)] ++ [ans M.start]) = _
      rw [run_append_some (by rw [run_one]; exact Base.run_self one (pos n)), run_one]
      exact Base.run_self one (show 0 < M.p (y n) (ans M.start) by rw [p_symm]; exact pos n)
    have val : ∀ n, M.val M.start [ans (y n), ans M.start] = M.p M.start (ans (y n)) ^ 2 := fun n => by
      show M.val M.start ([ans (y n)] ++ [ans M.start]) = _
      rw [M.val_append (by rw [run_one]; exact Base.run_self one (pos n)), M.val_one, M.val_one, p_symm (y n), sq]
    refine Power.not_addsUp K H two (F.states M.start) (fun n => F.states (y n)) [ans (s 0)]
      ((F.possible_iff _ _).2 ⟨_, next_s 0⟩) (fun n => ?_) (fun N => ?_) (h .addsUp)
    · rw [F.ask_states, F.ask_states]
      refine ⟨(F.leads_iff _ _ _).2 (run n), ?_⟩
      show ¬ M.val M.start [] ≤ M.val M.start _
      rw [val, M.val_nil, not_le]
      have := pos n; have := h2 n; nlinarith
    · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (3 * (N : ℝ))
      refine ⟨n₀, fun n hn => ?_⟩
      rw [F.ask_states, F.ask_states]
      show ¬ M.val M.start (times N _) ≤ M.val M.start _
      rw [val_third, not_le]
      have e := M.val_times (run n) N []
      rw [List.append_nil, M.val_nil, mul_one, val, ← pow_mul] at e
      rw [e]
      have n1 : (3 * N : ℝ) < n := hn₀.trans_le (by exact_mod_cast hn)
      have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have n2 : (0 : ℝ) < n + 2 := by linarith
      have q : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one n2]; linarith
      have b := one_add_mul_le_pow (a := -(1 / ((n : ℝ) + 2))) (by linarith) (2 * N)
      have m : (1 + -(1 / ((n : ℝ) + 2))) ^ (2 * N) ≤ M.p M.start (ans (y n)) ^ (2 * N) :=
        pow_le_pow_left₀ (by linarith) (by have := h1 n; linarith) _
      refine lt_of_lt_of_le ?_ (b.trans m)
      push_cast
      have : 2 * (N : ℝ) * (1 / ((n : ℝ) + 2)) < 2 / 3 := by
        rw [mul_one_div, div_lt_div_iff₀ n2 (by norm_num)]; linarith
      linarith

end ChainLaw.Plausibility.Three
