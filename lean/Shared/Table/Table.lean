import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tables with single exclusion

A `Table` is what is kept of the sequences of answers: the numbers `p x y` and, for
two states `x ≠ b`, the state `lv b x` that the no to `b` leaves of `x` (written `x_b` there),
with the condition of single exclusion.  Symmetry of `p` is not assumed; it is proved (`Answers.symmetric`).
-/

set_option autoImplicit false

namespace ChainLaw

/-- The numbers `p` with single exclusion. -/
structure Table (X : Type*) where
  /-- the probability of a yes to `y` in the state `x` -/
  p : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ p x y
  le_one : ∀ x y, p x y ≤ 1
  self : ∀ x, p x x = 1
  eq_of_one : ∀ {x y}, p x y = 1 → x = y
  symm0 : ∀ {x y}, p x y = 0 → p y x = 0
  /-- what the no to `b` leaves of `x` -/
  lv : X → X → X
  lv_self : ∀ b, lv b b = b
  lv_perp : ∀ {b x}, x ≠ b → p (lv b x) b = 0
  p_lv : ∀ {b x}, x ≠ b → p x (lv b x) = 1 - p x b
  single : ∀ {b x y}, x ≠ b → p y b = 0 → p x y = (1 - p x b) * p (lv b x) y
  /-- the state in which no question has been put -/
  own : X
  reach : ∀ x, Relation.ReflTransGen (fun x y => p x y ≠ 0) own x

namespace Table

variable {X : Type*} (T : Table X)

theorem ne_of_zero {x y : X} (h : T.p x y = 0) : x ≠ y := by
  rintro rfl; rw [T.self] at h; exact one_ne_zero h

theorem lt_one {x y : X} (h : x ≠ y) : T.p x y < 1 :=
  lt_of_le_of_ne (T.le_one x y) fun k => h (T.eq_of_one k)

theorem ne_of_ne {x y b : X} (hx : T.p x b ≠ 0) (hy : T.p y b = 0) : x ≠ y := by
  rintro rfl; exact hx hy

/-- Single exclusion without the condition `x ≠ b`. -/
theorem no_eq {b x y : X} (h : T.p y b = 0) : T.p x y = (1 - T.p x b) * T.p (T.lv b x) y := by
  by_cases hx : x = b
  · subst hx; rw [T.symm0 h, T.self]; ring
  · exact T.single hx h

theorem lv_of_perp {b x : X} (h : T.p x b = 0) : T.lv b x = x := by
  have hx := T.ne_of_zero h
  exact (T.eq_of_one (by rw [T.p_lv hx, h, sub_zero])).symm

theorem perp_lv {b x s : X} (hx : x ≠ b) (hsb : T.p s b = 0) (hs : T.p x s = 0) :
    T.p (T.lv b x) s = 0 := by
  have h := T.no_eq (x := x) hsb
  rw [hs] at h
  have : 1 - T.p x b ≠ 0 := by have := T.lt_one hx; intro k; linarith
  exact (mul_eq_zero.1 h.symm).resolve_left this

/-- The probabilities of the answers of a list, added. -/
def sum (z : X) (l : List X) : ℝ := (l.map (T.p z)).sum

@[simp] theorem sum_nil (z : X) : T.sum z [] = 0 := rfl
@[simp] theorem sum_cons (z e : X) (l : List X) : T.sum z (e :: l) = T.p z e + T.sum z l := by
  simp [sum]

/-- **What the noes to a family of states leave.**  For states that exclude one another the
    probabilities add up to at most one, and if there is something left, it is a state. -/
theorem rem (z : X) : ∀ l : List X, l.Pairwise (fun a b => T.p a b = 0) →
    T.sum z l ≤ 1 ∧ (∀ y, (∀ e ∈ l, T.p y e = 0) → T.p z y ≤ 1 - T.sum z l) ∧
    (T.sum z l < 1 → ∃ w, (∀ e ∈ l, T.p w e = 0) ∧ T.p z w = 1 - T.sum z l ∧
      ∀ y, (∀ e ∈ l, T.p y e = 0) → T.p z y = (1 - T.sum z l) * T.p w y)
  | [], _ => by
    refine ⟨by simp, fun y _ => by simpa using T.le_one z y, fun _ => ⟨z, by simp, ?_, ?_⟩⟩
    · simp [T.self]
    · intro y _; simp
  | e :: l, hl => by
    obtain ⟨he, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨h1, h2, h3⟩ := rem z l hl'
    have hze := h2 e he
    have n1 := T.nonneg z e
    rw [T.sum_cons]
    refine ⟨by linarith, fun y hy => ?_, fun hlt => ?_⟩
    · have hye : T.p y e = 0 := hy e (by simp)
      have hyl : ∀ a ∈ l, T.p y a = 0 := fun a ha => hy a (by simp [ha])
      rcases lt_or_eq_of_le h1 with hS | hS
      · obtain ⟨w, _, _, hw3⟩ := h3 hS
        have k1 := hw3 e he
        have k2 := hw3 y hyl
        have k3 := T.no_eq (x := w) hye
        have k4 := T.le_one (T.lv e w) y
        have k5 := T.le_one w e
        rw [k3] at k2
        have k6 : (1 - T.p w e) * T.p (T.lv e w) y ≤ 1 - T.p w e := by
          nlinarith
        have k7 : 0 < 1 - T.sum z l := by linarith
        rw [k2, k1]
        nlinarith
      · have := h2 y hyl
        linarith
    · have hS : T.sum z l < 1 := by linarith
      obtain ⟨w, hw1, _, hw3⟩ := h3 hS
      have k1 := hw3 e he
      have k7 : 0 < 1 - T.sum z l := by linarith
      have hwe : w ≠ e := by
        rintro rfl; rw [T.self] at k1; linarith
      have hw' : ∀ a ∈ e :: l, T.p (T.lv e w) a = 0 := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact T.lv_perp hwe
        · exact T.perp_lv hwe (T.symm0 (he a ha)) (hw1 a ha)
      refine ⟨T.lv e w, hw', ?_, fun y hy => ?_⟩
      · rw [hw3 _ fun a ha => hw' a (by simp [ha]), T.p_lv hwe, k1]; ring
      · rw [hw3 y fun a ha => hy a (by simp [ha]), T.no_eq (x := w) (hy e (by simp)), k1]; ring

/-- A state lies in the span of a family of states that exclude one another exactly if the
    probabilities add up to one. -/
theorem on_iff {l : List X} (hl : l.Pairwise fun a b => T.p a b = 0) (z : X) :
    T.sum z l = 1 ↔ ∀ w, (∀ e ∈ l, T.p w e = 0) → T.p w z = 0 := by
  obtain ⟨h1, h2, h3⟩ := T.rem z l hl
  constructor
  · intro h w hw
    have := h2 w hw
    exact T.symm0 (le_antisymm (by linarith) (T.nonneg z w))
  · intro h
    by_contra hne
    obtain ⟨w, hw1, hw2, _⟩ := h3 (lt_of_le_of_ne h1 hne)
    rw [T.symm0 (h w hw1)] at hw2
    exact hne (by linarith)

/-! ### Lines -/

theorem pair {a b : X} (h : T.p a b = 0) : [a, b].Pairwise fun a b => T.p a b = 0 := by
  simp [h]

theorem triple {a b c : X} (h1 : T.p a b = 0) (h2 : T.p a c = 0) (h3 : T.p b c = 0) :
    [a, b, c].Pairwise fun a b => T.p a b = 0 := by
  simp [h1, h2, h3]

/-- The state `z` is on the line of `a` and `b`, which exclude one another. -/
theorem line_iff {a b : X} (h : T.p a b = 0) (z : X) :
    T.p z a + T.p z b = 1 ↔ ∀ w, T.p w a = 0 → T.p w b = 0 → T.p w z = 0 := by
  have := T.on_iff (T.pair h) z
  simpa using this

theorem line_rem {a b : X} (h : T.p a b = 0) {z : X} (hz : T.p z a + T.p z b ≠ 1) :
    ∃ w, T.p w a = 0 ∧ T.p w b = 0 ∧ T.p z w = 1 - (T.p z a + T.p z b) ∧
      T.p z a + T.p z b < 1 ∧
      ∀ y, T.p y a = 0 → T.p y b = 0 → T.p z y = (1 - (T.p z a + T.p z b)) * T.p w y := by
  obtain ⟨h1, _, h3⟩ := T.rem z _ (T.pair h)
  simp only [sum_cons, sum_nil, add_zero] at h1 h3
  have hlt := lt_of_le_of_ne h1 hz
  obtain ⟨w, hw1, hw2, hw3⟩ := h3 hlt
  exact ⟨w, hw1 a (by simp), hw1 b (by simp), hw2, hlt, fun y ha hb => hw3 y (by simp [ha, hb])⟩

/-- On the line of `c` and `u` everything that excludes `c` goes by way of `u`. -/
theorem lv_line {c u y : X} (huc : T.p u c = 0) (hy : T.p y c + T.p y u = 1) (hne : y ≠ c) :
    T.lv c y = u := by
  have h := T.single hne huc
  have h1 := T.lt_one hne
  apply T.eq_of_one
  have h2 : (1 - T.p y c) ≠ 0 := by intro k; linarith
  have h3 : T.p y u = 1 - T.p y c := by linarith
  rw [h3] at h
  exact mul_left_cancel₀ h2 (by rw [← h, mul_one])

theorem on_mul {c u y s : X} (huc : T.p u c = 0) (hy : T.p y c + T.p y u = 1)
    (hs : T.p s c = 0) : T.p y s = T.p y u * T.p u s := by
  by_cases hne : y = c
  · subst hne; rw [T.symm0 hs, T.symm0 huc, zero_mul]
  · rw [T.single hne hs, T.lv_line huc hy hne]
    congr 1; linarith

/-- Single exclusion can be used at both ends. -/
theorem both {w b y : X} (hw : T.p w b = 0) (hy : y ≠ b) :
    T.p w y = T.p w (T.lv b y) * T.p (T.lv b y) y := by
  set z := T.lv b y with hz
  have hzb : T.p z b = 0 := T.lv_perp hy
  by_cases h0 : T.p w z = 0
  · rw [h0, zero_mul]
    exact T.symm0 (by rw [T.single hy hw, ← hz, T.symm0 h0, mul_zero])
  by_cases h1 : w = z
  · subst h1; rw [T.self, one_mul]
  set d := T.lv z w with hd
  have hdz : T.p d z = 0 := T.lv_perp h1
  have hdb : T.p d b = 0 := T.perp_lv h1 (T.symm0 hzb) hw
  have hyd : T.p y d = 0 := by rw [T.single hy hdb, ← hz, T.symm0 hdz, mul_zero]
  have hwd : w ≠ d := T.ne_of_ne h0 hdz
  have hpd : T.p w d = 1 - T.p w z := T.p_lv h1
  have he : T.lv d w = z := by
    have k := T.single hwd (T.symm0 hdz)
    rw [hpd] at k
    apply T.eq_of_one
    refine mul_left_cancel₀ h0 ?_
    rw [mul_one]
    calc T.p w z * T.p (T.lv d w) z = (1 - (1 - T.p w z)) * T.p (T.lv d w) z := by ring
      _ = T.p w z := k.symm
  rw [T.single hwd hyd, he, hpd]; ring

theorem on_mul' {c u y s : X} (huc : T.p u c = 0) (hy : T.p y c + T.p y u = 1)
    (hs : T.p s c = 0) : T.p s y = T.p s u * T.p u y := by
  by_cases hne : y = c
  · subst hne; rw [hs, huc, mul_zero]
  · rw [T.both hs hne, T.lv_line huc hy hne]

/-- Every state `v` of a line has an opposite `v'` on it, and the two determine
    the line. -/
theorem opp {a b v : X} (hab : T.p a b = 0) (hv : T.p v a + T.p v b = 1) :
    ∃ v', T.p v v' = 0 ∧ (∀ w, (T.p w a = 0 ∧ T.p w b = 0) ↔ (T.p w v = 0 ∧ T.p w v' = 0)) ∧
      ∀ z, T.p z v + T.p z v' = 1 ↔ T.p z a + T.p z b = 1 := by
  have main : ∃ v', T.p v v' = 0 ∧
      ∀ w, (T.p w a = 0 ∧ T.p w b = 0) ↔ (T.p w v = 0 ∧ T.p w v' = 0) := by
    by_cases hvb : v = b
    · subst hvb; exact ⟨a, T.symm0 hab, fun w => and_comm⟩
    · have hva : T.lv b v = a := T.lv_line hab (by linarith) hvb
      have hbv : b ≠ v := Ne.symm hvb
      have q1 : 1 - T.p v b ≠ 0 := by have := T.lt_one hvb; intro k; linarith
      have q2 : 1 - T.p b v ≠ 0 := by have := T.lt_one hbv; intro k; linarith
      refine ⟨T.lv v b, T.symm0 (T.lv_perp hbv), fun w => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
      · have k1 : T.p w v = 0 := T.symm0 (by rw [T.single hvb h2, hva, T.symm0 h1, mul_zero])
        refine ⟨k1, T.symm0 (T.perp_lv hbv k1 (T.symm0 h2))⟩
      · have k2 : T.p w b = 0 := T.symm0 (by rw [T.single hbv h1, T.symm0 h2, mul_zero])
        refine ⟨?_, k2⟩
        have k := T.single hvb k2
        rw [hva, T.symm0 h1] at k
        exact T.symm0 ((mul_eq_zero.1 k.symm).resolve_left q1)
  obtain ⟨v', h1, h2⟩ := main
  refine ⟨v', h1, h2, fun z => ?_⟩
  rw [T.line_iff h1, T.line_iff hab]
  constructor
  · intro h w ha hb; exact h w ((h2 w).1 ⟨ha, hb⟩).1 ((h2 w).1 ⟨ha, hb⟩).2
  · intro h w ha hb; exact h w ((h2 w).2 ⟨ha, hb⟩).1 ((h2 w).2 ⟨ha, hb⟩).2

/-! ### Connectedness -/

theorem link_step {x y z : X} (h : ∃ w, T.p w x ≠ 0 ∧ T.p w y ≠ 0) (hyz : T.p y z ≠ 0) :
    ∃ w, T.p w x ≠ 0 ∧ T.p w z ≠ 0 := by
  obtain ⟨w, hwx, hwy⟩ := h
  by_cases hwz : T.p w z = 0
  swap
  · exact ⟨w, hwx, hwz⟩
  by_cases hyx : T.p y x = 0
  swap
  · exact ⟨y, hyx, hyz⟩
  have hyw : y ≠ w := T.ne_of_ne hyz hwz
  have hyw0 : T.p y w ≠ 0 := fun k => hwy (T.symm0 k)
  set o := T.lv w y with ho
  have how : T.p o w = 0 := T.lv_perp hyw
  have hyo : y ≠ o := T.ne_of_ne hyw0 how
  have hpo : T.p y o = 1 - T.p y w := T.p_lv hyw
  have hback : T.lv o y = w := T.lv_line (T.symm0 how) (by linarith) hyo
  refine ⟨o, fun hox => ?_, fun hoz => ?_⟩
  · have k := T.single hyo (T.symm0 hox)
    rw [hyx, hback, hpo] at k
    rcases mul_eq_zero.1 k.symm with h | h
    · exact hyw0 (by linarith)
    · exact hwx h
  · exact hyz (by rw [T.single hyw (T.symm0 hwz), ← ho, hoz, mul_zero])

/-- For any two states there is one that excludes neither. -/
theorem link (x z : X) : ∃ w, T.p w x ≠ 0 ∧ T.p w z ≠ 0 := by
  have key : ∀ x, (∃ w, T.p w x ≠ 0 ∧ T.p w T.own ≠ 0) →
      ∀ z, ∃ w, T.p w x ≠ 0 ∧ T.p w z ≠ 0 := by
    intro x h z
    induction T.reach z with
    | refl => exact h
    | tail _ hs ih => exact T.link_step ih hs
  refine key x ?_ z
  obtain ⟨w, h1, h2⟩ := key T.own ⟨T.own, by rw [T.self]; simp, by rw [T.self]; simp⟩ x
  exact ⟨w, h2, h1⟩

/-- **Every line has a third state.** -/
theorem third {a b : X} (hab : T.p a b = 0) :
    ∃ v, T.p v a + T.p v b = 1 ∧ T.p v a ≠ 0 ∧ T.p v b ≠ 0 := by
  obtain ⟨w, h1, h2⟩ := T.link a b
  by_cases hw : T.p w a + T.p w b = 1
  · exact ⟨w, hw, h1, h2⟩
  · obtain ⟨s, sa, sb, hs, hlt, _⟩ := T.line_rem hab hw
    have hws : w ≠ s := T.ne_of_ne h1 sa
    have k1 := T.single hws (T.symm0 sa)
    have k2 := T.single hws (T.symm0 sb)
    rw [hs] at k1 k2
    have e : 1 - (1 - (T.p w a + T.p w b)) = T.p w a + T.p w b := by ring
    rw [e] at k1 k2
    have pos : 0 < T.p w a + T.p w b := by
      have := T.nonneg w a; have := T.nonneg w b
      rcases lt_or_eq_of_le (T.nonneg w a) with h | h
      · linarith
      · exact absurd h.symm h1
    refine ⟨T.lv s w, ?_, fun k => ?_, fun k => ?_⟩
    · have : (T.p w a + T.p w b) * (T.p (T.lv s w) a + T.p (T.lv s w) b) =
          (T.p w a + T.p w b) * 1 := by rw [mul_add, ← k1, ← k2, mul_one]
      exact mul_left_cancel₀ pos.ne' this
    · rw [k, mul_zero] at k1; exact h1 k1
    · rw [k, mul_zero] at k2; exact h2 k2

/-- Some three states exclude one another. -/
def Three : Prop := ∃ a b c, T.p a b = 0 ∧ T.p a c = 0 ∧ T.p b c = 0

variable {T}

/-- For any two different states there is a state that excludes both. -/
theorem Three.apart (h : T.Three) {x y : X} (hxy : x ≠ y) :
    ∃ w, T.p w x = 0 ∧ T.p w y = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  have huy : T.p (T.lv y x) y = 0 := T.lv_perp hxy
  have use : ∀ e, T.p e (T.lv y x) + T.p e y ≠ 1 → ∃ w, T.p w x = 0 ∧ T.p w y = 0 := by
    intro e he
    obtain ⟨w, h1, h2, _⟩ := T.line_rem huy he
    exact ⟨w, T.symm0 (by rw [T.single hxy h2, T.symm0 h1, mul_zero]), h2⟩
  by_cases ha : T.p a (T.lv y x) + T.p a y = 1
  swap
  · exact use a ha
  by_cases hb : T.p b (T.lv y x) + T.p b y = 1
  swap
  · exact use b hb
  refine use c fun hc => ?_
  obtain ⟨a', _, h2, h3⟩ := T.opp huy ha
  have hb' := (h3 b).2 hb
  rw [T.symm0 hab, zero_add] at hb'
  have hba := T.eq_of_one hb'
  subst hba
  have := (h2 c).2 ⟨T.symm0 hac, T.symm0 hbc⟩
  rw [this.1, this.2] at hc
  norm_num at hc

end Table

end ChainLaw
