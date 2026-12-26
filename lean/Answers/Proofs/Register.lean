import Answers.Proofs.Sequences
import Answers.Words.Notions
import Answers.Words.PairsWorld

/-!
# A qubit and a register

`Answers.needed_free`, the world without *no certainty comes free*.  A qubit with an arbitrary table
of pairs, and a register that holds one of two numbers and never changes.  A question prescribes for
each of the two numbers to answer yes, to answer no, or to ask the qubit for a state.
-/

set_option autoImplicit false

namespace ChainLaw

/-- The answers of one world, asked by way of a map `f`. -/
def World.pull {A B : Type*} (W : World B) (f : A → B) (no : A → A) (h1 : ∀ Q, no (no Q) = Q)
    (h2 : ∀ Q, f (no Q) = W.no (f Q)) : World A where
  no := no
  no_no := h1
  no_ne Q h := W.no_ne (f Q) (by rw [← h2, h])
  P w := W.P (w.map f)
  nonneg w := W.nonneg _
  le_one w := W.le_one _
  nil := W.nil
  split w Q := by simp only [List.map_append, List.map_cons, List.map_nil, h2]; exact W.split _ _
  again w Q := by simp only [List.map_append, List.map_cons, List.map_nil, h2]; exact W.again _ _

namespace Pairs

variable {X : Type*} (D : Pairs X)

/-- The probability of a letter in the state `x`: a state of the qubit, yes, or no. -/
def pr (x : X) : X ⊕ Bool → ℝ
  | .inl y => D.p x y
  | .inr true => 1
  | .inr false => 0

/-- The state that it leaves. -/
def nx (x : X) : X ⊕ Bool → X
  | .inl y => y
  | .inr _ => x

/-- The probability of a sequence of letters. -/
def go : X → List (X ⊕ Bool) → ℝ
  | _, [] => 1
  | x, l :: w => D.pr x l * go (nx x l) w

/-- Where it ends. -/
def fin : X → List (X ⊕ Bool) → X
  | x, [] => x
  | x, l :: w => fin (nx x l) w

/-- The opposite letter. -/
def op : X ⊕ Bool → X ⊕ Bool
  | .inl y => .inl (D.star y)
  | .inr b => .inr (!b)

theorem pr_nonneg (x : X) (l : X ⊕ Bool) : 0 ≤ D.pr x l := by
  rcases l with y | b | b
  · exact D.nonneg x y
  · exact le_rfl
  · exact zero_le_one

theorem pr_le_one (x : X) (l : X ⊕ Bool) : D.pr x l ≤ 1 := by
  rcases l with y | b | b
  · exact D.le_one x y
  · exact zero_le_one
  · exact le_rfl

theorem pr_op (x : X) (l : X ⊕ Bool) : D.pr x l + D.pr x (D.op l) = 1 := by
  rcases l with y | b | b
  · exact D.sum x y
  · show (0 : ℝ) + 1 = 1; norm_num
  · show (1 : ℝ) + 0 = 1; norm_num

theorem go_nonneg (x : X) (w : List (X ⊕ Bool)) : 0 ≤ D.go x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons y w ih => exact mul_nonneg (D.pr_nonneg x y) (ih _)

theorem go_le_one (x : X) (w : List (X ⊕ Bool)) : D.go x w ≤ 1 := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons y w ih => exact mul_le_one₀ (D.pr_le_one x y) (D.go_nonneg _ w) (ih _)

theorem go_append (x : X) (w v : List (X ⊕ Bool)) :
    D.go x (w ++ v) = D.go x w * D.go (fin x w) v := by
  induction w generalizing x with
  | nil => exact (one_mul _).symm
  | cons y w ih =>
    show D.pr x y * D.go _ (w ++ v) = D.pr x y * D.go _ w * _
    rw [ih, mul_assoc]; rfl

/-- The qubit with two more answers, a yes and a no that ask nothing. -/
def free (e : X) : World (X ⊕ Bool) where
  no := D.op
  no_no l := by
    rcases l with y | b
    · show Sum.inl (D.star (D.star y)) = _; rw [D.star_star]
    · show Sum.inr (!!b) = _; rw [Bool.not_not]
  no_ne l h := by
    rcases l with y | b
    · exact D.star_ne y (Sum.inl.inj h)
    · exact absurd (Sum.inr.inj h) (by cases b <;> decide)
  P := D.go e
  nonneg := D.go_nonneg e
  le_one := D.go_le_one e
  nil := rfl
  split w l := by
    rw [D.go_append, D.go_append]
    show _ * (D.pr _ l * 1) + _ * (D.pr _ (D.op l) * 1) = _
    rw [mul_one, mul_one, ← mul_add, D.pr_op, mul_one]
  again w l := by
    rw [D.go_append]
    show _ * (D.pr _ l * (D.pr (nx _ l) (D.op l) * 1)) = _
    rcases l with y | b | b
    · show _ * (_ * (D.p y (D.star y) * 1)) = 0
      rw [(D.zero_iff y (D.star y)).2 rfl]; ring
    · show _ * ((0 : ℝ) * _) = 0; ring
    · show _ * (_ * ((0 : ℝ) * 1)) = 0; ring

/-- The chain law holds for the qubit. -/
theorem free_chain {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) : (D.free e).ChainLaw := by
  intro Q R h w
  have h' : ∀ w, D.go e w * (D.pr (fin e w) (D.op Q) * (D.pr (nx (fin e w) (D.op Q)) R * 1)) = 0 := by
    intro w
    have := h w
    show D.go e w * D.go (fin e w) [D.op Q, R] = 0
    rw [← D.go_append]; exact this
  show D.go e (w ++ [Q, R]) = D.go e (w ++ [R])
  rw [D.go_append, D.go_append]
  show _ * (D.pr _ Q * (D.pr (nx _ Q) R * 1)) = _ * (D.pr _ R * 1)
  have pos : ∀ {x y : X}, y ≠ D.star x → D.p x y ≠ 0 := fun k h => k ((D.zero_iff _ _).1 h)
  rcases Q with u | b | b
  · -- the state `u*` can be reached, and there `R` is never found
    have r0 : D.pr (D.star u) R = 0 := by
      by_cases k : u = e
      · have := h' [Sum.inl z]
        have p1 : D.p e z ≠ 0 := pos h2
        have p2 : D.p z (D.star u) ≠ 0 := pos fun q => h1 (by
          rw [← D.star_star z, ← q, D.star_star, k])
        have q : D.p e z * 1 * (D.p z (D.star u) * (D.pr (D.star u) R * 1)) = 0 := this
        simpa [p1, p2] using q
      · have := h' []
        have p2 : D.p e (D.star u) ≠ 0 := pos fun q => k (by
          rw [← D.star_star u, q, D.star_star])
        have q : 1 * (D.p e (D.star u) * (D.pr (D.star u) R * 1)) = 0 := this
        simpa [p2] using q
    rcases R with v | b | b
    · have : v = u := by
        have := (D.zero_iff (D.star u) v).1 r0
        rwa [D.star_star] at this
      subst this
      show _ * (D.p _ v * (D.p v v * 1)) = _ * (D.p _ v * 1)
      rw [(D.one_iff v v).2 rfl, mul_one]
    · show _ * (_ * ((0 : ℝ) * 1)) = _ * ((0 : ℝ) * 1); ring
    · exact absurd r0 one_ne_zero
  · -- `Q` is the answer no
    have := h' w
    have q : D.go e w * (1 * (D.pr (fin e w) R * 1)) = 0 := this
    show _ * ((0 : ℝ) * _) = _
    rw [one_mul] at q
    rw [q]; ring
  · show _ * ((1 : ℝ) * _) = _
    rw [one_mul]; rfl

/-- **A qubit and a register that holds one of two numbers.** -/
noncomputable def register (e : X) : World (Bool → X ⊕ Bool) :=
  World.mix
    ((D.free e).pull (fun Q => Q true) (fun Q i => D.op (Q i))
      (fun Q => funext fun i => (D.free e).no_no (Q i)) fun _ => rfl)
    ((D.free e).pull (fun Q => Q false) (fun Q i => D.op (Q i))
      (fun Q => funext fun i => (D.free e).no_no (Q i)) fun _ => rfl) rfl

/-- Asking the qubit for the state `y`, whatever the register holds. -/
def ask (y : X) : Bool → X ⊕ Bool := fun _ => Sum.inl y
/-- Asking the register for its number. -/
def look : Bool → X ⊕ Bool := fun i => Sum.inr i

theorem register_P (e : X) (w : List (Bool → X ⊕ Bool)) : (D.register e).P w =
    (D.go e (w.map fun Q => Q true) + D.go e (w.map fun Q => Q false)) / 2 := rfl

/-- What a state is: the probabilities of the two numbers, and for each of them a state of the
    qubit. -/
theorem register_state {e : X} (x : (D.register e).State) : ∃ (a b : ℝ) (s t : X), 0 ≤ a ∧ 0 ≤ b ∧
    a + b = 1 ∧ ∀ v, x.prob v = a * D.go s (v.map fun Q => Q true) + b * D.go t (v.map fun Q => Q false) := by
  obtain ⟨w, hw, h⟩ := x.2
  rw [D.register_P] at hw
  set p := D.go e (w.map fun Q => Q true) with hp
  set q := D.go e (w.map fun Q => Q false) with hq
  have p0 : 0 ≤ p := D.go_nonneg _ _
  have q0 : 0 ≤ q := D.go_nonneg _ _
  have s0 : 0 < p + q := by linarith
  refine ⟨p / (p + q), q / (p + q), fin e (w.map fun Q => Q true), fin e (w.map fun Q => Q false),
    by positivity, by positivity, by rw [← add_div, div_self s0.ne'], fun v => ?_⟩
  show x.1 v = _
  rw [h, D.register_P, D.register_P, List.map_append, List.map_append, D.go_append, D.go_append, ← hp,
    ← hq]
  field_simp

/-- An answer is certain if it is certain for each number that the register can hold. -/
theorem certain_iff {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (p1 : p ≤ 1)
    (q1 : q ≤ 1) : a * p + b * q = 1 ↔ (a = 0 ∨ p = 1) ∧ (b = 0 ∨ q = 1) := by
  have k1 : a * p ≤ a := by nlinarith
  have k2 : b * q ≤ b := by nlinarith
  constructor
  · intro h
    have e1 : a * p = a := by linarith
    have e2 : b * q = b := by linarith
    refine ⟨?_, ?_⟩
    · by_cases h0 : a = 0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (by rw [e1, mul_one]))
    · by_cases h0 : b = 0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (by rw [e2, mul_one]))
  · rintro ⟨h1, h2⟩
    have e1 : a * p = a := by rcases h1 with h | h <;> rw [h] <;> ring
    have e2 : b * q = b := by rcases h2 with h | h <;> rw [h] <;> ring
    rw [e1, e2, hab]

open World

/-- **Without *no certainty comes free* the qubit has no law.**  What is certain together can be
    asked at once, the chain law holds, and the question about the register is open and has no order
    with those about the qubit.  But the numbers of the qubit are arbitrary. -/
theorem register_works {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) :
    (∀ x : (D.register e).State, ∃ a, ∀ y : (D.register e).State, y.prob [a] = 1 ↔
      ∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) ∧
    (D.register e).ChainLaw ∧
    ¬ (∀ x y : (D.register e).State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y) ∧
    (∃ x : (D.register e).State, OpenIn x look) ∧ (∀ y, (D.register e).NoOrder look (ask y)) ∧
    ∀ x y (s : (D.register e).State), s.prob [ask x] = 1 → s.prob [ask y] = D.p x y := by
  classical
  have one : ∀ (s : X) (l : X ⊕ Bool), D.go s [l] = D.pr s l := fun s l => mul_one _
  have cert : ∀ {a b : ℝ} {s t : X} {x : (D.register e).State}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∀ v, x.prob v = a * D.go s (v.map fun Q => Q true) + b * D.go t (v.map fun Q => Q false)) →
      ∀ Q, x.prob [Q] = 1 ↔ (a = 0 ∨ D.pr s (Q true) = 1) ∧ (b = 0 ∨ D.pr t (Q false) = 1) := by
    intro a b s t x ha hb hab h Q
    rw [h]
    show a * D.go s [Q true] + b * D.go t [Q false] = 1 ↔ _
    rw [one, one]
    exact certain_iff ha hb hab (D.pr_le_one _ _) (D.pr_le_one _ _)
  refine ⟨fun x => ?_, ?_, fun free => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, s, t, ha, hb, hab, hx⟩ := D.register_state x
    let R : Bool → X ⊕ Bool := fun i => match i with
      | true => if a = 0 then Sum.inr false else Sum.inl s
      | false => if b = 0 then Sum.inr false else Sum.inl t
    have hR : x.prob [R] = 1 := by
      rw [cert ha hb hab hx]
      constructor
      · by_cases h : a = 0
        · exact Or.inl h
        · right; show D.pr s (if a = 0 then _ else _) = 1; rw [if_neg h]; exact (D.one_iff s s).2 rfl
      · by_cases h : b = 0
        · exact Or.inl h
        · right; show D.pr t (if b = 0 then _ else _) = 1; rw [if_neg h]; exact (D.one_iff t t).2 rfl
    refine ⟨R, fun y => ⟨fun h Q hQ => ?_, fun h => h R hR⟩⟩
    obtain ⟨a', b', s', t', ha', hb', hab', hy⟩ := D.register_state y
    rw [cert ha' hb' hab' hy] at h ⊢
    rw [cert ha hb hab hx] at hQ
    refine ⟨h.1.imp_right fun k => ?_, h.2.imp_right fun k => ?_⟩
    · have k' : D.pr s' (if a = 0 then Sum.inr false else Sum.inl s) = 1 := k
      by_cases h0 : a = 0
      · rw [if_pos h0] at k'; exact absurd k' zero_ne_one
      · rw [if_neg h0] at k'
        rw [(D.one_iff s' s).1 k']; exact hQ.1.resolve_left h0
    · have k' : D.pr t' (if b = 0 then Sum.inr false else Sum.inl t) = 1 := k
      by_cases h0 : b = 0
      · rw [if_pos h0] at k'; exact absurd k' zero_ne_one
      · rw [if_neg h0] at k'
        rw [(D.one_iff t' t).1 k']; exact hQ.2.resolve_left h0
  · -- the chain law, for each number of the register
    intro Q R h w
    have lift : ∀ (i : Bool) (u : List (X ⊕ Bool)), ∃ v : List (Bool → X ⊕ Bool),
        (v.map fun Q => Q i) = u := by
      intro i u
      exact ⟨u.map fun l _ => l, by rw [List.map_map]; exact List.map_id _⟩
    have both : ∀ w : List (Bool → X ⊕ Bool), D.go e (w.map (fun Q => Q true) ++ [D.op (Q true), R true]) = 0 ∧
        D.go e (w.map (fun Q => Q false) ++ [D.op (Q false), R false]) = 0 := by
      intro w
      have k := h w
      rw [D.register_P, List.map_append, List.map_append] at k
      have k1 := D.go_nonneg e (w.map (fun Q => Q true) ++ [D.op (Q true), R true])
      have k2 := D.go_nonneg e (w.map (fun Q => Q false) ++ [D.op (Q false), R false])
      have k3 : (D.go e (w.map (fun Q => Q true) ++ [D.op (Q true), R true]) +
        D.go e (w.map (fun Q => Q false) ++ [D.op (Q false), R false])) / 2 = 0 := k
      constructor <;> linarith
    have c1 := D.free_chain h1 h2 (Q true) (R true) (fun u => by
      obtain ⟨v, rfl⟩ := lift true u; exact (both v).1) (w.map fun Q => Q true)
    have c2 := D.free_chain h1 h2 (Q false) (R false) (fun u => by
      obtain ⟨v, rfl⟩ := lift false u; exact (both v).2) (w.map fun Q => Q false)
    rw [D.register_P, D.register_P, List.map_append, List.map_append, List.map_append, List.map_append]
    show (D.go e (_ ++ [Q true, R true]) + D.go e (_ ++ [Q false, R false])) / 2 =
      (D.go e (_ ++ [R true]) + D.go e (_ ++ [R false])) / 2
    rw [show D.go e (w.map (fun Q => Q true) ++ [Q true, R true]) = _ from c1,
      show D.go e (w.map (fun Q => Q false) ++ [Q false, R false]) = _ from c2]
    rfl
  · -- to look at the register leaves all that was certain
    have p : 0 < (own (D.register e)).prob [look] := by
      show 0 < (D.register e).P [look]
      rw [D.register_P]
      show 0 < (D.go e [Sum.inr true] + D.go e [Sum.inr false]) / 2
      rw [one, one]; show (0 : ℝ) < (1 + 0) / 2; norm_num
    have k := free (own (D.register e)) ((own (D.register e)).run [look] p) fun Q hQ => by
      have h0 : ∀ v, (own (D.register e)).prob v =
          (1 / 2) * D.go e (v.map fun Q => Q true) + (1 / 2) * D.go e (v.map fun Q => Q false) := by
        intro v
        show (D.register e).P v = _
        rw [D.register_P]; ring
      have h1 := ((cert (by norm_num) (by norm_num) (by norm_num) h0 Q).1 hQ).1.resolve_left
        (by norm_num)
      rw [State.run_prob, h0, h0]
      show (1 / 2 * (D.pr e (Sum.inr true) * D.go e [Q true]) +
        1 / 2 * (D.pr e (Sum.inr false) * D.go e [Q false])) /
          (1 / 2 * D.go e [Sum.inr true] + 1 / 2 * D.go e [Sum.inr false]) = 1
      rw [one, one, one, one, h1]
      show (1 / 2 * ((1 : ℝ) * 1) + 1 / 2 * (0 * _)) / (1 / 2 * 1 + 1 / 2 * 0) = 1
      norm_num
    have k2 := congrArg (fun x : (D.register e).State => x.prob [look]) k
    simp only [Premise1.run_certain] at k2
    have k3 : (own (D.register e)).prob [look] = 1 / 2 := by
      show (D.register e).P [look] = _
      rw [D.register_P]
      show (D.go e [Sum.inr true] + D.go e [Sum.inr false]) / 2 = _
      rw [one, one]; show ((1 : ℝ) + 0) / 2 = _; norm_num
    rw [k3] at k2; norm_num at k2
  · refine ⟨own _, ?_, ?_⟩
    · show 0 < (D.register e).P [look]
      rw [D.register_P]
      show 0 < (D.go e [Sum.inr true] + D.go e [Sum.inr false]) / 2
      rw [one, one]; show (0 : ℝ) < (1 + 0) / 2; norm_num
    · show 0 < (D.register e).P [(D.register e).no look]
      rw [D.register_P]
      show 0 < (D.go e [Sum.inr false] + D.go e [Sum.inr true]) / 2
      rw [one, one]; show (0 : ℝ) < (0 + 1) / 2; norm_num
  · -- the two questions have no order
    intro y B₁ B₂ hb1 hb2 u v
    have sw : ∀ (x : X) (c : Bool) (z : X) (v : List (X ⊕ Bool)),
        D.go x (Sum.inr c :: Sum.inl z :: v) = D.go x (Sum.inl z :: Sum.inr c :: v) := by
      intro x c z v
      show D.pr x (Sum.inr c) * (D.p x z * D.go z v) = D.p x z * (D.pr z (Sum.inr c) * D.go z v)
      have : D.pr x (Sum.inr c) = D.pr z (Sum.inr c) := by cases c <;> rfl
      rw [this]; ring
    have s1 : ∀ i, ∃ c, B₁ i = Sum.inr c := by
      intro i; rcases hb1 with rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨!i, rfl⟩
    have s2 : ∀ i, ∃ z, B₂ i = Sum.inl z := by
      intro i; rcases hb2 with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨D.star y, rfl⟩
    have each : ∀ i, D.go e ((u ++ B₁ :: B₂ :: v).map fun Q => Q i) =
        D.go e ((u ++ B₂ :: B₁ :: v).map fun Q => Q i) := by
      intro i
      obtain ⟨c, hc⟩ := s1 i
      obtain ⟨z, hz⟩ := s2 i
      rw [List.map_append, List.map_append, D.go_append, D.go_append]
      show _ * D.go _ (B₁ i :: B₂ i :: _) = _ * D.go _ (B₂ i :: B₁ i :: _)
      rw [hc, hz, sw]
    rw [D.register_P, D.register_P, each, each]
  · intro x y s hs
    obtain ⟨a, b, s', t', ha, hb, hab, h⟩ := D.register_state s
    have k := (cert ha hb hab h _).1 hs
    rw [h]
    show a * D.go s' [Sum.inl y] + b * D.go t' [Sum.inl y] = _
    rw [one, one]
    show a * D.p s' y + b * D.p t' y = _
    have e1 : a * D.p s' y = a * D.p x y := by
      rcases k.1 with h0 | h0
      · rw [h0]; ring
      · rw [(D.one_iff s' x).1 h0]
    have e2 : b * D.p t' y = b * D.p x y := by
      rcases k.2 with h0 | h0
      · rw [h0]; ring
      · rw [(D.one_iff t' x).1 h0]
    rw [e1, e2, ← add_mul, hab, one_mul]

end Pairs

end ChainLaw
