import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphs with costs, and their free completion: one step

A graph without four-cycles carries costs `D` and `A` with the walk identity.  A common neighbour is inserted
for **all** pairs without one at the same time.  The condition `far` holds for every pair without a common
neighbour and is kept by the step.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-- **A graph with a cost pair.**  `D` is meant for pairs that are not adjacent, `A` for pairs that are
    adjacent or have a common neighbour. -/
structure CG (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irr : ∀ x, ¬ adj x x
  no4 : ∀ {x y i j}, x ≠ y → adj i x → adj i y → adj j x → adj j y → i = j
  D : V → V → ℝ
  A : V → V → ℝ
  Ds : ∀ x y, D x y = D y x
  As : ∀ x y, A x y = A y x
  D0 : ∀ x, D x x = 0
  Dp : ∀ {x y}, x ≠ y → ¬ adj x y → 0 < D x y
  Aa : ∀ {x y}, adj x y → A x y = 0
  Ap : ∀ {x y i}, x ≠ y → ¬ adj x y → adj i x → adj i y → 0 < A x y
  /-- the walk identity -/
  walk : ∀ {x i j y}, adj x i → adj i j → adj j y → x ≠ j → i ≠ y → D x y = A x j + A i y
  /-- a pair without a common neighbour is far from the neighbours of the other point -/
  far : ∀ {a b}, a ≠ b → (∀ i, adj i a → ¬ adj i b) → ∃ ε > 0, ∀ x, adj x a → x ≠ b → ε ≤ D x b

namespace CG

open Classical

variable {V : Type} (G : CG V)

/-- a pair of vertices without a common neighbour -/
def Far (a b : V) : Prop := a ≠ b ∧ ∀ i, G.adj i a → ¬ G.adj i b

variable {G}

theorem Far.symm {a b : V} (h : G.Far a b) : G.Far b a := ⟨h.1.symm, fun i h1 h2 => h.2 i h2 h1⟩

theorem A_nonneg {x y i : V} (xy : x ≠ y) (h1 : G.adj i x) (h2 : G.adj i y) : 0 ≤ G.A x y := by
  by_cases h : G.adj x y
  · rw [G.Aa h]
  · exact (G.Ap xy h h1 h2).le

variable (G) in
/-- the new vertices: the pairs without a common neighbour -/
def Pr : Type := {s : Sym2 V // ∃ a b, s = s(a, b) ∧ G.Far a b}

/-- the ends of a new vertex -/
def Ends (z : G.Pr) (a b : V) : Prop := z.1 = s(a, b)

theorem Ends.symm {z : G.Pr} {a b : V} (h : Ends z a b) : Ends z b a := h.trans Sym2.eq_swap

theorem Ends.far {z : G.Pr} {a b : V} (h : Ends z a b) : G.Far a b := by
  obtain ⟨c, d, e, f⟩ := z.2
  rcases Sym2.eq_iff.1 (Eq.trans (Eq.symm h) e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact f
  · exact f.symm

theorem Ends.pair {z : G.Pr} {a b c d : V} (h : Ends z a b) (h' : Ends z c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := Sym2.eq_iff.1 (Eq.trans (Eq.symm h) h')

theorem Ends.right {z : G.Pr} {a b c : V} (h : Ends z a b) (h' : Ends z a c) : b = c := by
  rcases h.pair h' with ⟨-, e⟩ | ⟨e1, e2⟩
  · exact e
  · exact e2.trans e1

theorem Ends.of_ne {z : G.Pr} {a b c d : V} (h : Ends z a b) (h' : Ends z c d) (ac : a ≠ c) :
    Ends z a c := by
  rcases h.pair h' with ⟨e, -⟩ | ⟨e1, e2⟩
  · exact absurd e ac
  · rw [← e2]; exact h

theorem ends_unique {z z' : G.Pr} {a b : V} (h : Ends z a b) (h' : Ends z' a b) : z = z' :=
  Subtype.ext (Eq.trans h (Eq.symm h'))

theorem exists_ends (z : G.Pr) : ∃ a b, Ends z a b := by
  obtain ⟨a, b, e, -⟩ := z.2; exact ⟨a, b, e⟩

theorem Far.exists_z {a b : V} (h : G.Far a b) : ∃ z : G.Pr, Ends z a b := ⟨⟨s(a, b), a, b, rfl, h⟩, rfl⟩

/-- the length of a new edge -/
theorem exists_r (z : G.Pr) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / 2 ∧ ∀ a b, Ends z a b →
    (G.adj a b → r = 0) ∧ (¬ G.adj a b → 0 < r) ∧ ∀ x, G.adj x a → x ≠ b → 3 * r ≤ G.D x b := by
  obtain ⟨a, b, h⟩ := exists_ends z
  obtain ⟨ε, ε0, h1⟩ := G.far h.far.1 h.far.2
  obtain ⟨δ, δ0, h2⟩ := G.far h.symm.far.1 h.symm.far.2
  by_cases ab : G.adj a b
  · refine ⟨0, le_rfl, by norm_num, fun c d h' => ⟨fun _ => rfl, fun k => ?_, fun x hx xd => ?_⟩⟩
    · rcases h.pair h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ab k
      · exact absurd (G.symm ab) k
    · rw [mul_zero]
      rcases h.pair h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ε0.le.trans (h1 x hx xd)
      · exact δ0.le.trans (h2 x hx xd)
  · refine ⟨min (1 / 2) (min (ε / 3) (δ / 3)), by positivity, min_le_left _ _,
      fun c d h' => ⟨fun k => ?_, fun _ => by positivity, fun x hx xd => ?_⟩⟩
    · rcases h.pair h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd k ab
      · exact absurd (G.symm k) ab
    · have m1 : min (1 / 2) (min (ε / 3) (δ / 3)) ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
      have m2 : min (1 / 2) (min (ε / 3) (δ / 3)) ≤ δ / 3 := (min_le_right _ _).trans (min_le_right _ _)
      rcases h.pair h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := h1 x hx xd; linarith
      · have := h2 x hx xd; linarith

/-- the length of a new edge -/
def r (z : G.Pr) : ℝ := (exists_r z).choose

theorem r0 (z : G.Pr) : 0 ≤ r z := (exists_r z).choose_spec.1
theorem r1 (z : G.Pr) : r z ≤ 1 / 2 := (exists_r z).choose_spec.2.1
theorem Ends.r_adj {z : G.Pr} {a b : V} (h : Ends z a b) (k : G.adj a b) : r z = 0 :=
  ((exists_r z).choose_spec.2.2 a b h).1 k
theorem Ends.r_pos {z : G.Pr} {a b : V} (h : Ends z a b) (k : ¬ G.adj a b) : 0 < r z :=
  ((exists_r z).choose_spec.2.2 a b h).2.1 k
theorem Ends.r_le {z : G.Pr} {a b x : V} (h : Ends z a b) (hx : G.adj x a) (xb : x ≠ b) :
    3 * r z ≤ G.D x b := ((exists_r z).choose_spec.2.2 a b h).2.2 x hx xb

/-- `D(x, b) - r` for a neighbour `x` of `a` -/
theorem Ends.sub_pos {z : G.Pr} {a b x : V} (h : Ends z a b) (hx : G.adj x a) (xb : x ≠ b) :
    0 < G.D x b - r z := by
  have h1 := h.r_le hx xb
  have h2 := G.Dp xb (h.far.2 x hx)
  linarith

theorem Ends.sub_nonneg {z : G.Pr} {a b x : V} (h : Ends z a b) (hx : G.adj x a) :
    0 ≤ G.D x b - r z := by
  by_cases xb : x = b
  · subst xb; rw [G.D0, h.r_adj (G.symm hx), sub_zero]
  · exact (h.sub_pos hx xb).le

/-! ### Triples -/

/-- the cost of a triple, for a pair `a`, `b` without a common neighbour -/
def U (a b c : V) (t : ℝ) : Prop :=
  (∃ x, G.adj x a ∧ G.adj x c ∧ t = G.D x b + G.A a c) ∨ ∃ x, G.adj x b ∧ G.adj x c ∧ t = G.D x a + G.A b c

theorem U.symm {a b c : V} {t : ℝ} (h : U (G := G) a b c t) : U (G := G) b a c t := Or.symm h

theorem U.unique {a b c : V} (F : G.Far a b) (ac : a ≠ c) (bc : b ≠ c) {t t' : ℝ}
    (h : U (G := G) a b c t) (h' : U (G := G) a b c t') : t = t' := by
  have mix : ∀ {a b : V}, G.Far a b → a ≠ c → b ≠ c → ∀ {x w : V}, G.adj x a → G.adj x c → G.adj w b →
      G.adj w c → G.D x b + G.A a c = G.D w a + G.A b c := by
    intro a b F ac bc x w h1 h2 h3 h4
    have xw : x ≠ w := fun e => F.2 x h1 (by rw [e]; exact h3)
    have e1 := G.walk h2 (G.symm h4) h3 xw bc.symm
    have e2 := G.walk h4 (G.symm h2) h1 xw.symm ac.symm
    rw [e1, e2, G.As w x, G.As c b, G.As c a]; ring
  rcases h with ⟨x, h1, h2, rfl⟩ | ⟨x, h1, h2, rfl⟩ <;> rcases h' with ⟨w, h3, h4, rfl⟩ | ⟨w, h3, h4, rfl⟩
  · rw [G.no4 ac h1 h2 h3 h4]
  · exact mix F ac bc h1 h2 h3 h4
  · exact mix F.symm bc ac h1 h2 h3 h4
  · rw [G.no4 bc h1 h2 h3 h4]

/-- the cost of a triple, or `2` if nothing prescribes it -/
def T (a b c : V) : ℝ := if h : ∃ t, U (G := G) a b c t then h.choose else 2

theorem T_eq {a b c : V} (F : G.Far a b) (ac : a ≠ c) (bc : b ≠ c) {t : ℝ} (h : U (G := G) a b c t) :
    T (G := G) a b c = t := by
  have : ∃ t, U (G := G) a b c t := ⟨t, h⟩
  unfold T
  rw [dif_pos this]
  exact this.choose_spec.unique F ac bc h

theorem T_none {a b c : V} (h : ¬ ∃ t, U (G := G) a b c t) : T (G := G) a b c = 2 := dif_neg h

theorem T_symm {a b c : V} (F : G.Far a b) (ac : a ≠ c) (bc : b ≠ c) :
    T (G := G) a b c = T (G := G) b a c := by
  by_cases h : ∃ t, U (G := G) a b c t
  · obtain ⟨t, h⟩ := h
    rw [T_eq F ac bc h, T_eq F.symm bc ac h.symm]
  · rw [T_none h, T_none fun ⟨t, k⟩ => h ⟨t, k.symm⟩]

theorem T_swap {a b c : V} (F : G.Far a b) (F' : G.Far a c) (bc : b ≠ c) :
    T (G := G) a b c = T (G := G) a c b := by
  have key : ∀ {b c : V}, G.Far a c → ∀ {t}, U (G := G) a b c t → U (G := G) a c b t := by
    intro b c F' t h
    rcases h with ⟨x, h1, h2, -⟩ | ⟨x, h1, h2, rfl⟩
    · exact absurd h2 (F'.2 x h1)
    · exact Or.inr ⟨x, h2, h1, by rw [G.As b c]⟩
  by_cases h : ∃ t, U (G := G) a b c t
  · obtain ⟨t, h⟩ := h
    rw [T_eq F F'.1 bc h, T_eq F' F.1 bc.symm (key F' h)]
  · rw [T_none h, T_none fun ⟨t, k⟩ => h ⟨t, key F k⟩]

theorem Ends.T_pos {z : G.Pr} {a b c : V} (h : Ends z a b) (ac : a ≠ c) (bc : b ≠ c) :
    r z < T (G := G) a b c := by
  have half : ∀ {a b : V}, Ends z a b → a ≠ c → ∀ {x : V}, G.adj x a → G.adj x c →
      r z < G.D x b + G.A a c := by
    intro a b h ac x h1 h2
    by_cases xb : x = b
    · subst xb
      rw [G.D0, h.r_adj (G.symm h1), zero_add]
      exact G.Ap ac (fun k => h.far.2 c (G.symm k) (G.symm h2)) h1 h2
    · have := h.sub_pos h1 xb
      have := A_nonneg ac h1 h2
      linarith
  by_cases k : ∃ t, U (G := G) a b c t
  · obtain ⟨t, k⟩ := k
    rw [T_eq h.far ac bc k]
    rcases k with ⟨x, h1, h2, rfl⟩ | ⟨x, h1, h2, rfl⟩
    · exact half h ac h1 h2
    · exact half h.symm bc h1 h2
  · rw [T_none k]; have := r1 z; linarith

/-! ### The new values -/

/-- between two new vertices -/
def Ed (z z' : G.Pr) (t : ℝ) : Prop :=
  ∃ a b x d, Ends z a b ∧ Ends z' x d ∧ G.adj a x ∧ t = (G.D x b - r z) + (G.D a d - r z')

theorem Ed.symm {z z' : G.Pr} {t : ℝ} (h : Ed z z' t) : Ed z' z t := by
  obtain ⟨a, b, x, d, h1, h2, h3, rfl⟩ := h
  exact ⟨x, d, a, b, h2, h1, G.symm h3, add_comm _ _⟩

theorem Ed.unique {z z' : G.Pr} {t t' : ℝ} (h : Ed z z' t) (h' : Ed z z' t') : t = t' := by
  obtain ⟨a, b, x, d, h1, h2, h3, rfl⟩ := h
  obtain ⟨a', b', x', d', k1, k2, k3, rfl⟩ := h'
  rcases h1.pair k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.pair k2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd k3 (h2.far.2 a h3)
  · exact absurd (G.symm k3) (h1.far.2 x (G.symm h3))
  · rw [G.Ds x b, G.Ds a d]; ring

/-- `D` after the step -/
def D' : V ⊕ G.Pr → V ⊕ G.Pr → ℝ
  | .inl a, .inl b => G.D a b
  | .inr z, .inl c => T (G := G) (exists_ends z).choose (exists_ends z).choose_spec.choose c - r z
  | .inl c, .inr z => T (G := G) (exists_ends z).choose (exists_ends z).choose_spec.choose c - r z
  | .inr z, .inr z' => if z = z' then 0 else if h : ∃ t, Ed z z' t then h.choose else 2

/-- a new vertex and a neighbour of one of its ends -/
def Aw (z : G.Pr) (x : V) (t : ℝ) : Prop := ∃ a b, Ends z a b ∧ G.adj x a ∧ t = G.D x b - r z

theorem Aw.unique {z : G.Pr} {x : V} {t t' : ℝ} (h : Aw z x t) (h' : Aw z x t') : t = t' := by
  obtain ⟨a, b, h1, h2, rfl⟩ := h
  obtain ⟨a', b', k1, k2, rfl⟩ := h'
  rcases h1.pair k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd k2 (h1.far.2 x h2)

/-- two new vertices with a common end -/
def Az (z z' : G.Pr) (t : ℝ) : Prop :=
  ∃ a b c, Ends z a b ∧ Ends z' a c ∧ b ≠ c ∧ t = T (G := G) a b c - r z - r z'

theorem Az.unique {z z' : G.Pr} {t t' : ℝ} (h : Az z z' t) (h' : Az z z' t') : t = t' := by
  obtain ⟨a, b, c, h1, h2, bc, rfl⟩ := h
  obtain ⟨a', b', c', k1, k2, bc', rfl⟩ := h'
  rcases h1.pair k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h2.right k2]
  · -- the common end would be another one, so the pairs would be equal
    exact absurd (h2.of_ne k2 h1.far.1) (fun k => bc (by
      have := h2.right k; exact this.symm))

theorem Az.symm {z z' : G.Pr} {t : ℝ} (h : Az z z' t) : Az z' z t := by
  obtain ⟨a, b, c, h1, h2, bc, rfl⟩ := h
  refine ⟨a, c, b, h2, h1, bc.symm, ?_⟩
  rw [T_swap h1.far h2.far bc]; ring

/-- `A` after the step -/
def A' : V ⊕ G.Pr → V ⊕ G.Pr → ℝ
  | .inl a, .inl b => if h : ∃ z : G.Pr, Ends z a b then r h.choose else G.A a b
  | .inr z, .inl x => if h : ∃ t, Aw z x t then h.choose else 0
  | .inl x, .inr z => if h : ∃ t, Aw z x t then h.choose else 0
  | .inr z, .inr z' => if h : ∃ t, Az z z' t then h.choose else 0

/-- adjacency after the step -/
def adj' : V ⊕ G.Pr → V ⊕ G.Pr → Prop
  | .inl a, .inl b => G.adj a b
  | .inr z, .inl a => ∃ b, Ends z a b
  | .inl a, .inr z => ∃ b, Ends z a b
  | .inr _, .inr _ => False

theorem D'_symm (x y : V ⊕ G.Pr) : D' x y = D' y x := by
  rcases x with a | z <;> rcases y with b | z'
  · exact G.Ds a b
  · rfl
  · rfl
  · show ite _ _ _ = ite _ _ _
    by_cases e : z = z'
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
      by_cases h : ∃ t, Ed z z' t
      · have h' : ∃ t, Ed z' z t := ⟨_, h.choose_spec.symm⟩
        rw [dif_pos h, dif_pos h']; exact h.choose_spec.unique h'.choose_spec.symm
      · rw [dif_neg h, dif_neg fun ⟨t, k⟩ => h ⟨t, k.symm⟩]

theorem A'_symm (x y : V ⊕ G.Pr) : A' x y = A' y x := by
  rcases x with a | z <;> rcases y with b | z'
  · show dite _ _ _ = dite _ _ _
    by_cases h : ∃ z : G.Pr, Ends z a b
    · have h' : ∃ z : G.Pr, Ends z b a := ⟨_, h.choose_spec.symm⟩
      rw [dif_pos h, dif_pos h', ends_unique h.choose_spec h'.choose_spec.symm]
    · rw [dif_neg h, dif_neg fun ⟨z, k⟩ => h ⟨z, k.symm⟩, G.As]
  · rfl
  · rfl
  · show dite _ _ _ = dite _ _ _
    by_cases h : ∃ t, Az z z' t
    · have h' : ∃ t, Az z' z t := ⟨_, h.choose_spec.symm⟩
      rw [dif_pos h, dif_pos h']; exact h.choose_spec.unique h'.choose_spec.symm
    · rw [dif_neg h, dif_neg fun ⟨t, k⟩ => h ⟨t, k.symm⟩]

theorem adj'_symm {x y : V ⊕ G.Pr} (h : adj' x y) : adj' y x := by
  rcases x with a | z <;> rcases y with b | z'
  · exact G.symm h
  · exact h
  · exact h
  · exact h

theorem Ends.D'_eq {z : G.Pr} {a b c : V} (h : Ends z a b) (ac : a ≠ c) (bc : b ≠ c) :
    D' (.inr z) (.inl c) = T (G := G) a b c - r z := by
  show T (G := G) (exists_ends z).choose (exists_ends z).choose_spec.choose c - r z = _
  have k : Ends z _ _ := (exists_ends z).choose_spec.choose_spec
  refine congrArg (· - r z) ?_
  rcases h.pair k with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact congrArg₂ (fun u v => T (G := G) u v c) e1.symm e2.symm
  · exact (congrArg₂ (fun u v => T (G := G) u v c) e2.symm e1.symm).trans (T_symm h.far ac bc).symm

theorem Ed.D'_eq {z z' : G.Pr} {t : ℝ} (zz : z ≠ z') (h : Ed z z' t) : D' (.inr z) (.inr z') = t := by
  have k : ∃ t, Ed z z' t := ⟨t, h⟩
  show ite _ _ _ = _
  rw [if_neg zz, dif_pos k]; exact k.choose_spec.unique h

theorem D'_none {z z' : G.Pr} (zz : z ≠ z') (h : ¬ ∃ t, Ed z z' t) : D' (.inr z) (.inr z') = 2 := by
  show ite _ _ _ = _
  rw [if_neg zz, dif_neg h]

theorem Ends.A'_eq {z : G.Pr} {a b : V} (h : Ends z a b) : A' (.inl a) (.inl b : V ⊕ G.Pr) = r z := by
  have k : ∃ z : G.Pr, Ends z a b := ⟨z, h⟩
  show dite _ _ _ = _
  rw [dif_pos k, ends_unique k.choose_spec h]

/-- the old values stay for pairs with a common neighbour -/
theorem A'_old {a b i : V} (h1 : G.adj i a) (h2 : G.adj i b) : A' (.inl a) (.inl b : V ⊕ G.Pr) = G.A a b :=
  dif_neg fun ⟨_, h⟩ => h.far.2 i h1 h2

/-- and for adjacent pairs -/
theorem A'_adj {a b : V} (h : G.adj a b) : A' (.inl a) (.inl b : V ⊕ G.Pr) = G.A a b := by
  by_cases k : ∃ z : G.Pr, Ends z a b
  · obtain ⟨z, k⟩ := k; rw [k.A'_eq, k.r_adj h, G.Aa h]
  · exact dif_neg k

theorem Aw.A'_eq {z : G.Pr} {x : V} {t : ℝ} (h : Aw z x t) : A' (.inr z) (.inl x) = t := by
  have k : ∃ t, Aw z x t := ⟨t, h⟩
  show dite _ _ _ = _
  rw [dif_pos k]; exact k.choose_spec.unique h

theorem Az.A'_eq {z z' : G.Pr} {t : ℝ} (h : Az z z' t) : A' (.inr z) (.inr z') = t := by
  have k : ∃ t, Az z z' t := ⟨t, h⟩
  show dite _ _ _ = _
  rw [dif_pos k]; exact k.choose_spec.unique h

theorem Ends.A'_end {z : G.Pr} {a b : V} (h : Ends z a b) : A' (.inr z) (.inl a) = 0 := by
  by_cases k : ∃ t, Aw z a t
  · obtain ⟨t, k⟩ := k
    rw [k.A'_eq]
    obtain ⟨a', b', k1, k2, rfl⟩ := k
    rcases h.pair k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd k2 (G.irr _)
    · rw [G.D0, h.r_adj k2, sub_zero]
  · exact dif_neg k

/-! ### The step -/

theorem walk_noo {z : G.Pr} {i j y : V} (h1 : adj' (.inr z) (.inl i : V ⊕ G.Pr)) (h2 : G.adj i j)
    (h3 : G.adj j y) (iy : i ≠ y) :
    D' (.inr z) (.inl y) = A' (.inr z) (.inl j) + A' (.inl i) (.inl y : V ⊕ G.Pr) := by
  obtain ⟨b, h⟩ := h1
  have yb : b ≠ y := fun e => h.far.2 j (G.symm h2) (e ▸ h3)
  have aw : Aw z j (G.D j b - r z) := ⟨i, b, h, G.symm h2, rfl⟩
  rw [A'_old (G.symm h2) h3, aw.A'_eq, h.D'_eq iy yb,
    T_eq h.far iy yb (Or.inl ⟨j, G.symm h2, h3, rfl⟩)]
  ring

theorem walk_onoo {z : G.Pr} {x j y : V} (h1 : adj' (.inl x) (.inr z : V ⊕ G.Pr))
    (h2 : adj' (.inr z) (.inl j : V ⊕ G.Pr)) (h3 : G.adj j y) (xj : x ≠ j) :
    G.D x y = A' (.inl x) (.inl j : V ⊕ G.Pr) + A' (.inr z) (.inl y) := by
  obtain ⟨b, h⟩ := h1
  obtain ⟨c, h'⟩ := h2
  have k := h.of_ne h' xj
  have aw : Aw z y (G.D y x - r z) := ⟨j, x, k.symm, G.symm h3, rfl⟩
  rw [k.A'_eq, aw.A'_eq, G.Ds x y]; ring

theorem walk_nono {z z' : G.Pr} {i y : V} (h1 : adj' (.inr z) (.inl i : V ⊕ G.Pr))
    (h2 : adj' (.inl i) (.inr z' : V ⊕ G.Pr)) (h3 : adj' (.inr z') (.inl y : V ⊕ G.Pr)) (zz : z ≠ z')
    (iy : i ≠ y) : D' (.inr z) (.inl y) = A' (.inr z) (.inr z') + A' (.inl i) (.inl y : V ⊕ G.Pr) := by
  obtain ⟨b, h⟩ := h1
  obtain ⟨c, h'⟩ := h2
  obtain ⟨d, h''⟩ := h3
  have k := h'.of_ne h'' iy
  have yb : b ≠ y := fun e => zz (ends_unique h (e ▸ k))
  have az : Az z z' (T (G := G) i b y - r z - r z') := ⟨i, b, y, h, k, yb, rfl⟩
  rw [az.A'_eq, k.A'_eq, h.D'_eq iy yb]; ring

theorem walk_noon {z z' : G.Pr} {i j : V} (h1 : adj' (.inr z) (.inl i : V ⊕ G.Pr)) (h2 : G.adj i j)
    (h3 : adj' (.inl j) (.inr z' : V ⊕ G.Pr)) :
    D' (.inr z) (.inr z') = A' (.inr z) (.inl j) + A' (.inl i) (.inr z' : V ⊕ G.Pr) := by
  obtain ⟨b, h⟩ := h1
  obtain ⟨d, h'⟩ := h3
  have a1 : Aw z j (G.D j b - r z) := ⟨i, b, h, G.symm h2, rfl⟩
  have a2 : Aw z' i (G.D i d - r z') := ⟨j, d, h', h2, rfl⟩
  rw [A'_symm (.inl i) (.inr z'), a1.A'_eq, a2.A'_eq]
  by_cases zz : z = z'
  · subst zz
    have ij : i ≠ j := fun e => G.irr j (e ▸ h2)
    have k := h.of_ne h' ij
    have e1 := h.right k
    have e2 := h'.right k.symm
    subst e1 e2
    rw [G.D0, G.D0, h.r_adj h2, sub_zero, add_zero]
    exact if_pos rfl
  · exact Ed.D'_eq zz ⟨i, b, j, d, h, h', h2, rfl⟩

theorem walk' {x i j y : V ⊕ G.Pr} (h1 : adj' x i) (h2 : adj' i j) (h3 : adj' j y) (xj : x ≠ j)
    (iy : i ≠ y) : D' x y = A' x j + A' i y := by
  rcases x with x | z <;> rcases i with i | w <;> rcases j with j | w' <;> rcases y with y | z'
  -- all old
  · have h1 : G.adj x i := h1
    have h2 : G.adj i j := h2
    have h3 : G.adj j y := h3
    rw [A'_old (G.symm h1) h2, A'_old (G.symm h2) h3]
    exact G.walk h1 h2 h3 (fun e => xj (by rw [e])) fun e => iy (by rw [e])
  · rw [D'_symm, A'_symm (.inl x), A'_symm (.inl i), add_comm]
    exact walk_noo (adj'_symm h3) (G.symm h2) (G.symm h1) fun e => xj (by rw [e])
  · have := walk_onoo (adj'_symm h3) (adj'_symm h2) (G.symm h1) fun e => iy (by rw [e])
    show G.D x y = _
    rw [A'_symm (.inl x), A'_symm (.inl i), add_comm, G.Ds, this]
  · exact absurd h3 id
  · exact walk_onoo h1 h2 h3 fun e => xj (by rw [e])
  · rw [D'_symm, A'_symm (.inl x), A'_symm (.inr w), add_comm]
    exact walk_nono (adj'_symm h3) (adj'_symm h2) (adj'_symm h1) (fun e => iy (by rw [e]))
      fun e => xj (by rw [e])
  · exact absurd h2 id
  · exact absurd h2 id
  · exact walk_noo h1 h2 h3 fun e => iy (by rw [e])
  · exact walk_noon h1 h2 h3
  · exact walk_nono h1 h2 h3 (fun e => xj (by rw [e])) fun e => iy (by rw [e])
  · exact absurd h3 id
  · exact absurd h1 id
  · exact absurd h1 id
  · exact absurd h1 id
  · exact absurd h1 id

theorem Ed.pos {z z' : G.Pr} (zz : z ≠ z') {t : ℝ} (h : Ed z z' t) : 0 < t := by
  obtain ⟨a, b, x, d, h1, h2, h3, rfl⟩ := h
  have p1 := h1.sub_nonneg (G.symm h3)
  have p2 := h2.sub_nonneg h3
  by_cases xb : x = b
  · have ad : a ≠ d := fun e => zz (ends_unique h1 (by rw [← xb, e]; exact h2.symm))
    have := h2.sub_pos h3 ad; linarith
  · have := h1.sub_pos (G.symm h3) xb; linarith

theorem D'_pos {x y : V ⊕ G.Pr} (xy : x ≠ y) (h : ¬ adj' x y) : 0 < D' x y := by
  have no : ∀ {z : G.Pr} {c : V}, ¬ adj' (.inr z) (.inl c : V ⊕ G.Pr) →
      0 < D' (.inr z) (.inl c : V ⊕ G.Pr) := by
    intro z c h
    obtain ⟨a, b, k⟩ := exists_ends z
    have ac : a ≠ c := fun e => h ⟨b, e ▸ k⟩
    have bc : b ≠ c := fun e => h ⟨a, e ▸ k.symm⟩
    rw [k.D'_eq ac bc]
    have := k.T_pos ac bc; linarith
  rcases x with a | z <;> rcases y with b | z'
  · exact G.Dp (fun e => xy (by rw [e])) h
  · rw [D'_symm]; exact no fun k => h (adj'_symm k)
  · exact no h
  · have zz : z ≠ z' := fun e => xy (by rw [e])
    by_cases k : ∃ t, Ed z z' t
    · obtain ⟨t, k⟩ := k; rw [k.D'_eq zz]; exact k.pos zz
    · rw [D'_none zz k]; norm_num

theorem A'_pos {x y i : V ⊕ G.Pr} (xy : x ≠ y) (h : ¬ adj' x y) (h1 : adj' i x) (h2 : adj' i y) :
    0 < A' x y := by
  have no : ∀ {z : G.Pr} {x : V} {i : V ⊕ G.Pr}, ¬ adj' (.inr z) (.inl x : V ⊕ G.Pr) → adj' i (.inr z) →
      adj' i (.inl x) → 0 < A' (.inr z) (.inl x : V ⊕ G.Pr) := by
    intro z x i h h1 h2
    rcases i with a | w
    · obtain ⟨b, k⟩ := h1
      have h2 : G.adj a x := h2
      have aw : Aw z x (G.D x b - r z) := ⟨a, b, k, G.symm h2, rfl⟩
      rw [aw.A'_eq]
      exact k.sub_pos (G.symm h2) fun e => h ⟨a, e ▸ k.symm⟩
    · exact absurd h1 id
  rcases x with a | z <;> rcases y with b | z'
  · have ab : a ≠ b := fun e => xy (by rw [e])
    by_cases k : ∃ z : G.Pr, Ends z a b
    · obtain ⟨z, k⟩ := k; rw [k.A'_eq]; exact k.r_pos h
    · rcases i with i | w
      · rw [A'_old h1 h2]; exact G.Ap ab h h1 h2
      · obtain ⟨c, h1⟩ := h1
        obtain ⟨d, h2⟩ := h2
        exact absurd ⟨w, h1.of_ne h2 ab⟩ k
  · rw [A'_symm]; exact no (fun k => h (adj'_symm k)) h2 h1
  · exact no h h1 h2
  · have zz : z ≠ z' := fun e => xy (by rw [e])
    rcases i with v | w
    · obtain ⟨b, k⟩ := h1
      obtain ⟨c, k'⟩ := h2
      have bc : b ≠ c := fun e => zz (ends_unique k (e ▸ k'))
      have az : Az z z' (T (G := G) v b c - r z - r z') := ⟨v, b, c, k, k', bc, rfl⟩
      rw [az.A'_eq]
      by_cases u : ∃ t, U (G := G) v b c t
      · obtain ⟨t, u⟩ := u
        rw [T_eq k.far k'.far.1 bc u]
        rcases u with ⟨x, u1, u2, -⟩ | ⟨x, u1, u2, rfl⟩
        · exact absurd u2 (k'.far.2 x u1)
        · by_cases xv : x = v
          · subst xv
            rw [G.D0, k.r_adj u1, k'.r_adj u2, zero_add, sub_zero, sub_zero]
            exact G.Ap bc (fun e => k.far.2 c (G.symm u2) (G.symm e)) u1 u2
          · have e1 := k.symm.r_le u1 xv
            have e2 := k'.symm.r_le u2 xv
            have e3 := G.Dp xv (k.symm.far.2 x u1)
            have e4 := A_nonneg bc u1 u2
            linarith
      · rw [T_none u]
        have e1 := r1 z; have e2 := r1 z'
        have : (0 : ℝ) < 2 - r z - r z' := by linarith
        exact this
    · exact absurd h1 id

theorem no4' {x y i j : V ⊕ G.Pr} (xy : x ≠ y) (h1 : adj' i x) (h2 : adj' i y) (h3 : adj' j x)
    (h4 : adj' j y) : i = j := by
  -- a new vertex and an old one with two common neighbours
  have no : ∀ {z : G.Pr} {i j c : V}, i ≠ j → adj' (.inl i) (.inr z : V ⊕ G.Pr) →
      adj' (.inl j) (.inr z : V ⊕ G.Pr) → G.adj i c → G.adj j c → False := by
    intro z i j c ij ⟨b, k⟩ ⟨d, k'⟩ h h'
    exact (k.of_ne k' ij).far.2 c (G.symm h) (G.symm h')
  rcases i with i | w <;> rcases j with j | w' <;> rcases x with x | z <;> rcases y with y | z'
  · rw [G.no4 (fun e => xy (by rw [e])) h1 h2 h3 h4]
  · by_contra ij; exact no (fun e => ij (by rw [e])) h2 h4 h1 h3
  · by_contra ij; exact no (fun e => ij (by rw [e])) h1 h3 h2 h4
  · by_contra ij
    have ij : i ≠ j := fun e => ij (by rw [e])
    obtain ⟨b, h1⟩ := h1; obtain ⟨c, h2⟩ := h2; obtain ⟨d, h3⟩ := h3; obtain ⟨e, h4⟩ := h4
    exact xy (by rw [ends_unique (h1.of_ne h3 ij) (h2.of_ne h4 ij)])
  · obtain ⟨b, h3⟩ := h3; obtain ⟨c, h4⟩ := h4
    exact absurd h2 ((h3.of_ne h4 fun e => xy (by rw [e])).far.2 i h1)
  · exact absurd h4 id
  · exact absurd h3 id
  · exact absurd h3 id
  · obtain ⟨b, h1⟩ := h1; obtain ⟨c, h2⟩ := h2
    exact absurd h4 ((h1.of_ne h2 fun e => xy (by rw [e])).far.2 j h3)
  · exact absurd h2 id
  · exact absurd h1 id
  · exact absurd h1 id
  · have ne : x ≠ y := fun e => xy (by rw [e])
    obtain ⟨b, h1⟩ := h1; obtain ⟨c, h2⟩ := h2; obtain ⟨d, h3⟩ := h3; obtain ⟨e, h4⟩ := h4
    rw [ends_unique (h1.of_ne h2 ne) (h3.of_ne h4 ne)]
  · exact absurd h2 id
  · exact absurd h1 id
  · exact absurd h1 id

/-- **every pair of old vertices has a common neighbour after the step** -/
theorem common (a b : V) (ab : a ≠ b) : ∃ i : V ⊕ G.Pr, adj' i (.inl a) ∧ adj' i (.inl b) := by
  by_cases h : ∃ i, G.adj i a ∧ G.adj i b
  · obtain ⟨i, h1, h2⟩ := h; exact ⟨.inl i, h1, h2⟩
  · obtain ⟨z, hz⟩ := Far.exists_z (G := G) ⟨ab, fun i h1 h2 => h ⟨i, h1, h2⟩⟩
    exact ⟨.inr z, ⟨b, hz⟩, ⟨a, hz.symm⟩⟩

/-- the values at an old vertex next to `c` stay away from zero, one half -/
theorem far_half {z : G.Pr} {p q c : V} (hz : Ends z p q) (cp : ¬ G.adj c p) :
    ∃ ε > 0, (∀ x y, G.adj x c → G.adj y p → G.adj y x → p ≠ x → ε ≤ G.D y q + G.A p x - r z) ∧
      ∀ (z' : G.Pr) e, ¬ G.adj c q → Ends z' e c → G.adj e p →
        ε ≤ (G.D p c - r z') + (G.D e q - r z) := by
  obtain ⟨ε₁, e1, h1⟩ := G.far hz.far.1 hz.far.2
  -- the common neighbour of `c` and `q`
  obtain ⟨ε₂, e2, h2⟩ : ∃ ε > 0, ∀ x, G.adj x c → G.adj q x → G.adj q p → p ≠ x → ε ≤ G.A p x := by
    by_cases k : ∃ x, G.adj x c ∧ G.adj q x ∧ G.adj q p ∧ p ≠ x
    · obtain ⟨x, k1, k2, k3, k4⟩ := k
      refine ⟨G.A p x, G.Ap k4 (fun k => hz.far.2 x (G.symm k) (G.symm k2)) k3 k2, fun y l1 l2 _ _ => ?_⟩
      have cq : c ≠ q := fun e => cp (e ▸ k3)
      rw [G.no4 cq k1 (G.symm k2) l1 (G.symm l2)]
    · exact ⟨1, one_pos, fun x k1 k2 k3 k4 => absurd ⟨x, k1, k2, k3, k4⟩ k⟩
  obtain ⟨ε₃, e3, h3⟩ : ∃ ε > 0, p ≠ c → ε ≤ G.D p c := by
    by_cases k : p = c
    · exact ⟨1, one_pos, fun k' => absurd k k'⟩
    · exact ⟨_, G.Dp k fun k' => cp (G.symm k'), fun _ => le_rfl⟩
  refine ⟨min (2 / 3 * ε₁) (min ε₂ (2 / 3 * ε₃)), by positivity, fun x y xc yp yx px => ?_,
    fun z' e cq hz' ep => ?_⟩
  · have m1 : min (2 / 3 * ε₁) (min ε₂ (2 / 3 * ε₃)) ≤ 2 / 3 * ε₁ := min_le_left _ _
    have m2 : min (2 / 3 * ε₁) (min ε₂ (2 / 3 * ε₃)) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
    by_cases yq : y = q
    · subst yq
      rw [G.D0, hz.r_adj (G.symm yp), zero_add, sub_zero]
      exact m2.trans (h2 x xc yx yp px)
    · have l1 := h1 y yp yq
      have l2 := hz.r_le yp yq
      have l3 := A_nonneg px yp yx
      linarith
  · have m1 : min (2 / 3 * ε₁) (min ε₂ (2 / 3 * ε₃)) ≤ 2 / 3 * ε₁ := min_le_left _ _
    have m2 : min (2 / 3 * ε₁) (min ε₂ (2 / 3 * ε₃)) ≤ 2 / 3 * ε₃ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have n1 := hz'.sub_nonneg (G.symm ep)
    have n2 := hz.sub_nonneg ep
    by_cases pc : p = c
    · subst pc
      have eq : e ≠ q := fun k => cq (k ▸ G.symm ep)
      have l1 := h1 e ep eq
      have l2 := hz.r_le ep eq
      linarith
    · have l1 := h3 pc
      have l2 := hz'.r_le (G.symm ep) pc
      linarith

theorem far' {a b : V ⊕ G.Pr} (ab : a ≠ b) (h : ∀ i, adj' i a → ¬ adj' i b) :
    ∃ ε > 0, ∀ x, adj' x a → x ≠ b → ε ≤ D' x b := by
  rcases a with c | w
  · rcases b with e | z
    · obtain ⟨i, h1, h2⟩ := common (G := G) c e fun k => ab (by rw [k])
      exact absurd h2 (h i h1)
    · obtain ⟨p, q, hz⟩ := exists_ends z
      have cp : ¬ G.adj c p := fun k => h (.inl p) (G.symm k) ⟨q, hz⟩
      have cq : ¬ G.adj c q := fun k => h (.inl q) (G.symm k) ⟨p, hz.symm⟩
      obtain ⟨ε₁, e1, h1, h1'⟩ := far_half hz cp
      obtain ⟨ε₂, e2, h2, h2'⟩ := far_half hz.symm cq
      refine ⟨min 1 (min ε₁ ε₂), by positivity, fun x hx xz => ?_⟩
      have m0 : min 1 (min ε₁ ε₂) ≤ 1 := min_le_left _ _
      have m1 : min 1 (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
      have m2 : min 1 (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
      rcases x with x | z'
      · have hx : G.adj x c := hx
        have px : p ≠ x := fun e => cp (e ▸ G.symm hx)
        have qx : q ≠ x := fun e => cq (e ▸ G.symm hx)
        rw [D'_symm, hz.D'_eq px qx]
        by_cases u : ∃ t, U (G := G) p q x t
        · obtain ⟨t, u⟩ := u
          rw [T_eq hz.far px qx u]
          rcases u with ⟨y, u1, u2, rfl⟩ | ⟨y, u1, u2, rfl⟩
          · exact m1.trans (h1 x y hx u1 u2 px)
          · exact m2.trans (h2 x y hx u1 u2 qx)
        · rw [T_none u]; have := r1 z; linarith
      · have zz : z' ≠ z := fun e => xz (by rw [e])
        obtain ⟨e, he⟩ := hx
        by_cases u : ∃ t, Ed z' z t
        · obtain ⟨t, u⟩ := u
          rw [u.D'_eq zz]
          obtain ⟨a₁, b₁, x₁, d₁, u1, u2, u3, rfl⟩ := u
          rcases he.pair u1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hz.pair u2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd u3 cp
            · exact absurd u3 cq
          · rcases hz.pair u2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact m1.trans (h1' z' _ cq he.symm u3)
            · exact m2.trans (h2' z' _ cp he.symm u3)
        · rw [D'_none zz u]; linarith
  · -- two neighbours only
    obtain ⟨p, q, hw⟩ := exists_ends w
    have one : ∀ s : V, adj' (.inl s) (.inr w : V ⊕ G.Pr) → ∃ ε > 0, (.inl s : V ⊕ G.Pr) ≠ b →
        ε ≤ D' (.inl s) b := by
      intro s hs
      by_cases k : (.inl s : V ⊕ G.Pr) = b
      · exact ⟨1, one_pos, fun k' => absurd k k'⟩
      · exact ⟨_, D'_pos k fun k' => h b (adj'_symm (by
          -- `b` is a neighbour of `s`, and so is the new vertex
          exact absurd k' (h _ hs))) (by exact absurd k' (h _ hs)), fun _ => le_rfl⟩
    obtain ⟨ε₁, e1, h1⟩ := one p ⟨q, hw⟩
    obtain ⟨ε₂, e2, h2⟩ := one q ⟨p, hw.symm⟩
    refine ⟨min ε₁ ε₂, by positivity, fun x hx xb => ?_⟩
    rcases x with x | z'
    · obtain ⟨d, hx⟩ := hx
      rcases hx.pair hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (min_le_left _ _).trans (h1 xb)
      · exact (min_le_right _ _).trans (h2 xb)
    · exact absurd hx id

variable (G) in
/-- **The step**: a common neighbour for every pair without one -/
def next : CG (V ⊕ G.Pr) where
  adj := adj'
  symm := adj'_symm
  irr x := by
    rcases x with a | z
    · exact G.irr a
    · exact id
  no4 := no4'
  D := D'
  A := A'
  Ds := D'_symm
  As := A'_symm
  D0 x := by
    rcases x with a | z
    · exact G.D0 a
    · exact if_pos rfl
  Dp := D'_pos
  Aa {x y} h := by
    rcases x with a | z <;> rcases y with b | z'
    · have h : G.adj a b := h
      rw [A'_adj h, G.Aa h]
    · obtain ⟨b, h⟩ := h; rw [A'_symm]; exact h.A'_end
    · obtain ⟨b, h⟩ := h; exact h.A'_end
    · exact absurd h id
  Ap := A'_pos
  walk := walk'
  far := far'

end CG

end ChainLaw
