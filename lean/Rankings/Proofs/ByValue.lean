import Rankings.Proofs.Sequences

/-!
# Rankings by a value

The examples in `Rankings/Limits.lean` are rankings that are given by a function on the sequences.  Here is what
the six rules ask of the numbers of the steps, if the value of a sequence is the product of the numbers of its
steps, in any ordered field.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Excl

variable {X : Type*} {E : Excl X}

/-- a homomorphism applied to the value of a sequence -/
theorem Seq.val_map {M N : Type*} [Monoid M] [Monoid N] (g : M →* N) (c : X → X → M) {x y : X}
    (U : E.Seq x y) : g (U.val c) = U.val fun x y => g (c x y) := by
  induction U with
  | nil => exact map_one g
  | cons x ne h P ih =>
    show g (P.val c * c _ _) = P.val _ * g (c _ _)
    rw [map_mul, ih]

/-- some state excludes a given one -/
theorem Rich.other {X : Type*} {E : Excl X} (rich : E.Rich) (x : X) : ∃ b, E.perp x b := by
  obtain ⟨b, c, _, _, bc, -⟩ := rich.four
  by_cases k : x = b
  · exact ⟨c, by rw [k]; exact bc⟩
  · obtain ⟨w, h1, -, -⟩ := rich.leaves (Ne.symm k)
    exact ⟨w, E.symm h1⟩

/-- **The ranking by the values of a function**, the greater value on top -/
def Ranking.byVal {L : Type*} [Preorder L] {a : X} (f : E.From a → L) : E.Ranking a where
  ge U V := f V ≤ f U
  refl _ := le_rfl
  trans h h' := h'.trans h

theorem Ranking.byVal_total {L : Type*} [LinearOrder L] {a : X} (f : E.From a → L) : (Ranking.byVal f).Total :=
  fun _ _ => le_total _ _

theorem Ranking.byVal_gt {L : Type*} [LinearOrder L] {a : X} {f : E.From a → L} {U V : E.From a} :
    (Ranking.byVal f).gt U V ↔ f V < f U := lt_iff_le_not_ge.symm

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (c c' : X → X → F)

/-- **Numbers for the steps**: symmetric, positive for possible steps, `1` only for the step that stays, and
    as near to `1` as we like. -/
structure Wts (E : Excl X) (c : X → X → F) : Prop where
  self : ∀ x, c x x = 1
  comm : ∀ x y, c x y = c y x
  pos : ∀ {x y}, ¬ E.perp x y → 0 < c x y
  lt : ∀ {x y}, x ≠ y → ¬ E.perp x y → c x y < 1
  near : ∀ x, ∀ μ < 1, ∃ y, y ≠ x ∧ ¬ E.perp x y ∧ μ < c x y

/-- the chain law for implied states -/
def Chain (E : Excl X) (c : X → X → F) : Prop := ∀ {x z y}, E.Implied x z y → c z y * c x z = c x y

/-- of two alternatives on some line through `a` one has at least the number of some state -/
def Half (E : Excl X) (c : X → X → F) (a : X) : Prop := ∃ b u, b ≠ a ∧ ¬ E.perp a u ∧
  ∀ y y', y ∈ E.Line a b → y' ∈ E.Line a b → E.perp y y' → y ≠ a → ¬ E.perp a y → ¬ E.perp a y' → c a u ≤ c a y ∨ c a u ≤ c a y'

/-- the ranking by the products of numbers of the steps -/
def Ranking.byProd {a : X} : E.Ranking a := Ranking.byVal fun U => U.2.val c

variable {c}

namespace Wts

variable (W : Wts E c)

include W

theorem val_pos {x y : X} (U : E.Seq x y) : 0 < U.val c := by
  induction U with
  | nil => exact one_pos
  | cons x ne h P ih => exact mul_pos ih (W.pos h)

theorem val_le {x y : X} (U : E.Seq x y) : U.val c ≤ 1 := by
  induction U with
  | nil => exact le_rfl
  | cons x ne h P ih => exact mul_le_one₀ ih (W.pos h).le (W.lt ne h).le

theorem val_lt {x y : X} (U : E.Seq x y) (h : U.length ≠ 0) : U.val c < 1 := by
  cases U with
  | nil => exact absurd rfl h
  | cons x ne k P => exact mul_lt_one_of_nonneg_of_lt_one_right (W.val_le P) (W.pos k).le (W.lt ne k)

omit [LinearOrder F] [IsStrictOrderedRing F] W in
theorem val_app (x y z : X) (U : E.Seq x y) (S : E.Seq y z) : (U.app S).val c = U.val c * S.val c := by
  rw [Seq.val_app, mul_comm]

theorem val_step {x y : X} (h : ¬ E.perp x y) : (Seq.step h).val c = c x y := Seq.val_step c h W.self

theorem val_back {x y : X} (h : ¬ E.perp x y) : (Seq.back h).val c = c x y ^ 2 := by
  unfold Seq.back; rw [val_app, W.val_step, W.val_step, W.comm y x, pow_two]

omit W in
theorem back_length {x y : X} (h : ¬ E.perp x y) (ne : y ≠ x) : (Seq.back h).length ≠ 0 := by
  unfold Seq.back
  rw [Seq.length_app, Seq.length_step _ ne.symm]; omega

/-- there are detours with values near to `1` -/
theorem exists_back (x : X) {μ : F} (h : μ < 1) : ∃ L : E.Seq x x, L.length ≠ 0 ∧ μ < L.val c := by
  obtain ⟨y, ne, xy, l⟩ := W.near x (1 - (1 - μ) / 2) (by linarith)
  refine ⟨Seq.back xy, back_length xy ne, ?_⟩
  rw [W.val_back]
  have p := W.pos xy
  by_cases m : 1 - (1 - μ) / 2 ≤ 0
  · have : μ ≤ -1 := by linarith
    have := pow_pos p 2; linarith
  · push Not at m
    have := mul_self_lt_mul_self m.le l
    nlinarith [sq_nonneg (1 - μ)]

theorem r2 {a : X} : (Ranking.byProd c : E.Ranking a).R2 := by
  intro x y P h ne
  rw [Ranking.byProd, Ranking.byVal_gt]
  show (P.app (Seq.step h)).val c < P.val c
  rw [val_app, W.val_step]
  exact mul_lt_of_lt_one_right (W.val_pos P) (W.lt ne h)

theorem r3 {a : X} : (Ranking.byProd c : E.Ranking a).R3 := by
  intro x U V g
  have g : V.2.val c < U.val c := Ranking.byVal_gt.1 g
  have p := W.val_pos U
  obtain ⟨L, n, l⟩ := W.exists_back x ((div_lt_one p).2 g)
  refine ⟨L, n, ?_⟩
  show V.2.val c ≤ (U.app L).val c
  rw [val_app]
  rw [div_lt_iff₀ p] at l; rw [mul_comm]; exact l.le

theorem r4 {a : X} : (Ranking.byProd c : E.Ranking a).R4 := by
  constructor
  · intro x y U V S
    show V.val c ≤ U.val c ↔ (V.app S).val c ≤ (U.app S).val c
    rw [val_app, val_app, mul_le_mul_iff_left₀ (W.val_pos S)]
  · intro S U V
    show V.2.val c ≤ U.2.val c ↔ (S.app V.2).val c ≤ (S.app U.2).val c
    rw [val_app, val_app, mul_le_mul_iff_right₀ (W.val_pos S)]

omit [LinearOrder F] [IsStrictOrderedRing F] W in
theorem val_pow {a : X} (L : E.Seq a a) (n : ℕ) : (L.pow n).val c = L.val c ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [Seq.pow, val_app, ih, pow_succ, mul_comm]

theorem r5 [Archimedean F] {a : X} : (Ranking.byProd c : E.Ranking a).R5 := by
  intro L n V
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (W.val_pos V.2) (W.val_lt L n)
  refine ⟨k, ?_⟩
  show (L.pow k).val c ≤ V.2.val c
  rw [val_pow]; exact hk.le

theorem r6 {a : X} (h : Half E c a) : (Ranking.byProd c : E.Ranking a).R6 := by
  obtain ⟨b, u, ba, au, h⟩ := h
  refine ⟨b, Seq.back au, ba, fun y y' hy hy' yy ya ay ay' => ?_⟩
  have p := (W.pos au).le
  show (Seq.back au).val c ≤ (Seq.back ay).val c ∨ (Seq.back au).val c ≤ (Seq.back ay').val c
  rw [W.val_back, W.val_back, W.val_back]
  exact (h y y' hy hy' yy ya ay ay').imp (fun h => pow_le_pow_left₀ p h 2) fun h => pow_le_pow_left₀ p h 2

theorem r1 (ch : Chain E c) {a : X} : (Ranking.byProd c : E.Ranking a).R1 := by
  intro x y z b P S xy xz zy i
  have : (P.app ((Seq.step xy).app S)).val c = (P.app ((Seq.step xz).app ((Seq.step zy).app S))).val c := by
    rw [val_app, val_app, val_app, val_app, val_app, W.val_step, W.val_step, W.val_step, ← ch i]; ring
  exact ⟨this.ge, this.le⟩

/-- **products of two kinds of numbers** -/
theorem mul {c' : X → X → F} (W' : Wts E c')
    (near : ∀ x, ∀ μ < 1, ∃ y, y ≠ x ∧ ¬ E.perp x y ∧ μ < c x y ∧ μ < c' x y) : Wts E fun x y => c x y * c' x y where
  self x := by rw [W.self, W'.self, mul_one]
  comm x y := by rw [W.comm, W'.comm]
  pos h := mul_pos (W.pos h) (W'.pos h)
  lt h k := mul_lt_one_of_nonneg_of_lt_one_left (W.pos k).le (W.lt h k) (W'.lt h k).le
  near x μ hμ := by
    obtain ⟨y, ne, xy, l, l'⟩ := near x (1 - (1 - μ) / 2) (by linarith)
    refine ⟨y, ne, xy, ?_⟩
    have p := W.pos xy
    have p' := W'.pos xy
    by_cases m : 1 - (1 - μ) / 2 ≤ 0
    · have : μ ≤ -1 := by linarith
      have := mul_pos p p'; linarith
    · push Not at m
      have := mul_lt_mul'' l l' m.le m.le
      nlinarith [sq_nonneg (1 - μ)]

end Wts

end ChainLaw.Excl
