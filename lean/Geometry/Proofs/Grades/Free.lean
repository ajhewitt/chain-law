import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Geometry.Proofs.Grades.Costs
import Shared.Grade.Grade

/-!
# The free completion

The union of the steps of `Geometry/Proofs/Grades/Costs.lean`.  In it any two vertices have exactly one common
neighbour, so it is an orthocomplemented projective plane, and the costs give a symmetric strict grade.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace CG

/-- the identity behind the chain law -/
theorem chain {V : Type} (G : CG V) {x i c y f : V} (h1 : G.adj x i) (h2 : G.adj i c) (h3 : G.adj c y)
    (h4 : G.adj f i) (h5 : G.adj f c) (xc : x ≠ c) (iy : i ≠ y) : G.D x y = G.D x f + G.D f y := by
  have ne : ∀ {a b : V}, G.adj a b → a ≠ b := fun h e => G.irr _ (e ▸ h)
  rw [G.walk h1 h2 h3 xc iy, G.walk h4 h2 h3 (ne h5) iy, G.walk h1 h2 (G.symm h5) xc (ne (G.symm h4)),
    G.Aa h5, G.Aa (G.symm h4)]
  ring

variable {V : Type} (G : CG V)

/-- the graphs of the steps -/
def st : ℕ → Σ V : Type, CG V
  | 0 => ⟨V, G⟩
  | n + 1 => ⟨(st n).1 ⊕ (st n).2.Pr, (st n).2.next⟩

/-- the vertices after `n` steps -/
abbrev Vn (n : ℕ) : Type := (G.st n).1

/-- the graph after `n` steps -/
abbrev Gn (n : ℕ) : CG (G.Vn n) := (G.st n).2

/-- **The vertices of the completion** -/
def W : Type := V ⊕ Σ n, (G.Gn n).Pr

/-- the inclusion of a step -/
def emb : ∀ n, G.Vn n → G.W
  | 0, v => .inl v
  | n + 1, .inl v => emb n v
  | n + 1, .inr z => .inr ⟨n, z⟩

variable {G}

theorem emb_lt {n m : ℕ} {v : G.Vn n} {z : (G.Gn m).Pr} (h : G.emb n v = .inr ⟨m, z⟩) : m < n := by
  induction n with
  | zero => exact absurd h (by intro k; exact Sum.inl_ne_inr k)
  | succ n ih =>
    rcases v with v | w
    · exact (ih (v := v) h).trans (Nat.lt_succ_self n)
    · have : (⟨n, w⟩ : Σ n, (G.Gn n).Pr) = ⟨m, z⟩ := Sum.inr_injective h
      have : n = m := congrArg Sigma.fst this
      omega

theorem emb_inj (n : ℕ) : Function.Injective (G.emb n) := by
  induction n with
  | zero => exact fun _ _ h => Sum.inl_injective h
  | succ n ih =>
    rintro (v | z) (w | z') h
    · exact congrArg Sum.inl (ih h)
    · exact absurd (emb_lt (n := n) (v := v) (z := z') h) (lt_irrefl _)
    · exact absurd (emb_lt (n := n) (v := w) (z := z) h.symm) (lt_irrefl _)
    · have : (⟨n, z⟩ : Σ n, (G.Gn n).Pr) = ⟨n, z'⟩ := Sum.inr_injective h
      have := eq_of_heq (Sigma.mk.inj this).2
      rw [this]

/-- an old vertex at a later step -/
theorem exists_lift {n N : ℕ} (h : n ≤ N) (a : G.Vn n) : ∃ a' : G.Vn N, G.emb N a' = G.emb n a := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨a, rfl⟩
  | succ N _ ih => obtain ⟨a', h⟩ := ih; exact ⟨.inl a', h⟩

/-- every vertex appears at some step -/
theorem exists_emb (w : G.W) : ∃ n, ∃ a : G.Vn n, G.emb n a = w := by
  rcases w with v | ⟨n, z⟩
  · exact ⟨0, v, rfl⟩
  · exact ⟨n + 1, .inr z, rfl⟩

/-- finitely many vertices appear at one step -/
theorem exists_emb2 (w w' : G.W) : ∃ n, ∃ a b : G.Vn n, G.emb n a = w ∧ G.emb n b = w' := by
  obtain ⟨n, a, rfl⟩ := exists_emb w
  obtain ⟨m, b, rfl⟩ := exists_emb w'
  obtain ⟨a', ha⟩ := exists_lift (le_max_left n m) a
  obtain ⟨b', hb⟩ := exists_lift (le_max_right n m) b
  exact ⟨_, a', b', ha, hb⟩

theorem lift_adj_D {n N : ℕ} (h : n ≤ N) {a b : G.Vn n} {a' b' : G.Vn N} (ha : G.emb N a' = G.emb n a)
    (hb : G.emb N b' = G.emb n b) :
    ((G.Gn N).adj a' b' ↔ (G.Gn n).adj a b) ∧ (G.Gn N).D a' b' = (G.Gn n).D a b := by
  induction N, h using Nat.le_induction with
  | base => rw [emb_inj n ha, emb_inj n hb]; exact ⟨Iff.rfl, rfl⟩
  | succ N h ih =>
    obtain ⟨a'', h1⟩ := exists_lift h a
    obtain ⟨b'', h2⟩ := exists_lift h b
    have e1 : a' = .inl a'' := emb_inj (N + 1) (ha.trans h1.symm)
    have e2 : b' = .inl b'' := emb_inj (N + 1) (hb.trans h2.symm)
    rw [e1, e2]
    exact ih h1 h2

variable (G) in
/-- adjacency in the completion -/
def adjW (w w' : G.W) : Prop := ∃ n, ∃ a b : G.Vn n, G.emb n a = w ∧ G.emb n b = w' ∧ (G.Gn n).adj a b

variable (G) in
/-- the cost in the completion -/
def DW (w w' : G.W) : ℝ := (G.Gn (exists_emb2 w w').choose).D (exists_emb2 w w').choose_spec.choose
  (exists_emb2 w w').choose_spec.choose_spec.choose

theorem adjW_iff {n : ℕ} {a b : G.Vn n} : G.adjW (G.emb n a) (G.emb n b) ↔ (G.Gn n).adj a b := by
  constructor
  · rintro ⟨m, a', b', ha, hb, h⟩
    obtain ⟨a₁, h1⟩ := exists_lift (le_max_left n m) a
    obtain ⟨b₁, h2⟩ := exists_lift (le_max_left n m) b
    exact (lift_adj_D (le_max_left n m) h1 h2).1.1
      ((lift_adj_D (le_max_right n m) (h1.trans ha.symm) (h2.trans hb.symm)).1.2 h)
  · exact fun h => ⟨n, a, b, rfl, rfl, h⟩

theorem DW_eq {n : ℕ} (a b : G.Vn n) : G.DW (G.emb n a) (G.emb n b) = (G.Gn n).D a b := by
  obtain ⟨ha, hb⟩ := (exists_emb2 (G.emb n a) (G.emb n b)).choose_spec.choose_spec.choose_spec
  unfold DW
  generalize (exists_emb2 (G.emb n a) (G.emb n b)).choose_spec.choose_spec.choose = b' at hb ⊢
  generalize (exists_emb2 (G.emb n a) (G.emb n b)).choose_spec.choose = a' at ha ⊢
  generalize (exists_emb2 (G.emb n a) (G.emb n b)).choose = m at a' b' ha hb ⊢
  obtain ⟨a₁, h1⟩ := exists_lift (le_max_left n m) a
  obtain ⟨b₁, h2⟩ := exists_lift (le_max_left n m) b
  rw [← (lift_adj_D (le_max_left n m) h1 h2).2,
    (lift_adj_D (le_max_right n m) (h1.trans ha.symm) (h2.trans hb.symm)).2]

variable (G) in
/-- the inclusion of the initial graph -/
def emb0 (v : V) : G.W := G.emb 0 v

theorem emb0_inj : Function.Injective G.emb0 := emb_inj (G := G) 0
theorem emb0_adj {a b : V} : G.adjW (G.emb0 a) (G.emb0 b) ↔ G.adj a b := adjW_iff (G := G) (n := 0)
theorem emb0_D (a b : V) : G.DW (G.emb0 a) (G.emb0 b) = G.D a b := DW_eq (G := G) (n := 0) a b

/-- several vertices at one step -/
theorem exists_stage (n₀ : ℕ) (l : List G.W) : ∃ n, n₀ ≤ n ∧ ∀ w ∈ l, ∃ a : G.Vn n, G.emb n a = w := by
  induction l with
  | nil => exact ⟨n₀, le_rfl, by simp⟩
  | cons w l ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, a, ha⟩ := exists_emb w
    refine ⟨max n m, hn.trans (le_max_left _ _), fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · obtain ⟨a', h'⟩ := exists_lift (le_max_right n m) a
      exact ⟨a', h'.trans ha⟩
    · obtain ⟨b, hb⟩ := h u hu
      obtain ⟨b', h'⟩ := exists_lift (le_max_left n m) b
      exact ⟨b', h'.trans hb⟩

theorem adjW_symm {x y : G.W} (h : G.adjW x y) : G.adjW y x := by
  obtain ⟨n, a, b, ha, hb, h⟩ := h
  exact ⟨n, b, a, hb, ha, (G.Gn n).symm h⟩

theorem adjW_irr (x : G.W) : ¬ G.adjW x x := by
  obtain ⟨n, a, rfl⟩ := exists_emb x
  rw [adjW_iff]; exact (G.Gn n).irr a

theorem exists_common {x y : G.W} (xy : x ≠ y) : ∃ z, G.adjW z x ∧ G.adjW z y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := exists_emb2 x y
  obtain ⟨i, h1, h2⟩ := common (G := G.Gn n) a b fun e => xy (by rw [e])
  exact ⟨G.emb (n + 1) i, (adjW_iff (n := n + 1) (a := i) (b := .inl a)).2 h1,
    (adjW_iff (n := n + 1) (a := i) (b := .inl b)).2 h2⟩

theorem common_unique {x y z z' : G.W} (xy : x ≠ y) (h1 : G.adjW z x) (h2 : G.adjW z y)
    (h3 : G.adjW z' x) (h4 : G.adjW z' y) : z = z' := by
  obtain ⟨n, -, h⟩ := exists_stage 0 [x, y, z, z']
  obtain ⟨a, rfl⟩ := h x (by simp)
  obtain ⟨b, rfl⟩ := h y (by simp)
  obtain ⟨c, rfl⟩ := h z (by simp)
  obtain ⟨d, rfl⟩ := h z' (by simp)
  rw [adjW_iff] at h1 h2 h3 h4
  rw [(G.Gn n).no4 (fun e => xy (by rw [e])) h1 h2 h3 h4]

variable (G) in
/-- four vertices in general position -/
def Quad : Prop := ∃ a b c d p q s : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.adj p a ∧ G.adj p b ∧ G.adj q a ∧
  G.adj q c ∧ G.adj s b ∧ G.adj s c ∧ ¬ G.adj c p ∧ ¬ G.adj d p ∧ ¬ G.adj d q ∧ ¬ G.adj d s

open Classical in
/-- **The completion is an orthocomplemented projective plane.** -/
def freePlane (h : G.Quad) : PointPlane G.W :=
  have pole : ∀ x y : G.W, ∃ z, x ≠ y → G.adjW z x ∧ G.adjW z y := fun x y => by
    by_cases xy : x = y
    · exact ⟨x, fun k => absurd xy k⟩
    · obtain ⟨z, hz⟩ := exists_common xy; exact ⟨z, fun _ => hz⟩
  { orth := G.adjW
    symm := adjW_symm
    irrefl := adjW_irr
    pole := fun x y => (pole x y).choose
    left := fun {x y} xy => ((pole x y).choose_spec xy).1
    right := fun {x y} xy => ((pole x y).choose_spec xy).2
    unique := fun {x y z} xy h1 h2 => common_unique xy h1 h2 ((pole x y).choose_spec xy).1
      ((pole x y).choose_spec xy).2
    quad := by
      obtain ⟨a, b, c, d, p, q, s, ab, ac, bc, pa, pb, qa, qc, sb, sc, cp, dp, dq, ds⟩ := h
      let e : V → G.W := G.emb 0
      have ne : ∀ {x y : V}, x ≠ y → e x ≠ e y := fun xy k => xy (emb_inj (G := G) 0 k)
      have ad : ∀ {x y : V}, G.adjW (e x) (e y) ↔ G.adj x y := adjW_iff (G := G) (n := 0)
      have pl : ∀ {x y z : V}, x ≠ y → G.adj z x → G.adj z y → (pole (e x) (e y)).choose = e z :=
        fun xy h1 h2 => common_unique (ne xy) ((pole _ _).choose_spec (ne xy)).1
          ((pole _ _).choose_spec (ne xy)).2 (ad.2 h1) (ad.2 h2)
      refine ⟨e a, e b, e c, e d, ne ab, ne ac, ne bc, ?_, ?_, ?_, ?_⟩
      · rw [pl ab pa pb, ad]; exact cp
      · rw [pl ab pa pb, ad]; exact dp
      · rw [pl ac qa qc, ad]; exact dq
      · rw [pl bc sb sc, ad]; exact ds }

variable (h : G.Quad)

theorem freePlane_orth (x y : G.W) : (freePlane h).orth x y ↔ G.adjW x y := Iff.rfl

theorem DW_symm (x y : G.W) : G.DW x y = G.DW y x := by
  obtain ⟨n, a, b, rfl, rfl⟩ := exists_emb2 x y
  rw [DW_eq, DW_eq, (G.Gn n).Ds]

theorem DW_self (x : G.W) : G.DW x x = 0 := by
  obtain ⟨n, a, rfl⟩ := exists_emb x
  rw [DW_eq, (G.Gn n).D0]

theorem DW_pos {x y : G.W} (xy : x ≠ y) (k : ¬ G.adjW x y) : 0 < G.DW x y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := exists_emb2 x y
  rw [adjW_iff] at k
  rw [DW_eq]; exact (G.Gn n).Dp (fun e => xy (by rw [e])) k

theorem DW_nonneg {x y : G.W} (k : ¬ G.adjW x y) : 0 ≤ G.DW x y := by
  by_cases xy : x = y
  · rw [xy, DW_self]
  · exact (DW_pos xy k).le

variable (G) in
open Classical in
/-- the numbers of the grade -/
def gW (x y : G.W) : ℝ := if G.adjW x y then 0 else (2 : ℝ) ^ (-G.DW x y)

theorem gW_adj {x y : G.W} (k : G.adjW x y) : G.gW x y = 0 := if_pos k
theorem gW_not {x y : G.W} (k : ¬ G.adjW x y) : G.gW x y = (2 : ℝ) ^ (-G.DW x y) := if_neg k

theorem gW_symm (x y : G.W) : G.gW x y = G.gW y x := by
  by_cases k : G.adjW x y
  · rw [gW_adj k, gW_adj (adjW_symm k)]
  · rw [gW_not k, gW_not fun k' => k (adjW_symm k'), DW_symm]

theorem gW_one {x y : G.W} (e : G.gW x y = 1) : x = y := by
  by_contra xy
  by_cases k : G.adjW x y
  · rw [gW_adj k] at e; exact zero_ne_one e
  · rw [gW_not k] at e
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos (DW_pos xy k))
    linarith

/-- **The grade of the completion, on its points** -/
def freeGrade : PGrade (freePlane h) where
  g := G.gW
  nonneg x y := by
    by_cases k : G.adjW x y
    · rw [gW_adj k]
    · rw [gW_not k]; positivity
  le_one x y := by
    by_cases k : G.adjW x y
    · rw [gW_adj k]; exact zero_le_one
    · rw [gW_not k]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (DW_nonneg k))
  zero x y := by
    constructor
    · intro e
      by_contra k
      rw [gW_not k] at e
      exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' e
    · exact fun k => gW_adj k
  chain {x c y} xc hy := by
    set P := freePlane h with hP
    set i := P.pole x c with hi
    set f := P.foot c x with hf
    have h1 : G.adjW x i := adjW_symm (P.left xc)
    have h2 : G.adjW i c := P.right xc
    have h3 : G.adjW c y := adjW_symm hy
    have h4 : G.adjW f i := PointPlane.persp_line (P.irrefl c) xc
    have h5 : G.adjW f c := PointPlane.persp_on (P.irrefl c) xc
    by_cases iy : i = y
    · rw [← iy, gW_adj h1, gW_adj h4, mul_zero]
    have fc : f ≠ c := P.ne_of_orth h5
    have n1 : ¬ G.adjW x y := fun k => iy (common_unique xc (adjW_symm h1) h2 (adjW_symm k)
      (adjW_symm h3))
    have n2 : ¬ G.adjW f y := fun k => iy (common_unique fc (adjW_symm h4) h2 (adjW_symm k)
      (adjW_symm h3))
    have n3 : ¬ G.adjW x f := fun k => by
      have := common_unique xc (adjW_symm h1) h2 (adjW_symm k) h5
      rw [← this] at h4
      exact adjW_irr _ h4
    rw [gW_not n1, gW_not n2, gW_not n3, ← Real.rpow_add (by norm_num)]
    congr 1
    -- the identity at one step
    obtain ⟨n, -, k⟩ := exists_stage 0 [x, i, c, y, f]
    obtain ⟨x', ex⟩ := k x (by simp)
    obtain ⟨i', ei⟩ := k i (by simp)
    obtain ⟨c', ec⟩ := k c (by simp)
    obtain ⟨y', ey⟩ := k y (by simp)
    obtain ⟨f', ef⟩ := k f (by simp)
    rw [← ex, ← ei, adjW_iff] at h1
    rw [← ei, ← ec, adjW_iff] at h2
    rw [← ec, ← ey, adjW_iff] at h3
    rw [← ef, ← ei, adjW_iff] at h4
    rw [← ef, ← ec, adjW_iff] at h5
    rw [← ex, ← ey, ← ef, DW_eq, DW_eq, DW_eq, (G.Gn n).chain h1 h2 h3 h4 h5
      (fun e => xc (by rw [← ex, ← ec, e])) fun e => iy (by rw [← ei, ← ey, e])]
    ring

end CG

end ChainLaw
