import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Lex
import Mathlib.Order.CountableDenseLinearOrder
import Reconstruction.Proofs.Limits.Heights

/-!
# Exclusion in one direction only: why it has to be said that `a` excludes `b`

Rows and moves (`Reconstruction/Proofs/Limits/Heights.lean`) in which no two rows exclude each other, although many exclude others.
There are eight rows to begin with.  `h` and `k` exclude `a` and `b`; `z` excludes `h` and `k`; `y` excludes `h`, `k` and `z`; the start `o`
excludes nothing; and `x` excludes `b`.  The no to a row that is not excluded leads to a new row.  It keeps

* the noes that still count, of which each excludes the ones after it,
* a rank, higher than the ranks of all rows that it excludes,
* a record of the noes, from which a number is made that goes down with every no,
* a height, which turns the order of the answers into the order of the noes.

So every row has a question of its own, and what comes after its no to this question is a new row, too.  The states between `a` and `b`
are `y`, `z` and what the noes to `a` and `b` leave of them.  Except for the noes to `y` and `z` themselves, none of the noes to these
states changes `x`, nor does the no to `b`.  And the noes to `y` and `z` leave only five rows around `x`.  With them one sees that the
order of `y'` and `z'` matters, and that `y' z' b'` can be exchanged with every other excursion: whatever comes before or after, one ends
in the same row.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility.OneWay

open Finsupp Classical

/-! ### Numbers -/

/-- the record after a no to a row of rank `m`: entries of lower rank are dropped, and `m` counts one more -/
noncomputable def upd (r : ℕ →₀ ℕ) (m : ℕ) : ℕ →₀ ℕ := r.filter (fun v => m ≤ v) + single m 1

theorem upd_apply (r : ℕ →₀ ℕ) (m v : ℕ) : upd r m v = (if m ≤ v then r v else 0) + if m = v then 1 else 0 := by
  simp [upd, Finsupp.filter_apply, Finsupp.single_apply]

theorem upd_upd {l m : ℕ} (h : l < m) (r : ℕ →₀ ℕ) : upd (upd r l) m = upd r m := by
  ext v; simp only [upd_apply]; split_ifs <;> omega

/-- decreasing real numbers for the records, and a threshold below all records of rank less than `M` -/
theorem exists_numbers : ∃ (k : (ℕ →₀ ℕ) → ℝ) (θ : ℕ → ℝ), (∀ r m, k (upd r m) < k r) ∧ (∀ r M, (∀ v, M ≤ v → r v = 0) → θ M < k r) ∧
    (∀ r m, (∀ v, m < v → r v = 0) → k (upd r m) < θ m) ∧ ∀ M N, M ≤ N → θ N ≤ θ M := by
  have : Countable (Colex (ℕ →₀ ℕ)) := inferInstanceAs (Countable (ℕ →₀ ℕ))
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (α := Colex (ℕ →₀ ℕ)) (β := ℝ)
  have lt : ∀ {a b : ℕ →₀ ℕ} (m : ℕ), a m < b m → (∀ v, m < v → a v = b v) → e (toColex a) < e (toColex b) := fun m h h' =>
    e.lt_iff_lt.2 (Finsupp.Colex.lt_iff.2 ⟨m, fun v hv => h' v hv, h⟩)
  refine ⟨fun r => -e (toColex (2 • r)), fun M => -e (toColex (single M 1)), fun r m => ?_, fun r M h => ?_, fun r m h => ?_, fun M N h => ?_⟩
  · refine neg_lt_neg (lt m ?_ fun v hv => ?_) <;> simp only [Finsupp.smul_apply, upd_apply, smul_eq_mul]
    · simp
    · rw [if_pos hv.le, if_neg hv.ne]; simp
  · refine neg_lt_neg (lt M ?_ fun v hv => ?_) <;> simp only [Finsupp.smul_apply, smul_eq_mul]
    · simp [h M le_rfl]
    · simp [h v hv.le, hv.ne]
  · refine neg_lt_neg (lt m ?_ fun v hv => ?_) <;> simp only [Finsupp.smul_apply, upd_apply, smul_eq_mul]
    · simp; omega
    · rw [if_pos hv.le, if_neg hv.ne, h v hv]; simp [hv.ne]
  · exact neg_le_neg (e.le_iff_le.2 (Finsupp.Colex.single_le_iff.2 h))

/-- the number of a record: it goes down with every no -/
noncomputable def K : (ℕ →₀ ℕ) → ℝ := exists_numbers.choose
/-- a threshold for every rank: the records of rows of this rank have numbers above it -/
noncomputable def th : ℕ → ℝ := exists_numbers.choose_spec.choose
theorem K_upd (r : ℕ →₀ ℕ) (m : ℕ) : K (upd r m) < K r := exists_numbers.choose_spec.choose_spec.1 r m
theorem th_lt_K {r : ℕ →₀ ℕ} {M : ℕ} (h : ∀ v, M ≤ v → r v = 0) : th M < K r := exists_numbers.choose_spec.choose_spec.2.1 r M h
theorem K_lt_th {r : ℕ →₀ ℕ} {m : ℕ} (h : ∀ v, m < v → r v = 0) : K (upd r m) < th m := exists_numbers.choose_spec.choose_spec.2.2.1 r m h
theorem th_anti {M N : ℕ} (h : M ≤ N) : th N ≤ th M := exists_numbers.choose_spec.choose_spec.2.2.2 M N h

/-- the turning function of a row of height `H`: it reverses the order below `H`, undoes itself, and takes `t` to `k` -/
noncomputable def turn (H k t l : ℝ) : ℝ := H - (H - k) * (H - t) / (H - l)

section turn
variable {H k t l l' : ℝ} (hk : k < H) (ht : t < H)
include hk ht
theorem turn_lt (hl : l < H) : turn H k t l < H := by
  have := div_pos (mul_pos (sub_pos.2 hk) (sub_pos.2 ht)) (sub_pos.2 hl)
  unfold turn; linarith
theorem turn_le (hl : l < H) (hl' : l' < H) : turn H k t l' ≤ turn H k t l ↔ l ≤ l' := by
  have c := mul_pos (sub_pos.2 hk) (sub_pos.2 ht)
  unfold turn
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_left c (sub_pos.2 hl) (sub_pos.2 hl')]
  constructor <;> intro h <;> linarith
theorem turn_turn (hl : l < H) : turn H k t (turn H k t l) = l := by
  have a := (sub_pos.2 hk).ne'; have b := (sub_pos.2 ht).ne'; have c := (sub_pos.2 hl).ne'
  unfold turn; field_simp; ring
omit hk in
theorem turn_t : turn H k t t = k := by
  have b := (sub_pos.2 ht).ne'
  unfold turn; field_simp; ring
end turn

/-! ### Rows -/

/-- the eight rows to begin with -/
inductive Tag | a | b | h | k | z | y | o | x

/-- the kinds of rows: `arm` for `y`, `z` and what the noes to `a` and `b` leave of them; `orbit` for `x` and what the noes to `y` and `z`
    leave of it; `outer` for what other noes leave of these; `plain` for all others -/
inductive Kind | plain | arm | orbit | outer

/-- A row: one of the eight, or a tuple of a kind, the noes that still count, a rank, a record and a height. -/
inductive Row : Type
  | ini (i : Tag) : Row
  | mk (κ : Kind) (L : List Row) (m : ℕ) (r : ℕ →₀ ℕ) (H : ℝ) : Row

namespace Row

/-- the rank -/
def rk : Row → ℕ
  | ini .a => 0 | ini .b => 0 | ini .o => 0 | ini .h => 1 | ini .k => 1 | ini .z => 2 | ini .y => 3 | ini .x => 4
  | mk _ _ m _ _ => m
/-- the record of the noes, by the ranks of the rows that they ask for -/
noncomputable def record : Row → ℕ →₀ ℕ
  | ini _ => 0
  | mk _ _ _ r _ => r
/-- the noes that still count -/
def kept : Row → List Row
  | ini _ => []
  | mk _ L _ _ _ => L
/-- the kind -/
def kind : Row → Kind
  | ini .y => .arm | ini .z => .arm | ini .x => .orbit
  | ini .a => .plain | ini .b => .plain | ini .o => .plain | ini .h => .plain | ini .k => .plain
  | mk κ _ _ _ _ => κ
/-- the height -/
noncomputable def height : Row → ℝ
  | ini _ => K 0 + 1
  | mk _ _ _ _ H => H

/-- what the noes to `a` and `b` leave of `y` and `z` -/
def isArm (c : Row) : Prop := ∃ L m r H, c = mk .arm L m r H

/-- `p` excludes `c`: the no to `c` leaves `p` as it is -/
def Fix (p c : Row) : Prop :=
  c ∈ kept p ∨ (kind p = .arm ∧ (c = ini .h ∨ c = ini .k)) ∨ (kind p = .orbit ∧ c = ini .b) ∨ ((kind p = .orbit ∨ kind p = .outer) ∧ isArm c) ∨
    (p = ini .y ∧ c = ini .z) ∨ ((p = ini .h ∨ p = ini .k) ∧ (c = ini .a ∨ c = ini .b))

/-- the kind of the row that a no leaves -/
noncomputable def stepKind : Kind → Row → Kind
  | .plain, _ => .plain
  | .arm, t => if t = ini .a ∨ t = ini .b then .arm else .plain
  | .orbit, t => if t = ini .y ∨ t = ini .z then .orbit else .outer
  | .outer, _ => .outer

theorem size_kept {t c : Row} (h : c ∈ kept t) : sizeOf c < sizeOf t := by
  cases t with
  | ini i => simp [kept] at h
  | mk κ L m r H => have := List.sizeOf_lt_of_mem h; simp only [kept, mk.sizeOf_spec] at this ⊢; omega

/-- **The no to `t` in the row `p`** -/
noncomputable def no (t p : Row) : Row :=
  if Fix p t then p else
    mk (stepKind (kind p) t) ((kept p).filter (fun u => Fix u t) ++ [t]) (max (rk p) (rk t + 1)) (upd (record p) (rk t))
      (if p = t then th (rk t) else turn (height p) (K (record p)) (th (rk p))
        (if (kept t).attach.foldl (fun q c => no c.1 q) p = t then height t else th (max (rk p) (rk t))))
termination_by sizeOf t
decreasing_by exact size_kept c.2

/-- the noes to the rows of a list, one after the other -/
noncomputable def go (L : List Row) (p : Row) : Row := L.foldl (fun q c => no c q) p

@[simp] theorem go_nil (p : Row) : go [] p = p := rfl
@[simp] theorem go_cons (c : Row) (L : List Row) (p : Row) : go (c :: L) p = go L (no c p) := rfl

/-- what the yes to `t` in the row `p` is worth: the height of `t` itself if the noes of `t` lead from `p` to `t` -/
noncomputable def lam (t p : Row) : ℝ := if go (kept t) p = t then height t else th (max (rk p) (rk t))

theorem no_fix {t p : Row} (h : Fix p t) : no t p = p := by rw [no, if_pos h]
theorem no_open {t p : Row} (h : ¬ Fix p t) : no t p =
    mk (stepKind (kind p) t) ((kept p).filter (fun u => Fix u t) ++ [t]) (max (rk p) (rk t + 1)) (upd (record p) (rk t))
      (if p = t then th (rk t) else turn (height p) (K (record p)) (th (rk p)) (lam t p)) := by
  rw [no, if_neg h, List.foldl_attach (f := fun q c => no c q)]; rfl

section moved
variable {t p : Row} (h : ¬ Fix p t)
include h
theorem rk_no : rk (no t p) = max (rk p) (rk t + 1) := by rw [no_open h]; rfl
theorem kind_no : kind (no t p) = stepKind (kind p) t := by rw [no_open h]; rfl
theorem kept_no : kept (no t p) = (kept p).filter (fun u => Fix u t) ++ [t] := by rw [no_open h]; rfl
theorem record_no : record (no t p) = upd (record p) (rk t) := by rw [no_open h]; rfl
theorem height_no : height (no t p) = if p = t then th (rk t) else turn (height p) (K (record p)) (th (rk p)) (lam t p) := by rw [no_open h]; rfl
theorem no_ne_ini (i : Tag) : no t p ≠ ini i := by rw [no_open h]; exact fun e => nomatch e
end moved

theorem le_rk (t p : Row) : rk p ≤ rk (no t p) := by
  by_cases h : Fix p t
  · rw [no_fix h]
  · rw [rk_no h]; exact le_max_left _ _
theorem go_rk (L : List Row) : ∀ p, rk p ≤ rk (go L p) := by
  induction L with
  | nil => intro p; exact le_rfl
  | cons c L ih => intro p; exact (le_rk c p).trans (ih _)

/-! what the eight rows exclude -/
theorem fix_a (c : Row) : ¬ Fix (ini .a) c := by simp [Fix, kept, kind]
theorem fix_b (c : Row) : ¬ Fix (ini .b) c := by simp [Fix, kept, kind]
theorem fix_o (c : Row) : ¬ Fix (ini .o) c := by simp [Fix, kept, kind]
theorem fix_h (c : Row) : Fix (ini .h) c ↔ c = ini .a ∨ c = ini .b := by simp [Fix, kept, kind]
theorem fix_k (c : Row) : Fix (ini .k) c ↔ c = ini .a ∨ c = ini .b := by simp [Fix, kept, kind]
theorem fix_z (c : Row) : Fix (ini .z) c ↔ c = ini .h ∨ c = ini .k := by simp [Fix, kept, kind]
theorem fix_y (c : Row) : Fix (ini .y) c ↔ (c = ini .h ∨ c = ini .k) ∨ c = ini .z := by simp [Fix, kept, kind]
theorem ini_not_arm (i : Tag) : ¬ isArm (ini i) := by rintro ⟨_, _, _, _, e⟩; exact nomatch e

/-! the kinds only change in one direction -/
theorem stepKind_arm {κ : Kind} {t : Row} (h : stepKind κ t = .arm) : κ = .arm ∧ (t = ini .a ∨ t = ini .b) := by
  cases κ with
  | plain => simp [stepKind] at h
  | outer => simp [stepKind] at h
  | arm => simp only [stepKind] at h; split_ifs at h with e; exact ⟨rfl, e⟩
  | orbit => simp only [stepKind] at h; split_ifs at h
theorem stepKind_orbit {κ : Kind} {t : Row} (h : stepKind κ t = .orbit) : κ = .orbit ∧ (t = ini .y ∨ t = ini .z) := by
  cases κ with
  | plain => simp [stepKind] at h
  | outer => simp [stepKind] at h
  | arm => simp only [stepKind] at h; split_ifs at h
  | orbit => simp only [stepKind] at h; split_ifs at h with e; exact ⟨rfl, e⟩
theorem stepKind_outer {κ : Kind} {t : Row} : (stepKind κ t = .orbit ∨ stepKind κ t = .outer) ↔ (κ = .orbit ∨ κ = .outer) := by
  cases κ <;> simp only [stepKind] <;> first | (simp; done) | (split_ifs <;> simp)

theorem kind_arm {t p : Row} (h : kind (no t p) = .arm) : kind p = .arm := by
  by_cases f : Fix p t
  · rwa [no_fix f] at h
  · rw [kind_no f] at h; exact (stepKind_arm h).1
theorem kind_orbit {t p : Row} (h : kind (no t p) = .orbit) : kind p = .orbit := by
  by_cases f : Fix p t
  · rwa [no_fix f] at h
  · rw [kind_no f] at h; exact (stepKind_orbit h).1
theorem kind_outer {t p : Row} : (kind (no t p) = .orbit ∨ kind (no t p) = .outer) ↔ (kind p = .orbit ∨ kind p = .outer) := by
  by_cases f : Fix p t
  · rw [no_fix f]
  · rw [kind_no f]; exact stepKind_outer
theorem go_arm (L : List Row) : ∀ {p}, kind (go L p) = .arm → kind p = .arm := by
  induction L with
  | nil => intro p h; exact h
  | cons c L ih => intro p h; exact kind_arm (ih h)
theorem go_orbit (L : List Row) : ∀ {p}, kind (go L p) = .orbit → kind p = .orbit := by
  induction L with
  | nil => intro p h; exact h
  | cons c L ih => intro p h; exact kind_orbit (ih h)
theorem go_outer (L : List Row) : ∀ {p}, (kind (go L p) = .orbit ∨ kind (go L p) = .outer) → (kind p = .orbit ∨ kind p = .outer) := by
  induction L with
  | nil => intro p h; exact h
  | cons c L ih => intro p h; exact kind_outer.1 (ih h)

/-- after the no to `t` nothing new is excluded but `t` -/
theorem fix_of_no {t p c : Row} (h : Fix (no t p) c) : c = t ∨ Fix p c := by
  by_cases f : Fix p t
  · rw [no_fix f] at h; exact .inr h
  · unfold Fix at h
    rw [kept_no f] at h
    rcases h with h | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rcases List.mem_append.1 h with h | h
      · exact .inr (.inl (List.mem_filter.1 h).1)
      · exact .inl (by simpa using h)
    · exact .inr (.inr (.inl ⟨kind_arm h, e⟩))
    · exact .inr (.inr (.inr (.inl ⟨kind_orbit h, e⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨kind_outer.1 h, e⟩))))
    · exact absurd h (no_ne_ini f _)
    · rcases h with h | h <;> exact absurd h (no_ne_ini f _)

theorem fix_no (t p : Row) : Fix (no t p) t := by
  by_cases f : Fix p t
  · rwa [no_fix f]
  · exact .inl (by rw [kept_no f]; simp)
theorem no_no (t p : Row) : no t (no t p) = no t p := no_fix (fix_no t p)

/-! ### The rows that can be reached -/

/-- a row that can be reached from the eight by noes to such rows -/
inductive Good : Row → Prop
  | ini (i : Tag) : Good (ini i)
  | no {t p : Row} : Good t → Good p → Good (no t p)

theorem arm_ok {p : Row} (g : Good p) : kind p = .arm → (2 ≤ rk p ∧ rk p ≤ 3) ∧ (kept p = [] ∨ kept p = [ini .a] ∨ kept p = [ini .b]) := by
  induction g with
  | ini i => cases i <;> simp [kind, rk, kept]
  | @no t p _ _ _ ih =>
    intro h
    by_cases f : Fix p t
    · rw [no_fix f] at h ⊢; exact ih h
    · rw [kind_no f] at h
      obtain ⟨a, e⟩ := stepKind_arm h
      obtain ⟨b, c⟩ := ih a
      have em : (kept p).filter (fun u => Fix u t) = [] := by
        rcases c with c | c | c <;> rw [c] <;> simp [fix_a, fix_b]
      have t0 : rk t = 0 := by rcases e with rfl | rfl <;> rfl
      rw [rk_no f, kept_no f, em, t0]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases e with rfl | rfl <;> simp

theorem outer_ok {p : Row} (g : Good p) : (kind p = .orbit ∨ kind p = .outer) → 4 ≤ rk p := by
  induction g with
  | ini i => cases i <;> simp [kind, rk]
  | no _ _ _ ih => intro h; exact (ih (kind_outer.1 h)).trans (le_rk _ _)

theorem orbit_ok {p : Row} (g : Good p) : kind p = .orbit → ∀ c ∈ kept p, c = ini .y ∨ c = ini .z := by
  induction g with
  | ini i => intro _ c hc; simp [kept] at hc
  | @no t p _ _ _ ih =>
    intro h c hc
    by_cases f : Fix p t
    · rw [no_fix f] at h hc; exact ih h c hc
    · rw [kind_no f] at h
      rw [kept_no f] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih (stepKind_orbit h).1 c (List.mem_filter.1 hc).1
      · rw [List.mem_singleton.1 hc]; exact (stepKind_orbit h).2

/-- what a row excludes has a lower rank -/
theorem rk_lt {p : Row} (g : Good p) : ∀ {c}, Good c → Fix p c → rk c < rk p := by
  induction g with
  | ini i =>
    intro c gc h
    unfold Fix at h
    rcases h with h | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · simp [kept] at h
    · have := (arm_ok (.ini i) h).1.1
      rcases e with rfl | rfl <;> simp only [rk] at this ⊢ <;> omega
    · have := outer_ok (.ini i) (.inl h); subst e; simp only [rk] at this ⊢; omega
    · have := outer_ok (.ini i) h
      obtain ⟨L, m, r, H, rfl⟩ := e
      have := (arm_ok gc rfl).1.2; omega
    · rw [h, e]; simp [rk]
    · rcases h with h | h <;> rcases e with e | e <;> rw [h, e] <;> simp [rk]
  | @no t p gt gp _ ih =>
    intro c gc h
    by_cases f : Fix p t
    · rw [no_fix f] at h ⊢; exact ih gc h
    · rcases fix_of_no h with rfl | h
      · rw [rk_no f]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      · exact lt_of_lt_of_le (ih gc h) (le_rk _ _)

theorem not_self {t : Row} (g : Good t) : ¬ Fix t t := fun h => lt_irrefl _ (rk_lt g g h)

/-- the record has nothing at the rank of the row or above it -/
theorem record_zero {p : Row} (g : Good p) : ∀ v, rk p ≤ v → record p v = 0 := by
  induction g with
  | ini i => intro v _; rfl
  | @no t p _ _ _ ih =>
    intro v hv
    by_cases f : Fix p t
    · rw [no_fix f] at hv ⊢; exact ih v hv
    · rw [rk_no f] at hv
      rw [record_no f, upd_apply, ih v (le_trans (le_max_left _ _) hv)]
      have := le_trans (le_max_right _ _) hv
      rw [if_neg (by omega : ¬ rk t = v)]; simp

theorem good_kept {p : Row} (g : Good p) : ∀ c ∈ kept p, Good c := by
  induction g with
  | ini i => intro c hc; simp [kept] at hc
  | @no t p gt _ _ ih =>
    intro c hc
    by_cases f : Fix p t
    · rw [no_fix f] at hc; exact ih c hc
    · rw [kept_no f] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih c (List.mem_filter.1 hc).1
      · rwa [List.mem_singleton.1 hc]

/-- each of the noes that still count excludes the ones after it -/
theorem kept_pairwise {p : Row} (g : Good p) : (kept p).Pairwise Fix := by
  induction g with
  | ini i => exact List.Pairwise.nil
  | @no t p _ _ _ ih =>
    by_cases f : Fix p t
    · rwa [no_fix f]
    · rw [kept_no f, List.pairwise_append]
      refine ⟨ih.filter _, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
      rw [List.mem_singleton.1 hv]; simpa using (List.mem_filter.1 hu).2

theorem go_good {L : List Row} (hL : ∀ c ∈ L, Good c) : ∀ {p}, Good p → Good (go L p) := by
  induction L with
  | nil => intro p g; exact g
  | cons c L ih => intro p g; exact ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) (.no (hL c List.mem_cons_self) g)

/-- **the no to `t` keeps the status of every `c` that excludes `t`** -/
theorem status {c t p : Row} (gc : Good c) (h : Fix c t) (f : ¬ Fix p t) : Fix (no t p) c ↔ Fix p c := by
  refine ⟨fun e => (fix_of_no e).resolve_left (by rintro rfl; exact not_self gc h), fun e => ?_⟩
  unfold Fix at e
  rcases e with e | ⟨e, e'⟩ | ⟨e, rfl⟩ | ⟨e, e'⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl | rfl⟩
  · exact .inl (by rw [kept_no f]; exact List.mem_append_left _ (List.mem_filter.2 ⟨e, by simpa using h⟩))
  · have a : t = ini .a ∨ t = ini .b := by rcases e' with rfl | rfl <;> [exact (fix_h t).1 h; exact (fix_k t).1 h]
    exact .inr (.inl ⟨by rw [kind_no f, e]; simp [stepKind, a], e'⟩)
  · exact absurd h (fix_b t)
  · exact .inr (.inr (.inr (.inl ⟨kind_outer.2 e, e'⟩)))
  · exact absurd ((fix_y t).2 (.inl ((fix_z t).1 h))) f
  · exact absurd h (fix_a t)
  · exact absurd h (fix_b t)

/-! ### Heights -/

theorem th_lt {p : Row} (g : Good p) : th (rk p) < K (record p) := th_lt_K (record_zero g)

/-- the height is above the number of the record -/
def Up (p : Row) : Prop := K (record p) < height p

/-- the no to `c` goes down, wherever it is open -/
def Down (c : Row) : Prop := ∀ p, Good p → Up p → ¬ Fix p c → Up (no c p) ∧ height (no c p) < height p

theorem go_down {L : List Row} (hL : ∀ c ∈ L, Good c ∧ Down c) : ∀ {p}, Good p → Up p →
    Up (go L p) ∧ (go L p = p ∨ height (go L p) < height p) := by
  induction L with
  | nil => intro p _ u; exact ⟨u, .inl rfl⟩
  | cons c L ih =>
    intro p g u
    have hc := hL c List.mem_cons_self
    have ih' := @ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    by_cases f : Fix p c
    · rw [go_cons, no_fix f]; exact ih' g u
    · have d := hc.2 p g u f
      have := ih' (.no hc.1 g) d.1
      refine ⟨this.1, .inr ?_⟩
      rcases this.2 with e | e
      · rw [go_cons, e]; exact d.2
      · exact e.trans d.2

/-- if the noes of a list move `p`, one of them is open in `p`, and the end is not higher than after this one -/
theorem go_open {L : List Row} (hL : ∀ c ∈ L, Good c ∧ Down c) : ∀ {p}, Good p → Up p → go L p ≠ p →
    ∃ c ∈ L, ¬ Fix p c ∧ height (go L p) ≤ height (no c p) := by
  induction L with
  | nil => intro p _ _ n; exact absurd rfl n
  | cons c L ih =>
    intro p g u n
    have hc := hL c List.mem_cons_self
    have hL' : ∀ d ∈ L, Good d ∧ Down d := fun d hd => hL d (List.mem_cons_of_mem _ hd)
    by_cases f : Fix p c
    · rw [go_cons, no_fix f] at n ⊢
      obtain ⟨d, hd, a⟩ := ih hL' g u n
      exact ⟨d, List.mem_cons_of_mem _ hd, a⟩
    · refine ⟨c, List.mem_cons_self, f, ?_⟩
      have d := hc.2 p g u f
      rcases (go_down hL' (.no hc.1 g) d.1).2 with e | e
      · rw [go_cons, e]
      · exact e.le

theorem lam_lt {t p : Row} (gt : Good t) (hL : ∀ c ∈ kept t, Down c) (g : Good p) (u : Up p) (n : p ≠ t) : lam t p < height p := by
  unfold lam
  split_ifs with e
  · rcases (go_down (fun c hc => ⟨good_kept gt c hc, hL c hc⟩) g u).2 with e' | e'
    · exact absurd (e'.symm.trans e) n
    · rwa [e] at e'
  · exact ((th_anti (le_max_left _ _)).trans_lt (th_lt g)).trans u

/-- every no goes down where it is open, by induction on the rank of the row that it asks for -/
theorem down_all : ∀ (n : ℕ) (t : Row), Good t → rk t < n → Down t := by
  intro n
  induction n with
  | zero => intro t _ h; omega
  | succ n ih =>
    intro t gt ht p g u f
    have dn : ∀ c ∈ kept t, Good c ∧ Down c := fun c hc =>
      ⟨good_kept gt c hc, ih c (good_kept gt c hc) (by have := rk_lt gt (good_kept gt c hc) (.inl hc); omega)⟩
    have tp := (th_lt g).trans u
    unfold Up
    rw [record_no f, height_no f]
    by_cases e : p = t
    · rw [if_pos e]; subst e
      exact ⟨K_lt_th fun v hv => record_zero g v hv.le, tp⟩
    rw [if_neg e]
    have l := lam_lt gt (fun c hc => (dn c hc).2) g u e
    refine ⟨?_, turn_lt u tp l⟩
    by_cases a : go (kept t) p = t
    · -- the target itself: the noes of `t` lead from `p` to `t`
      have pt : rk p ≤ rk t := by rw [← a]; exact go_rk _ _
      have lt : lam t p = height t := if_pos a
      obtain ⟨c, hc, fc, hle⟩ := go_open dn g u (by rw [a]; exact Ne.symm e)
      have gc := (dn c hc).1
      have ct : rk c < rk t := rk_lt gt gc (.inl hc)
      have small : K (upd (record p) (rk t)) < th (rk t) := K_lt_th fun v hv => record_zero g v (by omega)
      refine small.trans_le ?_
      rw [a, height_no fc] at hle
      have hdc : ∀ d ∈ kept c, Good d ∧ Down d := fun d hd => by
        have gd := good_kept gc d hd
        have := rk_lt gc gd (.inl hd)
        exact ⟨gd, ih d gd (by omega)⟩
      by_cases pc : p = c
      · rw [if_pos pc] at hle; subst pc
        have : turn (height p) (K (record p)) (th (rk p)) (th (rk p)) ≤ turn (height p) (K (record p)) (th (rk p)) (lam t p) :=
          (turn_le u tp l tp).2 (by rw [lt]; exact hle)
        rw [turn_t tp] at this
        exact (th_anti pt).trans ((th_lt g).le.trans this)
      · rw [if_neg pc] at hle
        have lc := lam_lt gc (fun d hd => (hdc d hd).2) g u pc
        have : turn (height p) (K (record p)) (th (rk p)) (turn (height p) (K (record p)) (th (rk p)) (lam c p)) ≤ turn (height p) (K (record p)) (th (rk p)) (lam t p) :=
          (turn_le u tp l (turn_lt u tp lc)).2 (by rw [lt]; exact hle)
        rw [turn_turn u tp lc] at this
        refine le_trans ?_ this
        unfold lam
        split_ifs with b
        · have uc := (go_down hdc g u).1
          rw [b] at uc
          exact (th_anti ct.le).trans ((th_lt gc).le.trans uc.le)
        · exact th_anti (max_le pt ct.le)
    · -- every other row
      have lt : lam t p ≤ th (rk p) := by unfold lam; rw [if_neg a]; exact th_anti (le_max_left _ _)
      have := (turn_le u tp l tp).2 lt
      rw [turn_t tp] at this
      exact (K_upd _ _).trans_le this

theorem down {t : Row} (g : Good t) : Down t := down_all _ t g (Nat.lt_succ_self _)

theorem up {p : Row} (g : Good p) : Up p := by
  induction g with
  | ini i => show K 0 < K 0 + 1; linarith
  | @no t p gt gp _ ih =>
    by_cases f : Fix p t
    · rwa [no_fix f]
    · exact (down gt p gp ih f).1

theorem th_lt_height {p : Row} (g : Good p) : th (rk p) < height p := (th_lt g).trans (up g)

/-! ### Different histories meet -/

/-- a no to an older row is always worth the same -/
theorem height_old {c q : Row} (gq : Good q) (f : ¬ Fix q c) (h : rk c < rk q) : height (no c q) = K (record q) := by
  have n : go (kept c) q ≠ c := fun e => by have := go_rk (kept c) q; rw [e] at this; omega
  rw [height_no f, if_neg (by rintro rfl; omega), lam, if_neg n, max_eq_left h.le, turn_t (th_lt_height gq)]

theorem stepKind_two {κ : Kind} {c d : Row} (h : Fix d c) : stepKind (stepKind (stepKind κ c) d) c = stepKind (stepKind κ d) c := by
  cases κ with
  | plain => rfl
  | outer => rfl
  | arm =>
    have e : ¬ (d = ini .a ∨ d = ini .b) := by rintro (rfl | rfl) <;> [exact fix_a _ h; exact fix_b _ h]
    by_cases f : c = ini .a ∨ c = ini .b <;> simp [stepKind, e, f]
  | orbit =>
    by_cases e : d = ini .y ∨ d = ini .z
    · by_cases f : c = ini .y ∨ c = ini .z <;> simp [stepKind, e, f]
    · by_cases f : c = ini .y ∨ c = ini .z <;> simp [stepKind, e, f]

/-- **if `d` excludes `c`, the noes to `c`, `d`, `c` and to `d`, `c` leave the same row** -/
theorem two {c d p : Row} (gc : Good c) (gd : Good d) (g : Good p) (h : Fix d c) : no c (no d (no c p)) = no c (no d p) := by
  by_cases fc : Fix p c
  · rw [no_fix fc]
  by_cases fd : Fix p d
  · rw [no_fix ((status gd h fc).2 fd), no_fix fd, no_no]
  have fd' : ¬ Fix (no c p) d := fun e => fd ((status gd h fc).1 e)
  have cd := rk_lt gd gc h
  have ncd : c ≠ d := by rintro rfl; omega
  have q : ¬ Fix (no d p) c := fun e => (fix_of_no e).elim ncd fc
  have q' : ¬ Fix (no d (no c p)) c := by
    intro e
    unfold Fix at e
    rcases e with e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · rw [kept_no fd'] at e
      rcases List.mem_append.1 e with e | e
      · have := rk_lt gc gd (by simpa using (List.mem_filter.1 e).2); omega
      · exact ncd (List.mem_singleton.1 e)
    · have := kind_arm e; rw [kind_no fc] at this
      have := (stepKind_arm this).2
      rcases e' with rfl | rfl <;> rcases this with e | e <;> cases e
    · have := kind_orbit e; rw [kind_no fc] at this
      have := (stepKind_orbit this).2
      subst e'; rcases this with e | e <;> cases e
    · exact fc (.inr (.inr (.inr (.inl ⟨kind_outer.1 (kind_outer.1 e), e'⟩))))
    · exact no_ne_ini fd' _ e
    · rcases e with e | e <;> exact no_ne_ini fd' _ e
  have gq : Good (no d p) := .no gd g
  have gq' : Good (no d (no c p)) := .no gd (.no gc g)
  have mq : rk (no d p) = max (rk p) (rk d + 1) := rk_no fd
  have mq' : rk (no d (no c p)) = max (rk p) (rk d + 1) := by rw [rk_no fd', rk_no fc]; omega
  have rq : record (no d (no c p)) = record (no d p) := by rw [record_no fd', record_no fc, record_no fd, upd_upd cd]
  have hq := height_old gq q (by omega)
  have hq' := height_old gq' q' (by omega)
  have dc : ¬ Fix c d := fun e => by have := rk_lt gc gd e; omega
  rw [height_no q'] at hq'
  rw [height_no q] at hq
  rw [no_open q', no_open q, hq, hq', rq, mq, mq', kept_no fd', kept_no fc, kept_no fd, kind_no fd', kind_no fc, kind_no fd, stepKind_two h]
  congr 2
  simp only [List.filter_append, List.filter_filter, List.filter_cons, List.filter_nil, h, dc, decide_true, decide_false, if_true,
    List.append_nil, if_false, Bool.false_eq_true]
  congr 1
  apply List.filter_congr
  intro u _
  cases decide (Fix u c) <;> cases decide (Fix u d) <;> rfl

/-- a list of noes of which each excludes the following ones: it makes no difference to ask one of them beforehand -/
theorem go_inv {L : List Row} (hp : L.Pairwise Fix) (hL : ∀ c ∈ L, Good c) : ∀ {c p}, c ∈ L → Good p → go L (no c p) = go L p := by
  induction L with
  | nil => intro c p hc; simp at hc
  | cons d L ih =>
    intro c p hc g
    rw [List.pairwise_cons] at hp
    have gd := hL d List.mem_cons_self
    have hL' : ∀ c ∈ L, Good c := fun c hc => hL c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [go_cons, go_cons, no_no]
    · have gc := hL' c hc
      rw [go_cons, go_cons, ← ih hp.2 hL' hc (.no gd (.no gc g)), two gc gd g (hp.1 c hc), ih hp.2 hL' hc (.no gd g)]

theorem go_fix {L : List Row} {p : Row} (h : ∀ c ∈ L, Fix p c) : go L p = p := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [go_cons, no_fix (h c List.mem_cons_self)]; exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem at_self (s : Row) : go (kept s) s = s := go_fix fun _ hc => .inl hc

/-- whether the noes of `s` lead to `s` does not change under them -/
theorem target {s c p : Row} (gs : Good s) (g : Good p) (h : Fix s c) : go (kept s) (no c p) = s ↔ go (kept s) p = s := by
  by_cases hc : c ∈ kept s
  · rw [go_inv (kept_pairwise gs) (good_kept gs) hc g]
  by_cases f : Fix p c
  · rw [no_fix f]
  unfold Fix at h
  rcases h with h | ⟨h, e⟩ | ⟨h, rfl⟩ | ⟨h, e⟩ | ⟨rfl, rfl⟩ | ⟨h, e⟩
  · exact absurd h hc
  · refine iff_of_false (fun a => ?_) fun a => f (.inr (.inl ⟨go_arm (kept s) (by rw [a]; exact h), e⟩))
    have := go_arm (kept s) (p := no c p) (by rw [a]; exact h)
    rw [kind_no f] at this
    have := (stepKind_arm this).2
    rcases e with rfl | rfl <;> rcases this with e | e <;> cases e
  · exact iff_of_false (fun a => f (.inr (.inr (.inl ⟨kind_orbit (go_orbit (kept s) (by rw [a]; exact h)), rfl⟩))))
      fun a => f (.inr (.inr (.inl ⟨go_orbit (kept s) (by rw [a]; exact h), rfl⟩)))
  · exact iff_of_false (fun a => f (.inr (.inr (.inr (.inl ⟨kind_outer.1 (go_outer (kept s) (by rw [a]; exact h)), e⟩)))))
      fun a => f (.inr (.inr (.inr (.inl ⟨go_outer (kept s) (by rw [a]; exact h), e⟩))))
  · refine iff_of_false (fun a => no_ne_ini f _ a) fun a => ?_
    have a' : p = ini .y := a
    subst a'; exact f ((fix_y _).2 (.inr rfl))
  · rcases h with rfl | rfl
    · refine iff_of_false (fun a => no_ne_ini f _ a) fun a => ?_
      have a' : p = ini .h := a
      subst a'; exact f ((fix_h _).2 e)
    · refine iff_of_false (fun a => no_ne_ini f _ a) fun a => ?_
      have a' : p = ini .k := a
      subst a'; exact f ((fix_k _).2 e)

/-- **the chain law**: what `s` is worth does not change under the noes that `s` settles -/
theorem lam_no {s c p : Row} (gs : Good s) (gc : Good c) (g : Good p) (h : Fix s c) : lam s (no c p) = lam s p := by
  have r := rk_lt gs gc h
  have m : max (rk (no c p)) (rk s) = max (rk p) (rk s) := by
    by_cases f : Fix p c
    · rw [no_fix f]
    · rw [rk_no f]; omega
  unfold lam
  rw [m]
  by_cases e : go (kept s) p = s
  · rw [if_pos e, if_pos ((target gs g h).2 e)]
  · rw [if_neg e, if_neg fun a => e ((target gs g h).1 a)]

theorem lam_self (s : Row) : lam s s = height s := if_pos (at_self s)

/-! ### The rows and moves together -/

theorem fix_iff {t p : Row} (gt : Good t) (gp : Good p) : no t p = p ↔ Fix p t :=
  ⟨fun e => by by_contra f; exact (down gt p gp (up gp) f).2.ne (by rw [e]), no_fix⟩

/-- the rows that can be reached, with their moves -/
noncomputable def moves : Moves {p : Row // Good p} where
  H p := height p.1
  n t p := ⟨no t.1 p.1, .no t.2 p.2⟩
  lam t p := lam t.1 p.1
  ne t e := not_self t.2 ((fix_iff t.2 t.2).1 (congrArg Subtype.val e))
  idem t p := Subtype.ext (no_no _ _)
  down t p n := (down t.2 p.1 p.2 (up p.2) fun f => n (Subtype.ext (no_fix f))).2
  self t := lam_self _
  lt t p n _ := lam_lt t.2 (fun c hc => down (good_kept t.2 c hc)) p.2 (up p.2) fun e => n (Subtype.ext e)
  rev p t u n n' o o' := by
    have f : ¬ Fix p.1 t.1 := fun f => o (Subtype.ext (no_fix f))
    have f' : ¬ Fix p.1 u.1 := fun f => o' (Subtype.ext (no_fix f))
    have m : p.1 ≠ t.1 := fun e => n (Subtype.ext e)
    have m' : p.1 ≠ u.1 := fun e => n' (Subtype.ext e)
    have hp := up p.2; have ht := th_lt_height p.2
    have l := lam_lt t.2 (fun c hc => down (good_kept t.2 c hc)) p.2 hp m
    have l' := lam_lt u.2 (fun c hc => down (good_kept u.2 c hc)) p.2 hp m'
    show (_ ↔ height (no t.1 p.1) ≤ height (no u.1 p.1)) ∧ (height (no u.1 p.1) ≤ _ ↔ height (no t.1 p.1) ≤ _) ∧ (_ ≤ height (no t.1 p.1) ↔ _ ≤ height (no u.1 p.1))
    rw [height_no f, height_no f', if_neg m, if_neg m']
    refine ⟨(turn_le hp ht l' l).symm, ?_, ?_⟩
    · have := turn_le hp ht (turn_lt hp ht l') l; rw [turn_turn hp ht l'] at this; exact this.symm
    · have := turn_le hp ht l' (turn_lt hp ht l); rw [turn_turn hp ht l] at this; exact this.symm
  keep s t p e := by
    have f := (fix_iff t.2 s.2).1 (congrArg Subtype.val e)
    have k : ∀ q : {p : Row // Good p}, ((⟨no s.1 q.1, .no s.2 q.2⟩ : {p : Row // Good p}) = q ↔ Fix q.1 s.1) := fun q =>
      Subtype.ext_iff.trans (fix_iff s.2 q.2)
    rw [k, k]
    by_cases g : Fix p.1 t.1
    · show Fix (no t.1 p.1) s.1 ↔ _; rw [no_fix g]
    · exact status s.2 f g
  law s t p e := lam_no s.2 t.2 p.2 ((fix_iff t.2 s.2).1 (congrArg Subtype.val e))

theorem pair_of {L : List Row} (h : L.Pairwise Fix) {u v : Row} (hu : u ∈ L) (hv : v ∈ L) (n : u ≠ v) : Fix u v ∨ Fix v u := by
  induction L with
  | nil => simp at hu
  | cons c L ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hu with e | mu
    · rcases List.mem_cons.1 hv with e' | mv
      · exact absurd (e.trans e'.symm) n
      · exact .inl (e ▸ h.1 v mv)
    · rcases List.mem_cons.1 hv with e' | mv
      · exact .inr (e' ▸ h.1 u mu)
      · exact ih h.2 mu mv

/-- only `h` and `k` exclude both `a` and `b` -/
theorem only_hk {u : Row} (g : Good u) (ha : Fix u (ini .a)) (hb : Fix u (ini .b)) : u = ini .h ∨ u = ini .k := by
  unfold Fix at ha
  rcases ha with ha | ⟨_, e | e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨h, _⟩
  · unfold Fix at hb
    rcases hb with hb | ⟨_, e | e⟩ | ⟨o, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨h, _⟩
    · rcases pair_of (kept_pairwise g) ha hb (by simp) with f | f
      · exact absurd f (fix_a _)
      · exact absurd f (fix_b _)
    · cases e
    · cases e
    · rcases orbit_ok g o _ ha with e | e <;> cases e
    · exact absurd e (ini_not_arm _)
    · cases e
    · exact h
  · cases e
  · cases e
  · cases e
  · exact absurd e (ini_not_arm _)
  · cases e
  · exact h

/-- the rows that exclude `h` and `k` -/
theorem between_ok {u : Row} (g : Good u) (fh : Fix u (ini .h)) (hk : Fix u (ini .k)) : u = ini .y ∨ u = ini .z ∨ isArm u := by
  by_cases a : kind u = .arm
  · cases u with
    | ini i => cases i <;> simp [kind] at a ⊢
    | mk κ L m r H => have a' : κ = .arm := a; subst a'; exact .inr (.inr ⟨_, _, _, _, rfl⟩)
  have mem : ∀ i : Tag, i = .h ∨ i = .k → Fix u (ini i) → ini i ∈ kept u := by
    intro i hi f
    unfold Fix at f
    rcases f with f | ⟨f, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨rfl, _⟩ | ⟨_, e | e⟩
    · exact f
    · exact absurd f a
    · cases e; simp at hi
    · exact absurd e (ini_not_arm _)
    · exact absurd rfl a
    · cases e; simp at hi
    · cases e; simp at hi
  rcases pair_of (kept_pairwise g) (mem .h (.inl rfl) fh) (mem .k (.inr rfl) hk) (by simp) with f | f
  · rcases (fix_h _).1 f with e | e <;> cases e
  · rcases (fix_k _).1 f with e | e <;> cases e

theorem x_open {t : Row} (h : t = ini .y ∨ t = ini .z) : ¬ Fix (ini .x) t := by
  rcases h with rfl | rfl <;> simp [Fix, kept, kind, ini_not_arm]

noncomputable abbrev xy := no (ini .y) (ini .x)
noncomputable abbrev xz := no (ini .z) (ini .x)
noncomputable abbrev xyz := no (ini .z) xy
noncomputable abbrev xzy := no (ini .y) xz

theorem xy_open : ¬ Fix xy (ini .z) := fun f => (fix_of_no f).elim (by simp) (x_open (.inr rfl))
theorem xz_open : ¬ Fix xz (ini .y) := fun f => (fix_of_no f).elim (by simp) (x_open (.inl rfl))
theorem y_z : Fix (ini .y) (ini .z) := (fix_y _).2 (.inr rfl)
theorem kind_xy : kind xy = .orbit := by rw [xy, kind_no (x_open (.inl rfl))]; simp [kind, stepKind]
theorem kind_xz : kind xz = .orbit := by rw [xz, kind_no (x_open (.inr rfl))]; simp [kind, stepKind]
theorem kind_xyz : kind xyz = .orbit := by rw [xyz, kind_no xy_open, kind_xy]; simp [stepKind]
theorem kind_xzy : kind xzy = .orbit := by rw [xzy, kind_no xz_open, kind_xz]; simp [stepKind]
theorem y_xyz : no (ini .y) xyz = xyz := no_fix ((status (.ini .y) y_z xy_open).2 (fix_no _ _))
theorem z_xzy : no (ini .z) xzy = xyz := two (.ini .z) (.ini .y) (.ini .x) y_z
theorem xzy_z : ¬ Fix xzy (ini .z) := by
  intro f
  unfold Fix at f
  rcases f with f | ⟨f, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · rw [xzy, kept_no xz_open] at f
    rcases List.mem_append.1 f with f | f
    · have := rk_lt (.ini .z) (.ini .y) (by simpa using (List.mem_filter.1 f).2); simp [rk] at this
    · simp at f
  · rw [kind_xzy] at f; cases f
  · cases e
  · exact absurd e (ini_not_arm _)
  · exact no_ne_ini xz_open _ e
  · rcases e with e | e <;> exact no_ne_ini xz_open _ e

/-- the five rows around `x` -/
def five (r : Row) : Prop := r = ini .x ∨ r = xy ∨ r = xz ∨ r = xyz ∨ r = xzy

theorem five_orbit {r : Row} (h : five r) : kind r = .orbit := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [rfl, kind_xy, kind_xz, kind_xyz, kind_xzy]

theorem five_y {r : Row} (h : five r) : five (no (ini .y) r) := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · rw [no_no]; exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr rfl)))
  · rw [y_xyz]; exact .inr (.inr (.inr (.inl rfl)))
  · rw [no_no]; exact .inr (.inr (.inr (.inr rfl)))
theorem five_z {r : Row} (h : five r) : five (no (ini .z) r) := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · rw [no_no]; exact .inr (.inr (.inl rfl))
  · rw [no_no]; exact .inr (.inr (.inr (.inl rfl)))
  · rw [z_xzy]; exact .inr (.inr (.inr (.inl rfl)))
theorem five_end {r : Row} (h : five r) : no (ini .z) (no (ini .y) r) = xyz := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [no_no]
  · exact z_xzy
  · rw [y_xyz, no_no]
  · rw [no_no]; exact z_xzy

/-- in an orbit row the noes to `b` and to every row of the arm change nothing -/
theorem orbit_fix {r u : Row} (h : kind r = .orbit) (e : isArm u ∨ u = ini .b) : no u r = r := by
  rcases e with e | rfl
  · exact no_fix (.inr (.inr (.inr (.inl ⟨.inl h, e⟩))))
  · exact no_fix (.inr (.inr (.inl ⟨h, rfl⟩)))

abbrev R0 (i : Tag) : {p : Row // Good p} := ⟨ini i, .ini i⟩

theorem mfix {t p : {p : Row // Good p}} : moves.n t p = p ↔ Fix p.1 t.1 := Subtype.ext_iff.trans (fix_iff t.2 p.2)

/-- the rows between `a` and `b` -/
theorem bt_ok {u : {p : Row // Good p}} (h : moves.Bt (R0 .a) (R0 .b) u) : u.1 = ini .y ∨ u.1 = ini .z ∨ isArm u.1 :=
  between_ok u.2 (mfix.1 (h (R0 .h) (mfix.2 ((fix_h _).2 (.inl rfl))) (mfix.2 ((fix_h _).2 (.inr rfl)))))
    (mfix.1 (h (R0 .k) (mfix.2 ((fix_k _).2 (.inl rfl))) (mfix.2 ((fix_k _).2 (.inr rfl)))))

theorem free_a {s t : Tag} (hs : ini s ≠ ini .a) : moves.Free (R0 .a) [R0 s, R0 t, R0 .b] := by
  have g : Good (no (ini s) (ini .a)) := .no (.ini s) (.ini .a)
  have n1 : ∀ i, no (ini s) (ini .a) ≠ ini i := fun i => no_ne_ini (fix_a _) i
  refine ⟨fun e => hs (congrArg Subtype.val e).symm, fun e => n1 t (congrArg Subtype.val e), fun e => ?_, trivial⟩
  have e' : no (ini t) (no (ini s) (ini .a)) = ini .b := congrArg Subtype.val e
  by_cases f : Fix (no (ini s) (ini .a)) (ini t)
  · rw [no_fix f] at e'; exact n1 _ e'
  · exact no_ne_ini f _ e'

/-- **The five rows around `x`** are what the two clauses about round trips need. -/
noncomputable def arm : moves.Arm (R0 .a) (R0 .b) (R0 .x) (R0 .y) (R0 .z) where
  y_bt u ha hb := by
    rcases only_hk u.2 (mfix.1 ha) (mfix.1 hb) with e | e <;> exact mfix.2 (by rw [e]; exact (fix_y _).2 (by simp))
  z_bt u ha hb := by
    rcases only_hk u.2 (mfix.1 ha) (mfix.1 hb) with e | e <;> exact mfix.2 (by rw [e]; exact (fix_z _).2 (by simp))
  free := free_a (by simp)
  free' := free_a (by simp)
  S := {r | five r.1}
  x_mem := .inl rfl
  closed r hr u hu := by
    have o := five_orbit hr
    have c : u.1 = ini .y ∨ u.1 = ini .z ∨ isArm u.1 ∨ u.1 = ini .b := by
      rcases hu with hu | rfl
      · rcases bt_ok hu with e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e))]
      · exact .inr (.inr (.inr rfl))
    constructor
    · rintro rfl
      rcases c with e | e | ⟨_, _, _, _, e⟩ | e <;> rw [e] at o <;> cases o
    · show five (no u.1 r.1)
      rcases c with e | e | e
      · rw [e]; exact five_y hr
      · rw [e]; exact five_z hr
      · rw [orbit_fix o e]; exact hr
  e := ⟨xyz, .no (.ini .z) (.no (.ini .y) (.ini .x))⟩
  e_mem := .inr (.inr (.inr (.inl rfl)))
  e_fix u hu := by
    refine Subtype.ext ?_
    show no u.1 xyz = xyz
    rcases hu with hu | rfl
    · rcases bt_ok hu with e | e | e
      · rw [e]; exact y_xyz
      · rw [e]; exact no_no _ _
      · exact orbit_fix kind_xyz (.inl e)
    · exact orbit_fix kind_xyz (.inr rfl)
  to_e r hr := by
    refine Subtype.ext ?_
    show no (ini .b) (no (ini .z) (no (ini .y) r.1)) = xyz
    rw [five_end hr]; exact orbit_fix kind_xyz (.inr rfl)
  other e := by
    have e' : no (ini .b) xzy = xyz := congrArg Subtype.val e
    rw [orbit_fix kind_xzy (.inr rfl)] at e'
    exact xzy_z (e' ▸ fix_no _ _)

end Row

end ChainLaw.Plausibility.OneWay

namespace ChainLaw.Plausibility

/-- **All ten clauses do not give the premises**, as long as `a` need not exclude `b`. -/
theorem one_way : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Reconstruction.Clause, j.Holds R ans a b x y z) ∧ ∃ w Q, ¬ R.ge w (w ++ [Q]) :=
  ⟨_, OneWay.of_moves OneWay.Row.moves (o := OneWay.Row.R0 .o) (fun _ e => OneWay.Row.fix_o _ (OneWay.Row.mfix.1 e)) OneWay.Row.arm⟩

end ChainLaw.Plausibility
