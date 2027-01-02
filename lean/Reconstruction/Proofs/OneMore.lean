import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Set

/-!
# One more is enough

Round trips from a state are compared by what they cost.  What comes before both of them makes no difference to a comparison.  Of what comes
after both, nothing is known.  The rule `AddsUp` says only this: if `a` costs less than `b`, then for some number of repetitions it costs no
more than `b`, even if it is taken once more.  The rule can be used again for powers, so the advantage pays for any number of copies
(`amplify`).  From this follows that two round trips can be exchanged (`swap`), and then that the advantage makes up for anything (`full`).

If what comes after both made no difference either, this would be a theorem of Alimov on ordered semigroups: the rule says that there are no
anomalous pairs.
-/

set_option autoImplicit false

namespace ChainLaw

/-- `le a b` says that `a` costs at most as much as `b`, and `1` is to do nothing. -/
structure Costs (L : Type*) [Monoid L] where
  le : L → L → Prop
  total : ∀ a b, le a b ∨ le b a
  trans : ∀ {a b c}, le a b → le b c → le a c
  one_le : ∀ a, le 1 a
  left : ∀ {a b c}, le (a * b) (a * c) ↔ le b c

namespace Costs

variable {L : Type*} [Monoid L] (S : Costs L)

def lt (a b : L) : Prop := ¬ S.le b a

/-- the cheaper one can be taken once more -/
def OnceMore : Prop := ∀ a b, S.lt a b → ∃ n : ℕ, S.le (a ^ (n + 1)) (b ^ n)

variable {S}

theorem refl (a : L) : S.le a a := (S.total a a).elim id id
theorem lt.le {a b : L} (h : S.lt a b) : S.le a b := (S.total a b).resolve_right h
theorem le_lt {a b c : L} (h : S.le a b) (k : S.lt b c) : S.lt a c := fun j => k (S.trans j h)
theorem lt_le {a b c : L} (h : S.lt a b) (k : S.le b c) : S.lt a c := fun j => h (S.trans k j)
theorem lt_left {a b c : L} (h : S.lt b c) : S.lt (a * b) (a * c) := fun j => h (S.left.1 j)

theorem le_mul (a b : L) : S.le a (a * b) := by
  have := (S.left (a := a)).2 (S.one_le b); rwa [mul_one] at this

theorem pow_le (a : L) {m n : ℕ} (h : m ≤ n) : S.le (a ^ m) (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; exact le_mul _ _

theorem pow_lt {a : L} (ha : S.lt 1 a) (n : ℕ) : S.lt (a ^ n) (a ^ (n + 1)) := by
  have := lt_left (a := a ^ n) ha
  rwa [mul_one, ← pow_succ] at this

theorem one_lt_pow {a : L} (ha : S.lt 1 a) {n : ℕ} (hn : n ≠ 0) : S.lt 1 (a ^ n) :=
  lt_le ha (by simpa using pow_le (S := S) a (Nat.one_le_iff_ne_zero.2 hn))

variable (o : S.OnceMore)
include o

/-- **The advantage pays for any number of copies.**  The rule is used again for powers of `a` and `b`. -/
theorem amplify {a b : L} (ha : S.lt 1 a) (h : S.lt a b) (r : ℕ) : ∃ n : ℕ, S.le (a ^ (n + r + 1)) (b ^ n) := by
  induction r with
  | zero => exact o a b h
  | succ r ih =>
    obtain ⟨n, hn⟩ := ih
    have n0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn; exact one_lt_pow ha (Nat.succ_ne_zero _) hn
    have lt := le_lt hn (lt_le (pow_lt (lt_le ha h.le) n) (pow_le b (show n + 1 ≤ n + r + 1 by omega)))
    obtain ⟨m, hm⟩ := o _ _ lt
    rw [← pow_mul, ← pow_mul, Nat.mul_succ] at hm
    exact ⟨_, S.trans (pow_le a (by omega)) hm⟩

/-- **What costs something can as well come at the end.**  If `a z` cost less than `z a`, then all powers of `a z a` would stay below one power
    of `a z`. -/
theorem move {a : L} (ha : S.lt 1 a) (z : L) : S.le (z * a) (a * z) := by
  by_contra h
  set F := a * z with hF
  have aF : S.le a F := le_mul a z
  have F1 : S.lt 1 F := lt_le ha aF
  obtain ⟨n, hn⟩ := amplify o F1 h 1
  have bound : S.le (F * a * F ^ (n + 2)) (F ^ (n + 2)) := by
    have e : F * a * (z * a) ^ n = F ^ (n + 1) * a := by rw [mul_assoc, ← mul_pow_mul, ← mul_assoc, ← pow_succ']
    have k := (S.left (a := F * a)).2 hn
    rw [e] at k
    exact S.trans k (by rw [pow_succ F (n + 1)]; exact S.left.2 aF)
  have all : ∀ j : ℕ, S.le ((F * a) ^ j) (F ^ (n + 2)) := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact S.one_le _
    | succ j ih => rw [pow_succ']; exact S.trans (S.left.2 ih) bound
  obtain ⟨m, hm⟩ := amplify o F1 (by simpa using lt_left (a := F) ha) (n + 2)
  exact pow_lt F1 (n + 2) (S.trans (pow_le F (by omega)) (S.trans hm (all m)))

/-- **Two round trips can be exchanged**, up to ties. -/
theorem swap (a b : L) : S.le (a * b) (b * a) := by
  by_cases ha : S.lt 1 a
  · have h := move o (lt_le ha (le_mul a b)) a
    rw [mul_assoc] at h
    exact S.left.1 h
  by_cases hb : S.lt 1 b
  · exact move o hb a
  have h : S.le (a * b) a := by simpa using (S.left (a := a)).2 (not_not.1 hb)
  exact S.trans h (S.trans (not_not.1 ha) (S.one_le _))

theorem right {a b : L} (h : S.le a b) (c : L) : S.le (a * c) (b * c) :=
  S.trans (swap o _ _) (S.trans (S.left.2 h) (swap o _ _))

theorem pow_mono {a b : L} (h : S.le a b) (n : ℕ) : S.le (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact S.refl _
  | succ n ih => rw [pow_succ', pow_succ']; exact S.trans (S.left.2 ih) (right o h _)

theorem mul_pow_le (a b : L) (n : ℕ) : S.le ((a * b) ^ n) (a ^ n * b ^ n) := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; exact S.refl _
  | succ n ih =>
    have e : a ^ (n + 1) * b ^ (n + 1) = a * (a ^ n * b * b ^ n) := by rw [pow_succ', pow_succ']; simp only [mul_assoc]
    rw [pow_succ', e, mul_assoc]
    refine S.left.2 (S.trans (S.left.2 ih) ?_)
    rw [← mul_assoc]; exact right o (swap o _ _) _

/-- what costs something goes beyond everything, if it is repeated often enough -/
theorem beyond {a : L} (ha : S.lt 1 a) (b : L) : ∃ n : ℕ, S.le b (a ^ n) := by
  have : S.lt b (b * a) := by simpa using lt_left (a := b) ha
  obtain ⟨n, hn⟩ := o _ _ this
  have := S.trans hn (mul_pow_le o b a n)
  rw [pow_succ] at this
  exact ⟨n, S.left.1 this⟩

/-- **The advantage makes up for anything.** -/
theorem full {a b : L} (h : S.lt a b) (c : L) : ∃ n : ℕ, S.le (a ^ n * c) (b ^ n) := by
  by_cases ha : S.lt 1 a
  · obtain ⟨k, hk⟩ := beyond o ha c
    obtain ⟨n, hn⟩ := amplify o ha h k
    refine ⟨n, S.trans (S.left.2 hk) (S.trans ?_ hn)⟩
    rw [← pow_add]; exact pow_le a (by omega)
  · obtain ⟨n, hn⟩ := beyond o (le_lt (S.one_le a) h) c
    have k := right o (pow_mono o (not_not.1 ha) n) c
    rw [one_pow, one_mul] at k
    exact ⟨n, S.trans k hn⟩

end Costs

end ChainLaw
