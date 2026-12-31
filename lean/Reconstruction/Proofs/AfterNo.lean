import Mathlib.Tactic.ByContra

/-!
# What a no leaves, as long as one state may exclude another without being excluded by it

That exclusion is mutual is not among the premises.  Here states are given with the relation "`x` excludes `u`" and the state that the
no to `t` leaves of `x`, and with seven rules for them, which `Reconstruction/Proofs/Cost.lean` takes from the premises.  A state is
*firm* if it excludes every state that excludes it.

* `Firm.after`: what the no to a firm state leaves of a state that sees it is firm.
* `Wide.firm`: if `a` is firm and there is room for a third direction at `a`, then `a` sees only firm states.
* `mutual_of`: a firm state that sees only firm states is excluded by all that it excludes.
* `Wide.mutual`: so exclusion is mutual around `a`, and nothing leads into this set of states or out of it: `Wide.out`, `Wide.into`.
-/

set_option autoImplicit false

namespace ChainLaw

/-- states, of which one may exclude another, and what the no to `t` leaves of `x` -/
structure AfterNo (X : Type*) where
  /-- `x` excludes `u` -/
  E : X → X → Prop
  /-- what the no to `t` leaves of `x` -/
  n : X → X → X
  irr : ∀ x, ¬ E x x
  aft : ∀ {t x}, x ≠ t → E (n t x) t
  law : ∀ {t x u}, x ≠ t → E u t → (E x u ↔ E (n t x) u)
  fix : ∀ {t x}, E x t → n t x = x
  /-- if `t` excludes what the no to `t` leaves of `x`, then the no to that leaves `t` -/
  back : ∀ {t x}, x ≠ t → E t (n t x) → x ≠ n t x → n (n t x) x = t
  /-- the noes to two states that exclude each other can be exchanged -/
  comm : ∀ {a u x}, E a u → E u a → x ≠ a → x ≠ u → n a x ≠ u → n u x ≠ a → n u (n a x) = n a (n u x)
  /-- if `s` excludes `q` and is not excluded by it, then `q` sees a state `z` that excludes `q` and that sees the same as `q` of all that
      excludes `q` -/
  one_way : ∀ {s q}, E s q → ¬ E q s → ∃ z, E z q ∧ ¬ E q z ∧ (∀ u, E u q → (E q u ↔ E z u)) ∧ (E s z → E (n s q) q → z = n s q)

namespace AfterNo

variable {X : Type*} (F : AfterNo X)

/-- `x` excludes all that excludes it -/
def Firm (x : X) : Prop := ∀ u, F.E u x → F.E x u

variable {F}

theorem ne_of {x y z : X} (h : F.E x z) (k : ¬ F.E y z) : y ≠ x := fun e => k (e ▸ h)

/-- a state sees what the no to `t` leaves of it -/
theorem sees {t x : X} (h : x ≠ t) : ¬ F.E x (F.n t x) := fun k => F.irr _ ((F.law h (F.aft h)).1 k)

namespace Firm

variable {a p : X} (ga : F.Firm a) (h : p ≠ a) (k : ¬ F.E p a)
include ga h k

theorem back : F.n (F.n a p) p = a := F.back h (ga _ (F.aft h)) (ne_of (F.aft h) k)

/-- **The line**: what excludes `a` and what the no to `a` leaves of `p` is excluded by `p`. -/
theorem line {w : X} (wa : F.E w a) (wc : F.E w (F.n a p)) : F.E p w := by
  have := (F.law (ne_of (F.aft h) k) wc).2
  rw [ga.back h k] at this
  exact this (ga _ wa)

/-- what the no to a firm state leaves is firm -/
theorem after : F.Firm (F.n a p) := by
  intro u hu
  by_contra m
  obtain ⟨z, zc, cz, f, _⟩ := F.one_way hu m
  have za := (f a (ga _ (F.aft h))).1 (F.aft h)
  exact cz ((F.law h za).1 (ga.line h k za zc))

end Firm

/-- if the no to `t` leaves of `c` the firm state `r`, then the no to `r` leaves `t` -/
theorem after_back {c t : X} (h : c ≠ t) (k : ¬ F.E c t) (gr : F.Firm (F.n t c)) : F.n (F.n t c) c = t := by
  have rt := F.aft h
  have cr := ne_of rt k
  have c1 := F.aft cr
  by_contra ne
  have c1t : ¬ F.E (F.n (F.n t c) c) t := fun e => sees cr ((F.law h e).2 (gr _ c1))
  have r2 : F.E (F.n t (F.n (F.n t c) c)) (F.n t c) := (F.law ne rt).1 c1
  exact sees ne ((F.law cr r2).1 ((F.law h (F.aft ne)).2 (gr _ r2)))

/-- a state is firm if its no leaves a firm state of a state that sees it -/
theorem firm_of_after {c t : X} (h : c ≠ t) (k : ¬ F.E c t) (gr : F.Firm (F.n t c)) : F.Firm t := by
  have := gr.after (ne_of (F.aft h) k) (sees h)
  rwa [after_back h k gr] at this

/-! ### What the no to `a` leaves of the states that see `a` -/

/-- the no to `a` leaves `t` of a state that sees `a` -/
def Side (F : AfterNo X) (a t : X) : Prop := ∃ p, p ≠ a ∧ ¬ F.E p a ∧ F.n a p = t

namespace Side

theorem excl {a t : X} (s : F.Side a t) : F.E t a := by obtain ⟨p, h, _, rfl⟩ := s; exact F.aft h

variable {a c u : X} (ga : F.Firm a) (s : F.Side a c)
include ga s

theorem firm : F.Firm c := by obtain ⟨p, h, k, rfl⟩ := s; exact ga.after h k

/-- further noes to states that exclude `a` lead to no others -/
theorem no (ua : F.E u a) (cu : c ≠ u) : F.Side a (F.n u c) := by
  obtain ⟨p, h, k, rfl⟩ := s
  have pu := ne_of ua k
  have r2 : F.E (F.n u (F.n a p)) a := (F.law cu (ga _ ua)).1 (F.aft h)
  have ne : F.n u p ≠ a := fun e => sees cu ((F.law h r2).1 ((F.law pu (F.aft cu)).2 (e ▸ ga _ r2)))
  exact ⟨F.n u p, ne, fun e => k ((F.law pu (ga _ ua)).2 e), (F.comm (ga _ ua) ua h pu cu ne).symm⟩

/-- they see no others among the states that exclude `a` -/
theorem mem (ua : F.E u a) (cu : ¬ F.E c u) : F.Side a u := by
  by_cases e : c = u
  · exact e ▸ s
  · have r := s.no ga ua e
    have := s.no ga r.excl (ne_of (F.aft e) cu)
    rwa [after_back e cu (r.firm ga)] at this

/-- what `a` excludes and they see is firm -/
theorem firm_of (h : F.E a u) (cu : ¬ F.E c u) : F.Firm u := by
  by_cases e : c = u
  · exact e ▸ s.firm ga
  · exact firm_of_after e cu ((s.mem ga ((F.law e h).1 s.excl) (sees e)).firm ga)

end Side

/-! ### A third direction -/

/-- `a` is firm, and of two states that the no to `a` leaves the one excludes the other -/
def Wide (F : AfterNo X) (a : X) : Prop := F.Firm a ∧ ∃ b m, F.Side a b ∧ F.Side a m ∧ F.E m b

theorem Wide.third {a c : X} (W : F.Wide a) (s : F.Side a c) : ∃ w, F.Side a w ∧ F.E w c := by
  obtain ⟨ga, b, m, sb, sm, mb⟩ := W
  by_cases cb : F.E c b
  · exact ⟨b, sb, sb.firm ga _ cb⟩
  · by_cases e : c = b
    · exact ⟨m, sm, e ▸ mb⟩
    · exact ⟨F.n c b, sb.no ga s.excl (Ne.symm e), F.aft (Ne.symm e)⟩

/-- **What `a` sees is firm.** -/
theorem Wide.firm {a t : X} (W : F.Wide a) (h : ¬ F.E a t) : F.Firm t := by
  have ga := W.1
  by_cases e : t = a
  · exact e ▸ ga
  · have ta : ¬ F.E t a := fun k => h (ga _ k)
    obtain ⟨w, sw, wc⟩ := W.third ⟨t, e, ta, rfl⟩
    have tw := ga.line e ta sw.excl wc
    have gw := sw.firm ga
    obtain ⟨q, qa, k, rfl⟩ := sw
    exact (Side.mem gw ⟨q, ne_of (F.aft qa) k, sees qa, ga.back qa k⟩ tw h).firm gw

/-- **If the firm state `s` sees only firm states, then what it excludes excludes it.** -/
theorem mutual_of {s q : X} (gs : F.Firm s) (S : ∀ t, ¬ F.E s t → F.Firm t) (h : F.E s q) : F.E q s := by
  by_contra k
  have nq : ¬ F.Firm q := fun g => k (g _ h)
  have qs := ne_of h (F.irr q)
  have cq : F.E (F.n s q) q := by by_contra m; exact nq (Side.firm_of gs ⟨q, qs, k, rfl⟩ h m)
  obtain ⟨z, zq, qz, f, e⟩ := F.one_way h k
  have nz : ¬ F.Firm z := by
    intro gz
    have n := ne_of zq (F.irr q)
    have c1 : F.E (F.n z q) q := by by_contra m; exact nq (Side.firm_of gz ⟨q, n, qz, rfl⟩ zq m)
    exact sees n ((f _ c1).2 (gz _ (F.aft n)))
  exact nz (e (by by_contra m; exact nz (S z m)) cq ▸ gs.after qs k)

/-- the states around `a`: those that it sees, and those that its no leaves of them -/
def Around (F : AfterNo X) (a t : X) : Prop := F.Side a t ∨ ¬ F.E a t

namespace Wide

variable {a : X} (W : F.Wide a) {t u : X} (h : F.Around a t)
include W h

theorem firm_around : F.Firm t := h.elim (fun s => s.firm W.1) W.firm

/-- the states around `a` see no others -/
theorem out (tu : ¬ F.E t u) : F.Around a u := by
  by_cases au : F.E a u
  · have ua := mutual_of W.1 (fun _ => W.firm) au
    refine Or.inl ?_
    rcases h with s | h
    · exact s.mem W.1 ua tu
    · have e : t ≠ a := fun e => tu (e ▸ au)
      exact Side.mem W.1 ⟨t, e, fun k => h (W.1 _ k), rfl⟩ ua fun k => tu ((F.law e ua).2 k)
  · exact Or.inr au

/-- **Around `a` exclusion is mutual.** -/
theorem «mutual» (k : F.E t u) : F.E u t := mutual_of (W.firm_around h) (fun _ m => W.firm_around (W.out h m)) k

/-- the states around `a` are seen by no others -/
theorem into (ut : ¬ F.E u t) : F.Around a u := W.out h fun k => ut (W.mutual h k)

/-- each of them excludes another of them -/
theorem other : ∃ u, F.Around a u ∧ F.E t u ∧ F.E u t := by
  rcases h with s | h
  · exact ⟨a, Or.inr (F.irr a), s.excl, W.1 _ s.excl⟩
  · by_cases e : a = t
    · obtain ⟨g, b, _, sb, _⟩ := W
      exact ⟨b, Or.inl sb, e ▸ g _ sb.excl, e ▸ sb.excl⟩
    · exact ⟨F.n t a, Or.inr (sees e), W.firm h _ (F.aft e), F.aft e⟩

end Wide

/-! ### Two states that exclude each other, and what is between them -/

/-- it excludes what excludes both -/
def Btw (F : AfterNo X) (a b y : X) : Prop := ∀ z, F.E z a → F.E z b → F.E y z

theorem Btw.no {a b y : X} (ab : F.E a b) (B : F.Btw a b y) (ya : y ≠ a) : F.n a y = b := by
  by_contra ne
  have z2 := (F.law ne ab).1 (F.aft ya)
  exact sees ne ((F.law ya z2).1 (B _ z2 (F.aft ne)))

/-- if a third state is between `a` and `b`, then both are firm -/
theorem Btw.firm {a b y : X} (ab : F.E a b) (B : F.Btw a b y) (ya : y ≠ a) (yb : y ≠ b) :
    F.Firm a ∧ F.Firm b ∧ F.Side a b ∧ F.Side b a := by
  have e := B.no ab ya
  have e' : F.n b y = a := by have := F.back ya (e ▸ ab) (e ▸ yb); rwa [e] at this
  have ba : F.E b a := e ▸ F.aft ya
  have sb : F.Side a b := ⟨y, ya, fun k => yb (by rw [← e, F.fix k]), e⟩
  have ga : F.Firm a := by
    intro g h
    by_contra k
    obtain ⟨z, za, az, f, _⟩ := F.one_way h k
    have zb := (f b ba).1 ab
    have := (F.law yb zb).1 (B _ za zb)
    rw [e'] at this
    exact az this
  exact ⟨ga, sb.firm ga, sb, y, yb, fun k => ya (by rw [← e', F.fix k]), e'⟩

/-- with a third direction `a` is wide -/
theorem Side.wide {a b p : X} (ga : F.Firm a) (s : F.Side a b) (pb : F.E p b) (pa : p ≠ a) (h : ¬ F.E p a) : F.Wide a :=
  ⟨ga, b, F.n a p, s, ⟨p, pa, h, rfl⟩, (F.law pa s.excl).1 pb⟩

end AfterNo

end ChainLaw
