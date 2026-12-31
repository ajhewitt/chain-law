import Reconstruction.Limits
import Reconstruction.Proofs.Ranking

/-!
# Three states that exclude one another

They come out of Premise (2): `Premise1.exclusive`.  If one round trip whose order matters in a state can be exchanged there with every
other, then this state excludes `b`.  Once a further answer makes no sequence more plausible (`Premise1.cost`), it is no longer needed
that the trips lead back to `a`.  So here only the rest of Premise (2) is assumed: `OpenTrips`.
-/

set_option autoImplicit false

namespace ChainLaw

namespace Excl

variable {X : Type*} {E : Excl X}

theorem left_mem (a b : X) : a ∈ E.Line a b := fun _ h _ => h
theorem right_mem (a b : X) : b ∈ E.Line a b := fun _ _ h => h

theorem line_comm (a b : X) : E.Line a b = E.Line b a :=
  Set.ext fun _ => ⟨fun h t h1 h2 => h t h2 h1, fun h t h1 h2 => h t h2 h1⟩

theorem line_sub {a b u v : X} (hu : u ∈ E.Line a b) (hv : v ∈ E.Line a b) : E.Line u v ⊆ E.Line a b :=
  fun _ hz t h1 h2 => hz t (hu t h1 h2) (hv t h1 h2)

theorem Leaves.start_mem {a b c : X} (h : E.Leaves a b c) : a ∈ E.Line b c :=
  fun t tb tc => E.symm ((h.2.2 t tb).1 (E.symm tc))

theorem Leaves.mem {a b c : X} (h : E.Leaves a b c) : c ∈ E.Line a b :=
  fun t ta tb => E.symm ((h.2.2 t tb).2 (E.symm ta))

variable (ex : ∀ {x z : X}, x ≠ z → ∃ w, E.Leaves x z w)
include ex

theorem line_self {a z : X} (h : z ∈ E.Line a a) : z = a := by
  by_contra ne
  obtain ⟨w, h1, h2, -⟩ := ex ne
  exact h2 (E.symm (h w h1 h1))

private theorem left_of {a b u v : X} (hu : u ∈ E.Line a b) (hv : v ∈ E.Line a b) (ne : u ≠ v) (ab : b ≠ a) : a ∈ E.Line u v := by
  intro t tu tv
  by_cases ua : u = a
  · rw [← ua]; exact tu
  · have hb : E.Line a b ⊆ E.Line a u := line_sub (left_mem a u) fun t ta tu => line_exchange ex hu ua ab ta tu
    have hv' : v ∈ E.Line u a := by rw [line_comm]; exact hb hv
    exact line_exchange ex hv' (Ne.symm ne) (Ne.symm ua) tu tv

/-- any two states of a line span it -/
theorem sub_line {a b u v : X} (hu : u ∈ E.Line a b) (hv : v ∈ E.Line a b) (ne : u ≠ v) : E.Line a b ⊆ E.Line u v := by
  have ab : b ≠ a := by
    rintro rfl; exact ne ((line_self ex hu).trans (line_self ex hv).symm)
  refine line_sub (left_of ex hu hv ne ab) ?_
  rw [line_comm] at hu hv
  exact left_of ex hu hv ne (Ne.symm ab)

/-- on a line, only one state excludes a given state of it -/
theorem line_unique {a b y z t : X} (hy : y ∈ E.Line a b) (hz : z ∈ E.Line a b) (ht : t ∈ E.Line a b) (yt : E.perp y t)
    (zt : E.perp z t) : y = z := by
  by_contra ne
  exact E.irrefl t (sub_line ex hy hz ne ht t (E.symm yt) (E.symm zt))

/-- Let `x` and `x₁` be two states outside the line of `a` and `b`, and `p` a state of this line that is between them.  The no to
    another state `y` of the line leads them to states outside the line, and between these is the state `q` that excludes `y`. -/
theorem apart {a b p x x₁ y u u₁ q : X} (hp : p ∈ E.Line a b) (hy : y ∈ E.Line a b) (hq : q ∈ E.Line a b)
    (px : p ∈ E.Line x x₁) (xV : x ∉ E.Line a b) (x₁V : x₁ ∉ E.Line a b) (yp : y ≠ p) (h : E.Leaves x y u) (h₁ : E.Leaves x₁ y u₁)
    (qy : E.perp q y) : u ∉ E.Line a b ∧ u₁ ∉ E.Line a b ∧ q ∈ E.Line u u₁ := by
  have out : ∀ {x u : X}, x ∉ E.Line a b → E.Leaves x y u → u ∉ E.Line a b := fun xV h k => xV (line_sub hy k h.start_mem)
  refine ⟨out xV h, out x₁V h₁, ?_⟩
  have near : ∀ t, E.perp t y → E.perp t u → E.perp t u₁ → E.perp t q := fun t ty tu tu₁ =>
    sub_line ex hy hp yp hq t ty (px t (h.start_mem t ty tu) (h₁.start_mem t ty tu₁))
  intro t tu tu₁
  by_cases ty : t = y
  · rw [ty]; exact E.symm qy
  · obtain ⟨t', ht⟩ := ex ty
    exact (ht.2.2 q qy).1 (near t' ht.1 ((ht.2.2 u h.1).2 tu) ((ht.2.2 u₁ h₁.1).2 tu₁))

end Excl

namespace Plausibility

open Reconstruction (OpenTrips)

variable {A : Type*} {R : Plausibility A} [R.Ranked] {ans : R.State → A}

namespace Premise1

variable (H : R.Premise1 ans)
include H

theorem cancel {x y z : R.State} {v u : List A} (h : Leads x (v ++ u) z) (l : Leads x v y) : Leads y u z :=
  ⟨(H.after_possible l).2 h.1, fun s s' => (h.2 s s').trans (by rw [List.append_assoc, List.append_assoc]; exact (l.2 (u ++ s) (u ++ s')).symm)⟩

/-- the no to a state that is excluded changes nothing -/
theorem leads_no {x b : R.State} (h : Excludes ans x b) : Leads x [R.no (ans b)] x := H.leads_of_certain (H.certain_no_iff.2 h)

theorem between_iff {a b y : R.State} : Between ans a b y ↔ y ∈ H.excl.Line a b :=
  ⟨fun h t ta tb => H.symm (h t ta tb), fun h t ta tb => H.symm (h t ta tb)⟩

/-- noes to states of a line do not leave the line -/
theorem stays_on_line {a b : R.State} (L : List R.State) (hL : ∀ y ∈ L, y ∈ H.excl.Line a b) {x s : R.State}
    (hx : x ∈ H.excl.Line a b) (l : Leads x (L.map fun y => R.no (ans y)) s) : s ∈ H.excl.Line a b := by
  induction L generalizing x with
  | nil => rw [l.eq (.nil x)]; exact hx
  | cons y L ih =>
    have l' : Leads x ([R.no (ans y)] ++ L.map fun y => R.no (ans y)) s := l
    have ne : x ≠ y := by
      rintro rfl
      exact H.no_of_certain (H.self x) (State.Possible.left l'.1)
    obtain ⟨x', hx'⟩ := H.ex ne
    have l₁ := H.leads_of_leaves ne hx'
    exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) (Excl.line_sub hx (hL y List.mem_cons_self) hx'.mem) (H.cancel l' l₁)

/-- one no of a sequence of noes -/
theorem no_step {x s y : R.State} {v : List A} (l : Leads x (R.no (ans y) :: v) s) :
    ∃ x', x ≠ y ∧ H.excl.Leaves x y x' ∧ Leads x' v s := by
  have ne : x ≠ y := by
    rintro rfl; exact H.no_of_certain (H.self x) (State.Possible.left (u := v) l.1)
  obtain ⟨x', hx'⟩ := H.ex ne
  exact ⟨x', ne, hx', H.cancel (v := [R.no (ans y)]) l (H.leads_of_leaves ne hx')⟩

/-- after a no it is certain, and put again it changes nothing -/
theorem no_certain {x s b : R.State} {v : List A} (l : Leads x (v ++ [R.no (ans b)]) s) : s.Certain (R.no (ans b)) :=
  H.certain_after (H.cancel l (x.leads_after v (State.Possible.left l.1)))

theorem no_again {x s b : R.State} {v : List A} (l : Leads x (v ++ [R.no (ans b)]) s) : Leads s [R.no (ans b)] s :=
  H.leads_of_certain (H.no_certain l)

/-- a no put twice in a row counts once -/
theorem skip {x s b : R.State} (v u : List A) (l : Leads x (v ++ ([R.no (ans b), R.no (ans b)] ++ u)) s) :
    Leads x (v ++ ([R.no (ans b)] ++ u)) s := by
  have l' : Leads x ((v ++ [R.no (ans b)]) ++ ([R.no (ans b)] ++ u)) s := by simpa using l
  have m := x.leads_after _ (State.Possible.left l'.1)
  simpa using m.app (H.cancel (v := [R.no (ans b)]) (H.cancel l' m) (H.no_again (v := v) m))

/-- **Noes to states between `a` and `b`, and then to `b`, lead back to `a`** if they are possible there and `a` excludes `b`. -/
theorem returns {a b : R.State} (ab : Excludes ans a b) {ys : List R.State} (hy : ∀ y ∈ ys, Between ans a b y)
    (p : a.Possible (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)])) : Leads a (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) a := by
  obtain ⟨s, l⟩ : ∃ s, Leads a (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) s := ⟨_, a.leads_after _ p⟩
  have lm := H.excl.left_mem a b
  have rm := H.excl.right_mem a b
  have on := H.stays_on_line (ys ++ [b]) (fun y h => by
    rcases List.mem_append.1 h with h | h
    · exact H.between_iff.1 (hy y h)
    · rw [List.mem_singleton.1 h]; exact rm) lm (by simpa using l)
  rwa [Excl.line_unique H.ex on lm rm (H.certain_no_iff.1 (H.no_certain (v := ys.map fun y => R.no (ans y)) l)) ab] at l

/-- Premise (2) without the return follows from Premise (2). -/
theorem openTrips (two : R.Premise2 ans) : OpenTrips ans := by
  obtain ⟨a, b, x, y, z, ⟨⟨hy, hz, l1⟩, ⟨-, -, l2⟩, m⟩, ex⟩ := two
  have ab : Excludes ans a b := H.certain_no_iff.1 (H.no_certain (v := [R.no (ans y), R.no (ans z)]) l1)
  exact ⟨a, b, x, y, z, ⟨⟨hy, hz, l1.1⟩, ⟨hz, hy, l2.1⟩, m⟩, fun u v ⟨hu, hv, p⟩ =>
    ex u v ⟨hu, hv, H.returns ab (ys := [u, v]) (by simp [hu, hv]) p⟩⟩

/-- Noes to states of a line that are possible in a state `p` of it lead two states outside the line, with `p` between them, to
    different states. -/
theorem apart {a b : R.State} (L : List R.State) (hL : ∀ y ∈ L, y ∈ H.excl.Line a b) : ∀ {p x x₁ r s s₁ : R.State},
    p ∈ H.excl.Line a b → p ∈ H.excl.Line x x₁ → x ∉ H.excl.Line a b → x₁ ∉ H.excl.Line a b →
    Leads p (L.map fun y => R.no (ans y)) r → Leads x (L.map fun y => R.no (ans y)) s →
    Leads x₁ (L.map fun y => R.no (ans y)) s₁ → s ≠ s₁ := by
  induction L with
  | nil =>
    intro p x x₁ r s s₁ hp px xV _ _ l l₁ e
    have e1 : x = x₁ := by rw [(Leads.nil x).eq l, (Leads.nil x₁).eq l₁, e]
    subst e1
    exact xV (by rw [← Excl.line_self H.ex px]; exact hp)
  | cons y L ih =>
    intro p x x₁ r s s₁ hp px xV x₁V l l' l₁
    have hy := hL y List.mem_cons_self
    obtain ⟨p', np, hp', k⟩ := H.no_step l
    obtain ⟨u, -, hu, k'⟩ := H.no_step l'
    obtain ⟨u₁, -, hu₁, k₁⟩ := H.no_step l₁
    have p'V := Excl.line_sub hp hy hp'.mem
    obtain ⟨h2, h3, h4⟩ := Excl.apart H.ex hp hy p'V px xV x₁V (Ne.symm np) hu hu₁ hp'.1
    exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) p'V h4 h2 h3 k k' k₁

/-- If one trip can be exchanged with every other in a state that is not between `a` and `b`, then this state excludes `b`.  Two of the
    others are enough: `z' b' b'` if `y` is `b`, and else `b' b' b'`. -/
theorem excludes_of_one {a b y z x : R.State} (hy : y ∈ H.excl.Line a b) (hz : z ∈ H.excl.Line a b)
    (xV : x ∉ H.excl.Line a b) (ab : a ≠ b) (E1 : a.Possible (trip ans y z b)) (E2 : a.Possible (trip ans z y b))
    (ne : ¬ (y = b ∧ z = b)) (h : ∀ u v, u ∈ H.excl.Line a b → v ∈ H.excl.Line a b → a.Possible (trip ans u v b) →
      ∃ s, Leads x (trip ans y z b ++ trip ans u v b) s ∧ Leads x (trip ans u v b ++ trip ans y z b) s) : Excludes ans x b := by
  by_contra xb
  have lm := H.excl.left_mem a b
  have rm := H.excl.right_mem a b
  have xb' : x ≠ b := fun e => xV (by rw [e]; exact rm)
  obtain ⟨x₁, hx₁⟩ := H.ex xb'
  have l₁ := H.leads_of_leaves xb' hx₁
  have x₁V : x₁ ∉ H.excl.Line a b := fun k => xV (Excl.line_sub rm k hx₁.start_mem)
  have bx : b ∈ H.excl.Line x x₁ := Excl.sub_line H.ex (Excl.left_mem x b) hx₁.mem
    (fun e => xb (by have := hx₁.1; rwa [← e] at this)) (Excl.right_mem x b)
  -- noes that are possible in `b` do not lead `x` and `x₁` to the same state
  have key : ∀ (L : List R.State), (∀ y ∈ L, y ∈ H.excl.Line a b) → ∀ {r s : R.State},
      Leads b (L.map fun y => R.no (ans y)) r → Leads x (L.map fun y => R.no (ans y)) s →
      Leads x₁ (L.map fun y => R.no (ans y)) s → False := fun L hL _ _ l l' l'' => H.apart L hL rm bx xV x₁V l l' l'' rfl
  have e := a.leads_after _ E1
  by_cases yb : y = b
  · obtain rfl : b = y := yb.symm
    have zb : z ≠ b := fun k => ne ⟨rfl, k⟩
    obtain ⟨s, s1, s2⟩ := h z b hz rm E2
    have t1 : Leads x₁ ([z, b, z, b].map fun y => R.no (ans y)) s :=
      H.skip [R.no (ans z), R.no (ans b), R.no (ans z)] [] (H.cancel (v := [R.no (ans b)]) s1 l₁)
    have t2 : Leads x ([z, b, z, b].map fun y => R.no (ans y)) s :=
      H.skip [R.no (ans z)] [R.no (ans z), R.no (ans b)] (H.skip [R.no (ans z)] [R.no (ans b), R.no (ans z), R.no (ans b)] s2)
    obtain ⟨a₁, -, ha₁, k1⟩ := H.no_step e
    obtain ⟨r, -, hr, k2⟩ := H.no_step k1
    obtain ⟨a₂, nb, ha₂, -⟩ := H.no_step k2
    have a₁V := Excl.line_sub lm rm ha₁.mem
    have rV := Excl.line_sub a₁V hz hr.mem
    have e1 : a₂ = a₁ := Excl.line_unique H.ex (Excl.line_sub rV rm ha₂.mem) a₁V rm ha₂.1 ha₁.1
    obtain ⟨r', hr'⟩ := H.ex (Ne.symm zb)
    have e2 : r' = r := Excl.line_unique H.ex (Excl.line_sub rm hz hr'.mem) rV hz hr'.1 hr.1
    have m1 : Leads b [R.no (ans z)] r := by rw [← e2]; exact H.leads_of_leaves (Ne.symm zb) hr'
    have m2 : Leads r [R.no (ans b)] a₁ := by rw [← e1]; exact H.leads_of_leaves nb ha₂
    exact key [z, b, z, b] (by simp [hz, rm]) ((m1.app m2).app k1) t2 t1
  · have d := a.leads_after _ (H.no_possible ab)
    have d2 := H.no_again (v := []) d
    obtain ⟨s, s1, s2⟩ := h b b rm rm ((d.app d2).app d2).1
    have t1 : Leads x₁ ([y, z, b].map fun y => R.no (ans y)) s := H.cancel (v := [R.no (ans b)])
      (H.skip [] [R.no (ans y), R.no (ans z), R.no (ans b)] (H.skip [] [R.no (ans b), R.no (ans y), R.no (ans z), R.no (ans b)] s2)) l₁
    have t2 : Leads x ([y, z, b].map fun y => R.no (ans y)) s :=
      H.skip [R.no (ans y), R.no (ans z)] [] (H.skip [R.no (ans y), R.no (ans z)] [R.no (ans b)]
        (H.skip [R.no (ans y), R.no (ans z)] [R.no (ans b), R.no (ans b)] s1))
    obtain ⟨q, -, hq, k1⟩ := H.no_step e
    obtain ⟨q', hq'⟩ := H.ex (Ne.symm yb)
    have e2 : q' = q := Excl.line_unique H.ex (Excl.line_sub rm hy hq'.mem) (Excl.line_sub lm hy hq.mem) hy hq'.1 hq.1
    have m1 : Leads b [R.no (ans y)] q := by rw [← e2]; exact H.leads_of_leaves (Ne.symm yb) hq'
    exact key [y, z, b] (by simp [hy, hz, rm]) (m1.app k1) t2 t1

/-- **Three states that exclude one another come out of Premise (2).**  Let `y' z' b'` and `x` be as there.  Then `b`
    excludes `x`.  Let `d` be what the no to `b` leaves of `a`, and `c` what the no to `d` leaves of `x`.  Then `d`, `b` and `c` exclude
    one another, `x` is between `d` and `c`, and `y' z' b'` can be exchanged in `x` with every trip `y' r' b'` that is possible in `d`. -/
theorem exclusive (two : OpenTrips ans) : ∃ a b c x y z : R.State, (Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c) ∧
    Between ans a c x ∧ Between ans a b y ∧ Between ans a b z ∧
    (∃ s t : R.State, Leads x (trip ans y z b) s ∧ Leads x (trip ans z y b) t ∧ s ≠ t) ∧
    ∀ r, Between ans a b r → a.Possible (trip ans y r b) →
      ∃ s : R.State, Leads x (trip ans y z b ++ trip ans y r b) s ∧ Leads x (trip ans y r b ++ trip ans y z b) s := by
  obtain ⟨a, b, x, y, z, ⟨⟨hy, hz, p1⟩, ⟨-, -, p2⟩, s, t, ls, lt, st⟩, rt⟩ := two
  have hy' := H.between_iff.1 hy
  have hz' := H.between_iff.1 hz
  have lm := H.excl.left_mem a b
  have rm := H.excl.right_mem a b
  have ab : a ≠ b := by
    rintro rfl
    have := Excl.line_self H.ex hy'
    subst this
    exact H.no_of_certain (H.self y) (State.Possible.left (u := [R.no (ans z), R.no (ans y)]) p1)
  -- a state between `a` and `b` is led to the same state by both
  have xV : x ∉ H.excl.Line a b := by
    intro hx
    have k1 : ∀ {u v w : R.State}, u ∈ H.excl.Line a b → v ∈ H.excl.Line a b → Leads x (trip ans u v b) w →
        w ∈ H.excl.Line a b ∧ H.excl.perp w b := fun {u v w} hu hv l =>
      ⟨H.stays_on_line [u, v, b] (by simp [hu, hv, rm]) hx l,
        H.certain_no_iff.1 (H.no_certain (v := [R.no (ans u), R.no (ans v)]) l)⟩
    obtain ⟨h1, h2⟩ := k1 hy' hz' ls
    obtain ⟨h3, h4⟩ := k1 hz' hy' lt
    exact st (Excl.line_unique H.ex h1 h3 rm h2 h4)
  have xb : H.excl.perp x b := H.excludes_of_one hy' hz' xV ab p1 p2 (by rintro ⟨rfl, rfl⟩; exact st (ls.eq lt))
    fun u v hu hv p => rt u v ⟨H.between_iff.2 hu, H.between_iff.2 hv, p⟩
  obtain ⟨d, hd⟩ := H.ex ab
  have dV := hd.mem
  have db : d ≠ b := fun e => H.excl.irrefl b (by have := hd.1; rwa [e] at this)
  obtain ⟨c, hc⟩ := H.ex (show x ≠ d from fun e => xV (by rw [e]; exact dV))
  have on : ∀ {w}, w ∈ H.excl.Line a b → Between ans d b w := fun hw => H.between_iff.2 (Excl.sub_line H.ex dV rm db hw)
  refine ⟨d, b, c, x, y, z, ⟨hd.1, H.symm hc.1, H.symm ((hc.2.2 b (H.symm hd.1)).2 xb)⟩, H.between_iff.2 hc.start_mem, on hy', on hz',
    ⟨s, t, ls, lt, st⟩, fun r hr p3 => rt y r ⟨hy, H.between_iff.2 (Excl.line_sub dV rm (H.between_iff.1 hr)), ?_⟩⟩
  -- after the no to `y` the trips from `a` and from `d` are the same
  obtain ⟨q, -, hq, k⟩ := H.no_step (d.leads_after _ p3)
  obtain ⟨q', ay, hq', -⟩ := H.no_step (a.leads_after _ p1)
  have e : q' = q := Excl.line_unique H.ex (Excl.line_sub lm hy' hq'.mem) (Excl.line_sub dV hy' hq.mem) hy' hq'.1 hq.1
  have l : Leads a [R.no (ans y)] q := by rw [← e]; exact H.leads_of_leaves ay hq'
  exact (l.app k).1

end Premise1

end Plausibility

end ChainLaw
