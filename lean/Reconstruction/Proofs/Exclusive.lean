import Reconstruction.Proofs.Ranking

/-!
# Three states that exclude one another

Premise (2) speaks of some states `a`, `b` and `c`, and does not say that they exclude one another.  But they can be taken so:
`Premise1.exclusive`.  If round trips exchange, then every state between `a` and `c` excludes `b`, also `a` itself.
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

/-- on every line there is a state that excludes a given state -/
theorem exists_on_line {a b : X} (ab : a ≠ b) (x : X) : ∃ y ∈ E.Line a b, E.perp y x := by
  by_cases hx : x ∈ E.Line a b
  · obtain ⟨p, hp, ne⟩ : ∃ p ∈ E.Line a b, p ≠ x := by
      by_cases e : a = x
      · exact ⟨b, right_mem a b, fun k => ab (e.trans k.symm)⟩
      · exact ⟨a, left_mem a b, e⟩
    obtain ⟨y, hy⟩ := ex ne
    exact ⟨y, line_sub hp hx hy.mem, hy.1⟩
  · obtain ⟨a', ha'⟩ := ex ab
    have mV : E.Line a' b ⊆ E.Line a b := line_sub ha'.mem (right_mem a b)
    by_cases xb : E.perp x b
    · exact ⟨b, right_mem a b, E.symm xb⟩
    by_cases xa : E.perp x a'
    · exact ⟨a', ha'.mem, E.symm xa⟩
    have x1 : x ≠ a' := fun e => hx (by rw [e]; exact ha'.mem)
    obtain ⟨x₁, h₁⟩ := ex x1
    have x2 : x₁ ≠ b := fun e => hx (mV (by have := h₁.start_mem; rwa [e] at this))
    obtain ⟨w, hw⟩ := ex x2
    have wa : E.perp w a' := (hw.2.2 a' ha'.1).2 h₁.1
    have off : ∀ t, E.perp t a' → E.perp t b → (E.perp x t ↔ E.perp w t) := fun t ta tb =>
      (h₁.2.2 t ta).symm.trans (hw.2.2 t tb).symm
    have x3 : x ≠ w := fun e => xb (by rw [e]; exact hw.1)
    obtain ⟨v, hv⟩ := ex x3
    have near : ∀ t, E.perp t a' → E.perp t b → E.perp t w → E.perp v t := fun t ta tb tw =>
      (hv.2.2 t tw).2 ((off t ta tb).2 (E.symm tw))
    have hvV : v ∈ E.Line a' b := by
      intro t ta tb
      by_cases tw : t = w
      · rw [tw]; exact E.symm hv.1
      · obtain ⟨t', ht'⟩ := ex tw
        have k := near t' ((ht'.2.2 a' (E.symm wa)).2 ta) ((ht'.2.2 b (E.symm hw.1)).2 tb) ht'.1
        exact E.symm (ht'.start_mem v hv.1 k)
    obtain ⟨p, hp, ne⟩ : ∃ p ∈ E.Line a' b, p ≠ v := by
      by_cases e : a' = v
      · exact ⟨b, right_mem a' b, fun k => E.irrefl b (by have := ha'.1; rwa [e, ← k] at this)⟩
      · exact ⟨a', left_mem a' b, e⟩
    obtain ⟨y, hy⟩ := ex ne
    have yV : y ∈ E.Line a' b := line_sub hp hvV hy.mem
    have yw : E.perp y w := E.symm (yV w wa hw.1)
    exact ⟨y, mV yV, E.symm ((hv.2.2 y yw).1 (E.symm hy.1))⟩

theorem link_step {x y z : X} (h : ∃ w, ¬ E.perp w x ∧ ¬ E.perp w y) (yz : ¬ E.perp y z) : ∃ w, ¬ E.perp w x ∧ ¬ E.perp w z := by
  obtain ⟨w, wx, wy⟩ := h
  by_cases wz : E.perp w z
  swap; · exact ⟨w, wx, wz⟩
  by_cases yx : E.perp y x
  swap; · exact ⟨y, yx, yz⟩
  have ne : w ≠ y := fun e => wx (by rw [e]; exact yx)
  obtain ⟨u, hu⟩ := ex ne
  refine ⟨u, fun k => wx ((hu.2.2 x (E.symm yx)).1 k), fun k => yz (E.symm ?_)⟩
  have uw : u ≠ w := fun e => wy (by rw [← e]; exact hu.1)
  exact line_exchange ex hu.mem uw (Ne.symm ne) (E.symm wz) (E.symm k)

/-- for any two states there is one that excludes neither, if there are sequences between all states -/
theorem link (conn : ∀ x y : X, Nonempty (E.Seq x y)) (x z : X) : ∃ w, ¬ E.perp w x ∧ ¬ E.perp w z := by
  obtain ⟨S⟩ := conn x z
  induction S with
  | nil x => exact ⟨x, E.irrefl x, E.irrefl x⟩
  | cons x ne h S ih =>
    obtain ⟨w, h1, h2⟩ := ih
    obtain ⟨u, k1, k2⟩ := link_step ex ⟨w, h2, h1⟩ fun k => h (E.symm k)
    exact ⟨u, k2, k1⟩

/-- a third state on the line of two that exclude each other -/
theorem third_on_line (conn : ∀ x y : X, Nonempty (E.Seq x y)) {a b : X} (ab : E.perp a b) :
    ∃ v ∈ E.Line a b, ¬ E.perp v a ∧ ¬ E.perp v b := by
  have ne : a ≠ b := fun e => E.irrefl a (by rw [← e] at ab; exact ab)
  obtain ⟨w, wa, wb⟩ := link ex conn a b
  obtain ⟨y, hy, yw⟩ := exists_on_line ex ne w
  refine ⟨y, hy, fun k => ?_, fun k => ?_⟩
  · have := line_unique ex hy (right_mem a b) (left_mem a b) k (E.symm ab)
    exact wb (E.symm (by rw [this] at yw; exact yw))
  · have := line_unique ex hy (left_mem a b) (right_mem a b) k ab
    exact wa (E.symm (by rw [this] at yw; exact yw))

end Excl

namespace Plausibility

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

variable (ad : R.AddsUp)
include ad

/-- if round trips from `a` over `b` can be exchanged in a state that is not between `a` and `b` and does not exclude `a`, then this
    state excludes `b` -/
theorem excludes_of_exchange {a b x : R.State} (ab : a ≠ b) (hx : x ∉ H.excl.Line a b) (xa : ¬ Excludes ans x a)
    (h : ∀ L₁ L₂, Excursion ans a b L₁ → Excursion ans a b L₂ → ∃ s, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s) :
    Excludes ans x b := by
  by_contra xb
  have lm := H.excl.left_mem a b
  have rm := H.excl.right_mem a b
  obtain ⟨a', ha'⟩ := H.ex ab
  -- two excursions
  have E0 : Excursion ans a b [R.no (ans b)] := ⟨[], by simp, rfl, H.no_possible ab⟩
  have E1 : ∀ y ∈ H.excl.Line a b, a ≠ y → y ≠ a' → Excursion ans a b [R.no (ans y), R.no (ans b)] := by
    intro y hy ay ya
    refine ⟨[y], by simpa using H.between_iff.2 hy, rfl, ?_⟩
    obtain ⟨y', hy'⟩ := H.ex ay
    have l := H.leads_of_leaves ay hy'
    have : y' ≠ b := by
      rintro rfl
      exact ya (Excl.line_unique H.ex hy ha'.mem rm (H.symm hy'.1) ha'.1)
    exact (H.after_possible l).1 (H.no_possible this)
  have xb' : x ≠ b := fun e => hx (by rw [e]; exact rm)
  obtain ⟨x₁, hx₁⟩ := H.ex xb'
  have l₁ := H.leads_of_leaves xb' hx₁
  by_cases xa' : Excludes ans x a'
  · -- the component of `x` between `a` and `b` is `b`
    have aa : a ≠ a' := fun e => xa (by rw [e]; exact xa')
    obtain ⟨y, hy⟩ := H.ex (Ne.symm ab)
    have yV : y ∈ H.excl.Line a b := Excl.line_sub rm lm hy.mem
    have ya : a ≠ y := fun e => H.excl.irrefl a (by have := hy.1; rwa [← e] at this)
    have ya' : y ≠ a' := by
      rintro rfl
      exact H.excl.irrefl y (yV y hy.1 ha'.1)
    obtain ⟨s, s1, s2⟩ := h _ _ E0 (E1 y yV ya ya')
    have x1a : H.excl.perp x₁ a' := (hx₁.2.2 a' ha'.1).2 xa'
    have x1V : ∀ z ∈ H.excl.Line a b, H.excl.perp x₁ z := fun z hz =>
      Excl.sub_line H.ex ha'.mem rm (fun e => H.excl.irrefl b (by have := ha'.1; rwa [e] at this)) hz x₁ x1a hx₁.1
    have l₂ : Leads x₁ [R.no (ans y), R.no (ans b)] x₁ := (H.leads_no (x1V y yV)).app (H.leads_no hx₁.1)
    have e : s = x₁ := ((l₁.app l₂).eq s1).symm
    subst e
    have xy : x ≠ y := fun e => hx (by rw [e]; exact yV)
    obtain ⟨x₃, hx₃⟩ := H.ex xy
    have l₃ := H.leads_of_leaves xy hx₃
    have l₄ : Leads x₃ [R.no (ans b), R.no (ans b)] s := H.cancel (v := [R.no (ans y)]) s2 l₃
    have x3b : x₃ ≠ b := by
      rintro rfl
      exact H.no_of_certain (H.self x₃) (State.Possible.left (u := [R.no (ans x₃)]) l₄.1)
    obtain ⟨x₄, hx₄⟩ := H.ex x3b
    have l₅ := H.leads_of_leaves x3b hx₄
    have e : x₄ = s := (H.leads_no hx₄.1).eq (H.cancel (v := [R.no (ans b)]) l₄ l₅)
    subst e
    have x3a : H.excl.perp x₃ a' := (hx₄.2.2 a' ha'.1).1 x1a
    have x3 : H.excl.perp x₃ a := Excl.sub_line H.ex ha'.mem yV (Ne.symm ya') lm x₃ x3a hx₃.1
    exact xa ((hx₃.2.2 a (H.symm hy.1)).1 x3)
  · -- a state between `a` and `b` that `x` excludes
    obtain ⟨y, yV, yx⟩ := Excl.exists_on_line H.ex ab x
    have yb : y ≠ b := fun e => xb (H.symm (by rw [e] at yx; exact yx))
    have ya : a ≠ y := fun e => xa (H.symm (by rw [← e] at yx; exact yx))
    have ya' : y ≠ a' := fun e => xa' (H.symm (by rw [e] at yx; exact yx))
    obtain ⟨s, s1, s2⟩ := h _ _ E0 (E1 y yV ya ya')
    have l₂ : Leads x ([R.no (ans y), R.no (ans b)] ++ [R.no (ans b)]) x₁ :=
      ((H.leads_no (H.symm yx)).app l₁).app (H.leads_no hx₁.1)
    have e : s = x₁ := (l₂.eq s2).symm
    subst e
    have l₃ : Leads s [R.no (ans y), R.no (ans b)] s := H.cancel s1 l₁
    obtain ⟨z, za, zb, zx⟩ : ∃ z, H.excl.perp z a ∧ H.excl.perp z b ∧ ¬ H.excl.perp z x := by
      by_contra k; push Not at k; exact hx k
    have sz : s.Possible [ans z] := by
      by_contra k
      exact zx (H.symm ((hx₁.2.2 z zb).1 k))
    have zy : Excludes ans z y := yV z za zb
    have c1 := (H.chain_at (H.certain_no_iff.2 zb) s [R.no (ans y)]).1
    have c2 := (H.chain_at (H.certain_no_iff.2 zy) s []).1
    have free : s.1 [R.no (ans y), R.no (ans b)] [] := by
      by_contra k
      exact H.detour_gt ad l₃ k sz (s.trans c1 c2)
    have sy : H.excl.perp s y := H.certain_no_iff.1 (s.trans (s.cost [R.no (ans y)] [R.no (ans b)]) free)
    have sa : H.excl.perp s a' := Excl.sub_line H.ex rm yV (Ne.symm yb) ha'.mem s hx₁.1 sy
    exact xa' ((hx₁.2.2 a' ha'.1).1 sa)

omit ad in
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

/-- **The three states of Premise (2) can be taken so that they exclude one another.** -/
theorem exclusive (two : R.Premise2 ans) : ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
    OrderMatters ans a b c ∧ RoundTripsExchange ans a b c := by
  obtain ⟨a, b, c, om, rt⟩ := two
  obtain ⟨y, z, hy, hz, E1, E2, x, s, t, hx, ls, lt, st⟩ := id om
  have hy' := H.between_iff.1 hy
  have hz' := H.between_iff.1 hz
  have ab : a ≠ b := by
    rintro rfl
    have := Excl.line_self H.ex hy'
    subst this
    obtain ⟨-, -, -, k⟩ := E1
    exact H.no_of_certain (H.self y) (State.Possible.left (u := noes ans [z] y) k)
  -- `c` is not between `a` and `b`
  have hc : c ∉ H.excl.Line a b := by
    intro hc
    have hx' : x ∈ H.excl.Line a b := Excl.line_sub (Excl.left_mem a b) hc (H.between_iff.1 hx)
    have rm := H.excl.right_mem a b
    have k1 : ∀ {u v w : R.State}, u ∈ H.excl.Line a b → v ∈ H.excl.Line a b → Leads x (noes ans [u, v] b) w →
        w ∈ H.excl.Line a b ∧ H.excl.perp w b := fun {u v w} hu hv l => by
      refine ⟨H.stays_on_line [u, v, b] (by simp [hu, hv, rm]) hx' l, ?_⟩
      have l' : Leads x ([R.no (ans u), R.no (ans v)] ++ [R.no (ans b)]) w := l
      have m := x.leads_after _ (State.Possible.left l'.1)
      exact H.certain_no_iff.1 (H.certain_after (H.cancel l' m))
    obtain ⟨h1, h2⟩ := k1 hy' hz' ls
    obtain ⟨h3, h4⟩ := k1 hz' hy' lt
    exact st (Excl.line_unique H.ex h1 h3 rm h2 h4)
  have ac : a ≠ c := fun e => hc (by rw [← e]; exact Excl.left_mem a b)
  -- the line of `a` and `c` meets the line of `a` and `b` in `a` alone
  have off : ∀ v ∈ H.excl.Line a c, v ≠ a → v ∉ H.excl.Line a b := fun v hv va k =>
    hc (Excl.line_sub (Excl.left_mem a b) k (Excl.sub_line H.ex (Excl.left_mem a c) hv (Ne.symm va) (Excl.right_mem a c)))
  -- a state `c'` on the line that excludes `a`, and two that do not
  obtain ⟨c', hc'⟩ := H.ex (Ne.symm ac)
  have c'V : c' ∈ H.excl.Line a c := Excl.line_sub (Excl.right_mem a c) (Excl.left_mem a c) hc'.mem
  obtain ⟨v, hv, va, vc⟩ := Excl.third_on_line H.ex H.exists_seq (H.excl.symm hc'.1)
  have vV : v ∈ H.excl.Line a c := Excl.line_sub (Excl.left_mem a c) c'V hv
  have v1 : v ≠ a := fun e => vc (by rw [e]; exact H.excl.symm hc'.1)
  obtain ⟨v', hv'⟩ := H.ex (Ne.symm v1)
  have v'V : v' ∈ H.excl.Line a c := Excl.line_sub (Excl.left_mem a c) vV hv'.mem
  have v2 : v' ≠ a := fun e => va (H.excl.symm (by have := hv'.1; rwa [e] at this))
  have v3 : ¬ H.excl.perp v' a := fun k => by
    have := Excl.line_unique H.ex v'V c'V (Excl.left_mem a c) k hc'.1
    exact vc (H.excl.symm (by have := hv'.1; rwa [‹v' = c'›] at this))
  have key : ∀ w ∈ H.excl.Line a c, w ≠ a → ¬ H.excl.perp w a → H.excl.perp w b := fun w hw wa nw =>
    H.excludes_of_exchange ad ab (off w hw wa) nw fun L₁ L₂ h1 h2 => rt L₁ L₂ h1 h2 w (H.between_iff.2 hw)
  have k1 := key v vV v1 va
  have k2 := key v' v'V v2 v3
  have all : ∀ w ∈ H.excl.Line a c, H.excl.perp w b := fun w hw => H.excl.symm
    (Excl.sub_line H.ex vV v'V (fun e => H.excl.irrefl v (by have := hv'.1; rwa [← e] at this)) hw b (H.excl.symm k1) (H.excl.symm k2))
  have same : ∀ w, Between ans a c w ↔ Between ans a c' w := fun w => by
    rw [H.between_iff, H.between_iff]
    exact ⟨fun h => Excl.sub_line H.ex (Excl.left_mem a c) c'V
      (fun e => H.excl.irrefl a (by have := hc'.1; rwa [← e] at this)) h, fun h => Excl.line_sub (Excl.left_mem a c) c'V h⟩
  refine ⟨a, b, c', all a (Excl.left_mem a c), H.symm hc'.1, H.symm (all c' c'V), ?_, ?_⟩
  · exact ⟨y, z, hy, hz, E1, E2, x, s, t, (same x).1 hx, ls, lt, st⟩
  · exact fun L₁ L₂ h1 h2 w hw => rt L₁ L₂ h1 h2 w ((same w).2 hw)

end Premise1

end Plausibility

end ChainLaw
