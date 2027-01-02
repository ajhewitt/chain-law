import Reconstruction.Further
import Reconstruction.Proofs.Ranking

/-!
# Round trips lead back

If `a` excludes `b`, then noes to states of the line of `a` and `b`, and then to `b`, lead `a` back to `a` (`Own.returns`).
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

end Excl

namespace Plausibility

variable {A : Type*} {R : Plausibility A} [R.Ranked] {ans : R.State → A}

namespace Own

variable (H : R.Own ans)
include H

theorem cancel {x y z : R.State} {v u : List A} (h : Leads x (v ++ u) z) (l : Leads x v y) : Leads y u z :=
  ⟨(H.after_possible l).2 h.1, fun s s' => (h.2 s s').trans (by rw [List.append_assoc, List.append_assoc]; exact (l.2 (u ++ s) (u ++ s')).symm)⟩

theorem between_iff {a b y : R.State} : Between ans a b y ↔ y ≠ a ∧ y ≠ b ∧ y ∈ H.excl.Line a b :=
  and_congr_right fun _ => and_congr_right fun _ =>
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

/-- after a no it is certain -/
theorem no_certain {x s b : R.State} {v : List A} (l : Leads x (v ++ [R.no (ans b)]) s) : s.Certain (R.no (ans b)) :=
  H.certain_after (H.cancel l (x.leads_after v (State.Possible.left l.1)))

/-- **Noes to states of the line of `a` and `b`, and then to `b`, lead back to `a`** if they are possible there and `a` excludes `b`. -/
theorem returns {a b : R.State} (ab : Excludes ans a b) {ys : List R.State} (hy : ∀ y ∈ ys, y ∈ H.excl.Line a b)
    (p : a.Possible (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)])) : Leads a (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) a := by
  obtain ⟨s, l⟩ : ∃ s, Leads a (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) s := ⟨_, a.leads_after _ p⟩
  have lm := H.excl.left_mem a b
  have rm := H.excl.right_mem a b
  have on := H.stays_on_line (ys ++ [b]) (fun y h => by
    rcases List.mem_append.1 h with h | h
    · exact hy y h
    · rw [List.mem_singleton.1 h]; exact rm) lm (by simpa using l)
  rwa [Excl.line_unique H.ex on lm rm (H.certain_no_iff.1 (H.no_certain (v := ys.map fun y => R.no (ans y)) l)) ab] at l

end Own

end Plausibility

end ChainLaw
