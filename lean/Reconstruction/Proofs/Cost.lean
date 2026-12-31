import Mathlib.Data.List.Induction
import Mathlib.Tactic.Tauto
import Reconstruction.Premises
import Reconstruction.Proofs.AfterNo

/-!
# A further answer makes no sequence more plausible

This is not among the premises.  The point is that what is impossible stays impossible: `Again` says only that a no right after its yes
is impossible, and nothing of what comes after the two.  There are two ways to this.

* `Rules.stays_of_after`: if `Again` did say so, "whatever follows", Premise (1) would be enough.
* `Rules.stays_of_trip`: as it is, one needs round trips.  If the order of two noes in a round trip from `a` over `b` matters, then
  exclusion is mutual around `a` or `b` (`Reconstruction/Proofs/AfterNo.lean`), and no sequence with an impossible beginning leads into
  this set of states or out of it.  So the start is in it, and there the impossible stays impossible.

`Premise1.cost` is the result.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A} {ans : R.State → A}

/-- the rules of a ranking and Premise (1) -/
structure Rules (R : Plausibility A) (ans : R.State → A) : Prop where
  ranks : R.Ranks
  one : R.Premise1 ans

/-- the state that a possible sequence leaves -/
def stateOf (p : List A) (h : R.Possible p) : R.State := ⟨fun v u => R.ge (p ++ v) (p ++ u), p, h, fun _ _ => Iff.rfl⟩

theorem exists_stateOf (x : R.State) : ∃ (p : List A) (h : R.Possible p), stateOf p h = x := by
  obtain ⟨s, w, hw, e⟩ := x
  exact ⟨w, hw, Subtype.ext (funext fun v => funext fun u => propext (e v u).symm)⟩

theorem not_possible {p : List A} : ¬ R.Possible p ↔ ∀ v, R.ge v p := by simp [Possible]

theorem rel_of_eq {p q : List A} {h : R.Possible p} {k : R.Possible q} (e : stateOf q k = stateOf p h) (v u : List A) :
    R.ge (q ++ v) (q ++ u) ↔ R.ge (p ++ v) (p ++ u) := iff_of_eq (congrArg (fun s : R.State => s.1 v u) e)

theorem stateOf_congr {p q : List A} {h : R.Possible p} {k : R.Possible q} (e : stateOf q k = stateOf p h) {B : A}
    (h' : R.Possible (p ++ [B])) (k' : R.Possible (q ++ [B])) : stateOf (q ++ [B]) k' = stateOf (p ++ [B]) h' :=
  Subtype.ext (funext fun v => funext fun u => propext (by simpa [stateOf] using rel_of_eq e ([B] ++ v) ([B] ++ u)))

theorem cert {p : List A} {h : R.Possible p} {B : A} : (stateOf p h).Certain B ↔ R.ge (p ++ [B]) p := by simp [State.Certain, stateOf]

namespace Rules

variable (H : Rules R ans)
include H

/-! ### What a possible sequence leaves -/

theorem tr {w v u : List A} (h : R.ge w v) (k : R.ge v u) : R.ge w u := H.ranks.transitive _ _ _ h k

theorem up {r s : List A} (h : R.Possible s) (g : R.ge r s) : R.Possible r := h.elim fun v hv => ⟨v, fun k => hv (H.tr k g)⟩

theorem self {p : List A} (h : R.Possible p) : R.ge (p ++ [ans (stateOf p h)]) p := cert.1 ((H.one.certain _ _).2 rfl)

theorem own {p : List A} (h : R.Possible p) : R.Possible (p ++ [ans (stateOf p h)]) := H.up h (H.self h)

/-- a state in which the question of `y` is certain is `y` -/
theorem eq_of {p : List A} {h : R.Possible p} {y : R.State} (g : R.ge (p ++ [ans y]) p) : stateOf p h = y := (H.one.certain _ _).1 (cert.2 g)

/-- after an answer the same answer is the most plausible -/
theorem rep (p : List A) (B C : A) : R.ge (p ++ [B] ++ [B]) (p ++ [B] ++ [C]) := by
  have b := H.ranks.reverse (p ++ [B]) (R.no C) (R.no B) (by simpa using H.ranks.again _ p B)
  rwa [R.no_no, R.no_no] at b

theorem cert_after {p : List A} {B : A} (k : R.Possible (p ++ [B])) : (stateOf _ k).Certain B :=
  cert.2 (H.tr (H.rep p B _) (H.self k))

/-- an answer that is certain in `x` can be put in before `x` is found -/
theorem put {x : R.State} {Q : A} (c : x.Certain Q) (w : List A) : R.ge (w ++ [Q] ++ [ans x]) (w ++ [ans x]) := by
  simpa using (H.one.chain x Q c w).1

/-- and it can be left out -/
theorem leave {x : R.State} {Q : A} (c : x.Certain Q) (w : List A) : R.ge (w ++ [ans x]) (w ++ [Q] ++ [ans x]) := by
  simpa using (H.one.chain x Q c w).2

theorem back {p : List A} (h : R.Possible p) : stateOf _ (H.own h) = stateOf p h := H.eq_of (cert.1 (H.cert_after (H.own h)))

theorem top {p : List A} (h : R.Possible p) (B : A) : R.ge (p ++ [ans (stateOf p h)]) (p ++ [B]) := by
  have := H.ranks.reverse _ _ _ ((rel_of_eq (H.back h) [R.no B] [R.no (ans (stateOf p h))]).1 (by simpa using H.ranks.again _ p _))
  rwa [R.no_no, R.no_no] at this

/-- **After a possible sequence** a further answer makes nothing more plausible. -/
theorem ext {p : List A} (h : R.Possible p) (C : A) : R.ge p (p ++ [C]) := by
  have := (rel_of_eq (H.back h) [] [ans (stateOf p h)]).1 (by simpa using H.leave ((H.one.certain _ _).2 rfl) p)
  exact H.tr (by simpa using this) (H.top h C)

/-- a certain answer changes nothing -/
theorem stay {p : List A} (h : R.Possible p) {B : A} (g : R.ge (p ++ [B]) p) : ∃ k : R.Possible (p ++ [B]), stateOf (p ++ [B]) k = stateOf p h :=
  ⟨H.up h g, H.eq_of (H.tr (H.put (cert.2 g) p) (H.top h B))⟩

theorem cert_of_no {p : List A} (h : R.Possible p) {B : A} (n : ¬ R.Possible (p ++ [B])) : R.ge (p ++ [R.no B]) p := by
  have := H.ranks.reverse _ _ _ (not_possible.1 n (p ++ [R.no (ans (stateOf p h))]))
  rw [R.no_no] at this; exact H.tr this (H.self h)

theorem no_of_cert {p : List A} (h : R.Possible p) {B : A} (g : R.ge (p ++ [B]) p) : ¬ R.Possible (p ++ [R.no B]) := by
  obtain ⟨k, e⟩ := H.stay h g
  refine not_possible.2 fun v => H.tr (H.ranks.again v p B) ?_
  exact (rel_of_eq e [B, R.no B] [R.no B]).1 (by simpa using H.ranks.again (p ++ [B] ++ [B, R.no B]) p B)

/-! ### Exclusion -/

theorem excl {p : List A} (h : R.Possible p) (y : R.State) : Excludes ans (stateOf p h) y ↔ ¬ R.Possible (p ++ [ans y]) := by
  refine ⟨fun n k => ?_, fun n ⟨u, hu⟩ => hu (not_possible.1 n _)⟩
  obtain ⟨v, hv⟩ := k
  exact hv (H.tr (H.ranks.again v p (ans y)) (by by_contra m; exact n ⟨[ans y, R.no (ans y)], m⟩))

/-- `x` excludes `y` exactly if the no to `y` is certain in `x` -/
theorem excl_cert {x y : R.State} : Excludes ans x y ↔ x.Certain (R.no (ans y)) := by
  obtain ⟨p, h, rfl⟩ := exists_stateOf x
  rw [H.excl h, cert]
  exact ⟨H.cert_of_no h, fun g => by have := H.no_of_cert h g; rwa [R.no_no] at this⟩

theorem not_self (x : R.State) : ¬ Excludes ans x x := by
  obtain ⟨p, h, rfl⟩ := exists_stateOf x
  rw [H.excl h, not_not]; exact H.own h

/-- the chain law, said of what is possible -/
theorem law {y : R.State} {Q : A} (hy : y.Certain Q) (w : List A) : R.Possible (w ++ [ans y]) ↔ R.Possible (w ++ [Q] ++ [ans y]) :=
  ⟨fun k => H.up k (H.put hy w), fun k => H.up k (H.leave hy w)⟩

theorem law2 {y : R.State} {Q : A} (hy : y.Certain Q) (w : List A) : R.Possible (w ++ [ans y]) ↔ R.Possible (w ++ [Q] ++ [Q] ++ [ans y]) :=
  (H.law hy w).trans (H.law hy _)

theorem twice {y : R.State} {Q : A} (hy : y.Certain Q) {p : List A} (k : R.Possible (p ++ [ans y])) : R.Possible (p ++ [Q] ++ [Q]) :=
  H.up ((H.law hy p).1 k) (H.rep p Q (ans y))

/-- a no to another state than the one at hand is possible -/
theorem no_possible {p : List A} (h : R.Possible p) {y : R.State} (n : stateOf p h ≠ y) : R.Possible (p ++ [R.no (ans y)]) := by
  by_contra k
  have := H.cert_of_no h k
  rw [R.no_no] at this
  exact n (H.eq_of this)

end Rules

/-! ### What a no leaves -/

open Classical in
/-- what the no to `t` leaves of the state `x` -/
noncomputable def Rules.after (H : Rules R ans) (t x : R.State) : R.State :=
  if h : x = t then x else stateOf ((exists_stateOf x).choose ++ [R.no (ans t)])
    (H.no_possible (exists_stateOf x).choose_spec.choose (by rw [(exists_stateOf x).choose_spec.choose_spec]; exact h))

namespace Rules

variable (H : Rules R ans)

theorem after_of {p : List A} (h : R.Possible p) {t : R.State} (n : stateOf p h ≠ t) (k : R.Possible (p ++ [R.no (ans t)])) :
    H.after t (stateOf p h) = stateOf _ k := by
  unfold after
  rw [dif_neg n]
  exact stateOf_congr (h := h) (k := (exists_stateOf (stateOf p h)).choose_spec.choose) (exists_stateOf (stateOf p h)).choose_spec.choose_spec k _

include H

theorem out_of {p : List A} (h : R.Possible p) {u : R.State} (k : R.Possible (p ++ [ans u])) : ¬ Excludes ans (stateOf p h) u :=
  fun e => (H.excl h u).1 e k

/-- **The states with "`x` excludes `u`"** and with what a no leaves -/
noncomputable def afterNo : AfterNo R.State where
  E := Excludes ans
  n := H.after
  irr := H.not_self
  aft := by
    intro t x n
    obtain ⟨p, h, rfl⟩ := exists_stateOf x
    rw [H.after_of h n (H.no_possible h n)]
    exact H.excl_cert.2 (H.cert_after _)
  law := by
    intro t x u n hu
    obtain ⟨p, h, rfl⟩ := exists_stateOf x
    have k := H.no_possible h n
    rw [H.after_of h n k, H.excl h, H.excl k, H.law (H.excl_cert.1 hu) p]
  fix := by
    intro t x e
    have n : x ≠ t := fun q => H.not_self t (q ▸ e)
    obtain ⟨p, h, rfl⟩ := exists_stateOf x
    obtain ⟨k, e'⟩ := H.stay h (cert.1 (H.excl_cert.1 e))
    rw [H.after_of h n k, e']
  back := by
    intro t x n e n'
    obtain ⟨p, h, rfl⟩ := exists_stateOf x
    have k := H.no_possible h n
    rw [H.after_of h n k] at e n' ⊢
    rw [H.after_of h n' (H.no_possible h n')]
    refine H.eq_of (H.tr (H.put (H.excl_cert.1 e) p) ?_)
    have := H.ranks.reverse p (ans (stateOf _ k)) (R.no (ans t)) (H.tr (H.leave (H.cert_after k) p) (H.self k))
    rwa [R.no_no] at this
  comm := by
    intro a u q au ua na nu n1 n2
    obtain ⟨p, h, rfl⟩ := exists_stateOf q
    have k1 := H.no_possible h na
    have k3 := H.no_possible h nu
    rw [H.after_of h na k1] at n1 ⊢
    rw [H.after_of h nu k3] at n2 ⊢
    have k2 := H.no_possible k1 n1
    have k4 := H.no_possible k3 n2
    rw [H.after_of k1 n1 k2, H.after_of k3 n2 k4]
    -- what is left excludes both, on either way
    have u2 := H.cert_after k2
    have a4 := H.cert_after k4
    have a2 := H.excl_cert.1 ((H.excl k2 a).2 fun m => H.out_of k1 ((H.law (H.excl_cert.1 au) _).2 m) (H.excl_cert.2 (H.cert_after k1)))
    have u4 := H.excl_cert.1 ((H.excl k4 u).2 fun m => H.out_of k3 ((H.law (H.excl_cert.1 ua) _).2 m) (H.excl_cert.2 (H.cert_after k3)))
    exact H.eq_of (H.tr (H.put u4 _) (H.tr (H.put a4 _) (H.tr (H.leave u4 _) (H.tr (H.leave a4 _) (H.tr (H.self k4) (H.tr (H.ext k4 _)
      (H.tr (H.put a2 _) (H.tr (H.put u2 _) (H.tr (H.leave a2 _) (H.tr (H.leave u2 _) (H.self k2)))))))))))
  one_way := by
    intro s q sq qs
    have n : q ≠ s := fun e => H.not_self s (by rw [e] at sq; exact sq)
    obtain ⟨p, h, rfl⟩ := exists_stateOf q
    have hz := H.twice (H.excl_cert.1 sq) (not_not.1 fun m => qs ((H.excl h _).2 m))
    have cz := H.cert_after hz
    refine ⟨stateOf _ hz, H.excl_cert.2 cz, H.out_of h ((H.law2 cz p).2 (H.own hz)), ?_, ?_⟩
    · intro u hu
      rw [H.excl h, H.excl hz, H.law2 (H.excl_cert.1 hu) p]
    · intro sz cq
      have k1 := H.no_possible h n
      rw [H.after_of h n k1] at cq ⊢
      have nz : stateOf p h ≠ stateOf _ hz := fun e => H.not_self (stateOf p h) (by have := H.excl_cert.2 cz; rwa [← e] at this)
      have h2 := H.ranks.reverse _ _ _ (H.tr (H.ext (H.no_possible h nz) (ans s)) (H.put (H.excl_cert.1 sz) p))
      rw [R.no_no] at h2
      have cq' := H.excl_cert.1 cq
      exact H.eq_of (H.tr (H.put cq' _) (H.tr (H.put cq' p) (H.tr (H.leave (H.cert_after k1) p) (H.tr (H.self k1) (H.tr h2
        (H.tr (H.leave cz p) (H.tr (H.leave cz _) (H.self hz))))))))

end Rules

/-! ### Sequences with an impossible beginning -/

/-- After `w` and `B` no answer is more plausible than the one that asks for `g`.  Whether `w` and `B` are possible is left open. -/
def Top (ans : R.State → A) (w : List A) (B : A) (g : R.State) : Prop := ∀ C, R.ge (w ++ [B] ++ [ans g]) (w ++ [B] ++ [C])

namespace Rules

variable (H : Rules R ans)
include H

/-- if a sequence of two answers is possible, then one answer is as plausible -/
theorem shorten {p : List A} {B C : A} (h : R.Possible (p ++ [B] ++ [C])) : ∃ D, R.ge (p ++ [D]) (p ++ [B] ++ [C]) := by
  have hz := H.up h (H.rep p B C)
  have c := H.cert_after hz
  exact ⟨_, H.tr (H.leave c p) (H.tr (H.leave c _) (H.tr (H.self hz) (H.rep p B C)))⟩

/-- if after `r` every answer is impossible, then so is all that follows -/
theorem dead {r : List A} (hr : ∀ B, ¬ R.Possible (r ++ [B])) : ∀ (n : ℕ) (u : List A), u.length = n + 1 → ¬ R.Possible (r ++ u) := by
  intro n
  induction n with
  | zero => intro u hu; obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hu; exact hr B
  | succ n ih =>
    intro u hu k
    obtain ⟨u, C, rfl⟩ := List.eq_nil_or_concat u |>.resolve_left (by rintro rfl; simp at hu)
    obtain ⟨u, B, rfl⟩ := List.eq_nil_or_concat u |>.resolve_left (by rintro rfl; simp at hu)
    obtain ⟨D, hD⟩ := H.shorten (p := r ++ u) (B := B) (C := C) (by simpa using k)
    exact ih (u ++ [D]) (by simp at hu ⊢; omega) (H.up k (by simpa using hD))

/-- the state after `B`, put twice, is such a `g` -/
theorem top_state {w : List A} {B : A} (h : R.Possible (w ++ [B] ++ [B])) : Top ans w B (stateOf _ h) := fun C =>
  H.tr (H.leave (H.cert_after h) _) (H.tr (H.self h) (H.rep w B C))

/-- if after `w` and `B` an answer is impossible, then its no is as plausible as any -/
theorem no_top {w : List A} {B Q : A} (h : ¬ R.Possible (w ++ [B] ++ [Q])) (C : A) : R.ge (w ++ [B] ++ [R.no Q]) (w ++ [B] ++ [C]) := by
  have b := H.ranks.reverse _ _ _ (not_possible.1 h (w ++ [B] ++ [R.no B]))
  rw [R.no_no] at b
  exact H.tr b (H.rep w B C)

/-- a yes right after its no is impossible, too -/
theorem not_both {w : List A} {Q : A} : ¬ R.Possible (w ++ [R.no Q] ++ [Q]) :=
  fun ⟨v, hv⟩ => hv (by simpa [R.no_no] using H.ranks.again v w (R.no Q))

variable {w : List A} {B : A} {g n u : R.State}

/-- if `g` excludes `n`, and `n` is possible after `w` and `B`, then the no to `n` is not -/
theorem no_impossible (t : Top ans w B g) (gn : Excludes ans g n) (k : R.Possible (w ++ [B] ++ [ans n])) :
    ¬ R.Possible (w ++ [B] ++ [R.no (ans n)]) := by
  intro h
  have b := H.ranks.reverse _ _ _ (H.tr (H.ext h (ans g)) (H.tr (H.put (H.excl_cert.1 gn) _) (t B)))
  rw [R.no_no] at b
  obtain ⟨v, hv⟩ := k
  exact hv (H.tr (by simpa using H.ranks.again v w B) b)

/-- if `g` excludes `n`, then after the no to `n` still no answer is more plausible than `g` -/
theorem top_after_no (t : Top ans w B g) (gn : Excludes ans g n) : Top ans (w ++ [B]) (R.no (ans n)) g := by
  intro C
  by_cases k : R.Possible (w ++ [B] ++ [R.no (ans n)] ++ [C])
  · obtain ⟨D, hD⟩ := H.shorten k
    exact H.tr (H.put (H.excl_cert.1 gn) _) (H.tr (t D) hD)
  · exact not_possible.1 k _

/-- **What such a sequence does not see**: if `g` is as plausible as any, and excludes the two states `n` and `u` that exclude each
    other, then `n` is impossible. -/
theorem sees_not (t : Top ans w B g) (gn : Excludes ans g n) (gu : Excludes ans g u) (nu : Excludes ans n u) (un : Excludes ans u n) :
    ¬ R.Possible (w ++ [B] ++ [ans n]) := by
  -- if one of the two is possible, then so is the other
  have key : ∀ {w B n u}, Top ans w B g → Excludes ans g n → Excludes ans g u → Excludes ans n u → R.Possible (w ++ [B] ++ [ans n]) →
      R.Possible (w ++ [B] ++ [ans u]) := by
    intro w B n u t gn gu nu k
    by_contra m
    have h := H.up k (H.no_top m (ans n))
    rw [← H.eq_of (h := h) (H.tr (H.put (H.excl_cert.1 gu) _) (t _))] at gn
    exact H.out_of h ((H.law (H.excl_cert.1 nu) _).1 k) gn
  intro k
  exact H.not_both (key (H.top_after_no t gn) gu gn un ((H.law (H.excl_cert.1 un) _).1 (key t gn gu nu k)))

/-! ### The impossible stays impossible -/

omit w B g n u in
/-- Let `D` be a set of states that has the start in it and that sees nothing outside.  If in it an impossible answer cannot be put twice,
    then every beginning of a possible sequence is possible. -/
theorem stays_of (D : R.State → Prop) (start : D (stateOf [] H.ranks.start)) (out : ∀ {x u}, D x → ¬ Excludes ans x u → D u)
    (gap : ∀ {p B} (h : R.Possible p), D (stateOf p h) → ¬ R.Possible (p ++ [B]) → ¬ R.Possible (p ++ [B] ++ [B])) (l : List A) :
    ∀ u, R.Possible (l ++ u) → ∃ h : R.Possible l, D (stateOf l h) := by
  induction l using List.reverseRecOn with
  | nil => intro u _; exact ⟨H.ranks.start, start⟩
  | append_singleton l B ih =>
    intro u k
    obtain ⟨h, hD⟩ := ih ([B] ++ u) (by simpa using k)
    by_cases m : R.Possible (l ++ [B])
    · exact ⟨m, out hD (H.out_of h ((H.law (H.cert_after m) l).2 (H.own m)))⟩
    · refine absurd k ?_
      rcases u with _ | ⟨C, u⟩
      · simpa using m
      · exact H.dead (fun C c => gap h hD m (H.up c (H.rep l B C))) u.length _ rfl

omit w B g n u in
/-- **If a no right after its yes were impossible whatever follows**, Premise (1) would be enough. -/
theorem stays_of_after (ag : ∀ v w Q u, R.ge v (w ++ [Q, R.no Q] ++ u)) (l u : List A) (h : R.Possible (l ++ u)) : R.Possible l := by
  refine (H.stays_of (fun _ => True) trivial (fun _ _ => trivial) (fun {p B} h _ hB => ?_) l u h).1
  -- the no to `B` changes nothing, so `B` twice is as impossible as after this no
  obtain ⟨k, e⟩ := H.stay h (H.cert_of_no h hB)
  refine not_possible.2 fun v => H.tr (H.ranks.again v p B) ?_
  have := (rel_of_eq e [B, R.no B] [B, B]).1 (by simpa [R.no_no] using ag (p ++ [R.no B] ++ [B, R.no B]) p (R.no B) [B])
  simpa using this

section Around

omit w B g n u

variable {a : R.State} (W : H.afterNo.Wide a)
include W

/-- a sequence that leads to a state around `a` starts from one -/
theorem from_start (w : List A) : ∀ n, H.afterNo.Around a n → R.Possible (w ++ [ans n]) → ∃ m, H.afterNo.Around a m ∧ R.Possible [ans m] := by
  induction w using List.reverseRecOn with
  | nil => intro n hn k; exact ⟨n, hn, by simpa using k⟩
  | append_singleton w B ih =>
    intro n hn k
    have h := H.up k (H.rep w B (ans n))
    by_cases g : H.afterNo.Around a (stateOf _ h)
    · exact ih _ g ((H.law2 (H.cert_after h) w).2 (H.own h))
    · obtain ⟨u, hu, nu, un⟩ := W.other hn
      have ex : ∀ m, H.afterNo.Around a m → Excludes ans (stateOf _ h) m := fun m hm => by by_contra c; exact g (W.into hm c)
      exact absurd k (H.sees_not (H.top_state h) (ex n hn) (ex u hu) nu un)

theorem start_around : H.afterNo.Around a (stateOf [] H.ranks.start) := by
  obtain ⟨p, h, e⟩ := exists_stateOf a
  obtain ⟨m, hm, k⟩ := H.from_start W p a (Or.inr (H.not_self a)) (by subst e; exact H.own h)
  exact W.into hm (H.out_of _ (by simpa using k))

/-- **Around `a` an impossible answer cannot be put twice.** -/
theorem no_gap {p : List A} {B : A} (h : R.Possible p) (hD : H.afterNo.Around a (stateOf p h)) (hB : ¬ R.Possible (p ++ [B])) :
    ¬ R.Possible (p ++ [B] ++ [B]) := by
  intro hz
  -- in the state `x` the no to `B` is certain, and the answer `B`, put twice, leads to a state `z`, which `x` sees
  have cs : (stateOf p h).Certain (R.no B) := cert.2 (H.cert_of_no h hB)
  have cz := H.cert_after hz
  have xz := H.out_of h ((H.law2 cz p).2 (H.own hz))
  have zD := W.out hD xz
  -- `z` sees `x`, too, so the no to `B`, put twice, leads from `z` to a state `z₂`
  have h2 := H.twice cs (not_not.1 fun k => xz (W.mutual zD ((H.excl hz _).2 k)))
  have c2 := H.cert_after h2
  have D2 := W.out zD (H.out_of hz ((H.law2 c2 _).2 (H.own h2)))
  have ne : stateOf _ hz ≠ stateOf _ h2 := by
    intro e
    have := H.no_of_cert hz (cert.1 (show (stateOf _ hz).Certain (R.no B) by rw [e]; exact c2))
    rw [R.no_no] at this
    exact this (H.up hz (cert.1 cz))
  -- the no to `z₂` leads from `z` to a state `z₃` that sees no state in which the no to `B` is certain
  have h3 := H.no_possible hz ne
  have key : ∀ y : R.State, y.Certain (R.no B) → ¬ R.Possible (p ++ [B] ++ [B] ++ [R.no (ans (stateOf _ h2))] ++ [ans y]) := by
    intro y hy k
    have h4 := H.twice hy k
    have e42 : Excludes ans (stateOf _ h4) (stateOf _ h2) := (H.excl h4 _).2 fun m => H.not_both ((H.law2 c2 _).2 m)
    have c4 := H.cert_after h4
    exact H.out_of h2 ((H.law2 c4 _).1 ((H.law (H.excl_cert.1 e42) _).2 ((H.law2 c4 _).2 (H.own h4)))) (W.firm_around D2 _ e42)
  -- so `B` is certain in `z₃`, and `x` sees `z₃` and does not see it
  have cB : (stateOf _ h3).Certain B := by
    by_contra n
    refine n (cert.2 ?_)
    have := H.cert_of_no h3 (B := R.no B) fun k => key _ (H.cert_after k) ((H.law (H.cert_after k) _).2 (H.own k))
    rwa [R.no_no] at this
  exact H.out_of h ((H.law2 cB p).2 ((H.law (H.cert_after h3) _).2 (H.own h3))) (W.firm_around hD _ ((H.excl h3 _).2 (key _ cs)))

theorem stays_around (l u : List A) (h : R.Possible (l ++ u)) : R.Possible l :=
  (H.stays_of (H.afterNo.Around a) (H.start_around W) (fun h => W.out h) (fun h => H.no_gap W h) l u h).1

end Around

/-! ### Round trips -/

/-- `m` excludes both `a` and `b` -/
def _root_.ChainLaw.Plausibility.Off (ans : R.State → A) (a b m : R.State) : Prop := Excludes ans m a ∧ Excludes ans m b

section Trips

omit w B g n u

variable {a b : R.State} (ab : Excludes ans a b) (ba : Excludes ans b a)
  -- without a third direction every other state that excludes `b` excludes `a`, too
  (n1 : ∀ p, Excludes ans p b → p = a ∨ Excludes ans p a)
  -- and those that do not exclude both exclude those that do
  (N : ∀ g m, ¬ Off ans a b g → Off ans a b m → Excludes ans g m)

include ab ba N in
/-- a sequence with an impossible beginning that has a state of the arm at the top sees nothing that excludes both `a` and `b` -/
theorem never_off {w : List A} {B : A} {g n : R.State} (t : Top ans w B g) (hg : ¬ Off ans a b g) (hn : Off ans a b n) :
    ¬ R.Possible (w ++ [B] ++ [ans n]) := by
  intro k
  have gn := N g n hg hn
  have an := N a n (fun h => H.not_self a h.1) hn
  -- `n` is as plausible as any, so `a` is impossible, and the no to `a` leads to `n`
  have tn : Top ans w B n := fun C => by simpa [R.no_no] using H.no_top (H.no_impossible t gn k) C
  have na := H.sees_not tn hn.1 hn.2 ab ba
  have h := H.up k (H.no_top na (ans n))
  have e : stateOf _ h = n := H.eq_of (H.tr (H.put (H.excl_cert.1 hn.1) _) (tn _))
  -- the same after the no to `n`; but there the no to `a` leads to a state that excludes `n`
  have na' : ¬ R.Possible (w ++ [B] ++ [R.no (ans n)] ++ [ans a]) := fun c => na ((H.law (H.excl_cert.1 an) _).2 c)
  have c := H.tr (H.no_top na' (ans g)) (H.tr (H.put (H.excl_cert.1 gn) _) (t (R.no (ans a))))
  have h2 := H.up h c
  have vn : Excludes ans (stateOf _ h2) n := (H.excl h2 _).2 fun c => H.not_both ((H.law (H.excl_cert.1 hn.1) _).2 c)
  have c2 := H.cert_after h2
  have e' : stateOf _ h = stateOf _ h2 := H.eq_of (H.tr (H.put c2 _) (H.tr (H.leave (H.excl_cert.1 vn) _) (H.tr (H.leave c2 _) (H.tr (H.self h2) c))))
  rw [← e', e] at vn
  exact H.not_self n vn

include ab ba N in
/-- a sequence that sees nothing that excludes both does not come to see it -/
theorem stays_on {w : List A} (hw : ∀ n, Off ans a b n → ¬ R.Possible (w ++ [ans n])) (u : List A) :
    ∀ n, Off ans a b n → ¬ R.Possible (w ++ u ++ [ans n]) := by
  induction u using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton u B ih =>
    intro n hn k
    have k' : R.Possible (w ++ u ++ [B] ++ [ans n]) := by simpa using k
    have h := H.up k' (H.rep (w ++ u) B (ans n))
    exact H.never_off ab ba N (H.top_state h) (fun o => ih _ o ((H.law2 (H.cert_after h) _).2 (H.own h))) hn k'

omit H in
theorem leads_to {p q L : List A} {h : R.Possible p} {s : R.State} (l : Leads (stateOf p h) L s) (e : q = p ++ L) :
    ∃ k : R.Possible q, stateOf q k = s := by
  subst e
  obtain ⟨⟨u, hu⟩, e⟩ := l
  exact ⟨⟨p ++ u, hu⟩, Subtype.ext (funext fun v => funext fun v' => propext (by rw [e v v']; simp [stateOf]))⟩

theorem leads_from {p L M : List A} {h : R.Possible p} {s : R.State} (l : Leads (stateOf p h) (L ++ M) s) (h1 : R.Possible (p ++ L)) :
    Leads (stateOf _ h1) M s := by
  obtain ⟨⟨u, hu⟩, e⟩ := l
  refine ⟨⟨[ans s, R.no (ans s)], fun k => hu (H.tr (H.ranks.again _ (p ++ L) (ans s)) (by simpa [stateOf] using k))⟩, fun v v' => ?_⟩
  rw [e]; simp [stateOf]

include N in
/-- the no to a state of the arm leads the others into the arm, if it changes them -/
theorem into_arm {m q : R.State} (hm : Off ans a b m) (hq : ¬ Off ans a b q) (mq : ¬ Excludes ans m q) : ¬ Off ans a b (H.after q m) := by
  intro o
  have ne : m ≠ q := fun e => hq (e ▸ hm)
  have ne' : m ≠ H.after q m := AfterNo.ne_of (F := H.afterNo) (H.afterNo.aft ne) mq
  have back : H.after (H.after q m) m = q := H.afterNo.back ne (N _ _ hq o) ne'
  have key : ∀ c, Excludes ans c (H.after q m) → Excludes ans m c → Excludes ans q c := fun c h1 h2 => by
    have := (H.afterNo.law ne' h1).1 h2
    rwa [show H.afterNo.n (H.after q m) m = q from back] at this
  exact hq ⟨key a (N _ _ (fun h => H.not_self a h.1) o) hm.1, key b (N _ _ (fun h => H.not_self b h.2) o) hm.2⟩

include ab ba n1 N in
open Classical in
/-- without a third direction a trip leads every state to `a`, except those that exclude all states of the trip -/
theorem trip_end (ys : List R.State) (hy : ∀ q ∈ ys, ¬ Off ans a b q) : ∀ {p s} (h : R.Possible p),
    Leads (stateOf p h) (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) s →
    s = if Off ans a b (stateOf p h) ∧ ∀ q ∈ ys, Excludes ans (stateOf p h) q then stateOf p h else a := by
  -- from a state of the arm
  have on : ∀ {ys : List R.State} {p s} (h : R.Possible p), ¬ Off ans a b (stateOf p h) →
      Leads (stateOf p h) (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) s → s = a := by
    intro ys p s h hp l
    obtain ⟨k, rfl⟩ := leads_to l (q := p ++ ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) (by simp)
    have e := H.excl_cert.2 (H.cert_after k)
    refine (n1 _ e).resolve_right fun e' => ?_
    exact H.stays_on ab ba N (fun n hn => (H.excl h _).1 (N _ _ hp hn)) (ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) _ ⟨e', e⟩
      (by simpa using H.own k)
  induction ys with
  | nil =>
    intro p s h l
    by_cases hp : Off ans a b (stateOf p h)
    · obtain ⟨k, rfl⟩ := leads_to l (q := p ++ [R.no (ans b)]) (by simp)
      obtain ⟨_, e⟩ := H.stay h (cert.1 (H.excl_cert.1 hp.2))
      simpa [hp] using e
    · simpa [hp] using on h hp l
  | cons q ys ih =>
    intro p s h l
    by_cases hp : Off ans a b (stateOf p h)
    · have hq := hy q (by simp)
      have ne : stateOf p h ≠ q := fun e => hq (e ▸ hp)
      have h1 := H.no_possible h ne
      have l1 := H.leads_from (L := [R.no (ans q)]) (M := ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]) (by simpa using l) h1
      by_cases c : Excludes ans (stateOf p h) q
      · obtain ⟨_, e⟩ := H.stay h (cert.1 (H.excl_cert.1 c))
        have := ih (fun r hr => hy r (by simp [hr])) h1 l1
        rw [e] at this
        simpa [hp, c] using this
      · have := H.into_arm N hp hq c
        rw [H.after_of h ne h1] at this
        simpa [c] using on h1 this l1
    · simpa [hp] using on h hp l

end Trips

/-- if `a` excludes `b`, then the noes to `a` and `b` lead to the same state in both orders -/
theorem same_end {a b x s t : R.State} (ab : Excludes ans a b) (ls : Leads x (trip ans a b b) s)
    (lt : Leads x (trip ans b a b) t) : s = t := by
  obtain ⟨p, h, rfl⟩ := exists_stateOf x
  obtain ⟨k, rfl⟩ := leads_to ls (q := p ++ [R.no (ans a)] ++ [R.no (ans b)] ++ [R.no (ans b)]) (by simp [trip])
  obtain ⟨l, rfl⟩ := leads_to lt (q := p ++ [R.no (ans b)] ++ [R.no (ans a)] ++ [R.no (ans b)]) (by simp [trip])
  have ca := H.excl_cert.1 ab
  have sb := H.cert_after k
  have tb := H.cert_after l
  have sa := H.excl_cert.1 ((H.excl k a).2 fun m => H.not_both ((H.law2 ca _).2 m))
  have ta := H.excl_cert.1 ((H.excl l a).2 fun m => H.not_both ((H.law ca _).2 m))
  refine H.eq_of (H.tr (H.put tb _) (H.tr (H.put tb _) (H.tr (H.put ta _) ?_)))
  refine H.tr (H.leave tb _) (H.tr (H.leave ta _) (H.tr (H.leave tb _) (H.tr (H.self l) (H.tr (H.ext l (ans (stateOf _ k))) ?_))))
  refine H.tr (H.put sb _) (H.tr (H.put sa _) (H.tr (H.put sb _) ?_))
  exact H.tr (H.leave sa _) (H.tr (H.leave sb _) (H.tr (H.leave sb _) (H.self k)))

/-- if there is a round trip from `a` with the no to `b` at its end, then `a` excludes `b` -/
theorem excludes_of_trip {a b y z : R.State} (T : RoundTrip ans a b y z) : Excludes ans a b := by
  obtain ⟨p, h, e⟩ := exists_stateOf a
  obtain ⟨-, -, l⟩ := T
  rw [← e] at l
  obtain ⟨k, e'⟩ := leads_to l (q := p ++ [R.no (ans y)] ++ [R.no (ans z)] ++ [R.no (ans b)]) (by simp [trip])
  rw [← e, ← e']; exact H.excl_cert.2 (H.cert_after k)

/-- **Room for a third direction**: if the order of two noes in a round trip from `a` over `b` matters, then `a` or `b` is wide. -/
theorem exists_wide {a b x y z : R.State} (O : OrderMatters ans a b x y z) : ∃ c, H.afterNo.Wide c := by
  have ab := H.excludes_of_trip O.1
  obtain ⟨⟨By, Bz, -⟩, -, s, t, ls, lt, ne⟩ := O
  -- one of the two is neither `a` nor `b`
  obtain ⟨c, Bc, ca, cb⟩ : ∃ c, Between ans a b c ∧ c ≠ a ∧ c ≠ b := by
    by_contra n
    have on : ∀ c, Between ans a b c → c = a ∨ c = b := fun c B => by by_contra m; exact n ⟨c, B, fun e => m (.inl e), fun e => m (.inr e)⟩
    have same : y = z → False := by
      rintro rfl
      exact ne (Subtype.ext (funext fun u => funext fun u' => propext ((ls.2 u u').trans (lt.2 u u').symm)))
    rcases on y By with rfl | rfl <;> rcases on z Bz with rfl | rfl
    · exact same rfl
    · exact ne (H.same_end ab ls lt)
    · exact ne (H.same_end ab lt ls).symm
    · exact same rfl
  obtain ⟨ga, gb, sb, sa⟩ := AfterNo.Btw.firm (F := H.afterNo) ab Bc ca cb
  have ba : Excludes ans b a := sb.excl
  by_contra no
  -- without a third direction all other states exclude those that exclude both
  have n1 : ∀ p, Excludes ans p b → p = a ∨ Excludes ans p a := fun p h => by
    by_contra m; exact no ⟨a, sb.wide ga h (fun e => m (.inl e)) fun e => m (.inr e)⟩
  have n2 : ∀ p, Excludes ans p a → p = b ∨ Excludes ans p b := fun p h => by
    by_contra m; exact no ⟨b, sa.wide gb h (fun e => m (.inl e)) fun e => m (.inr e)⟩
  have N : ∀ g m, ¬ Off ans a b g → Off ans a b m → Excludes ans g m := by
    intro g m hg hm
    by_cases h : Excludes ans g a
    · rcases n2 g h with rfl | q
      · exact gb _ hm.2
      · exact absurd ⟨h, q⟩ hg
    · by_cases e : g = a
      · exact e ▸ ga _ hm.1
      · refine (H.afterNo.law e hm.1).2 ?_
        rcases n2 _ (H.afterNo.aft e) with q | q
        · exact q ▸ gb _ hm.2
        · exact absurd (n1 g ((H.afterNo.law e ba).2 q)) (by tauto)
  -- and both orders lead to the same state
  have on : ∀ q, Between ans a b q → ¬ Off ans a b q := fun q B o => H.not_self q (B q o.1 o.2)
  obtain ⟨p, h, rfl⟩ := exists_stateOf x
  rw [H.trip_end ab ba n1 N [y, z] (by simp [on y By, on z Bz]) h ls, H.trip_end ab ba n1 N [z, y] (by simp [on y By, on z Bz]) h lt] at ne
  have c : (∀ q ∈ [y, z], Excludes ans (stateOf p h) q) ↔ ∀ q ∈ [z, y], Excludes ans (stateOf p h) q := by simp [and_comm]
  classical exact ne (if_congr (and_congr_right fun _ => c) rfl rfl)

/-- **With round trips the impossible stays impossible.** -/
theorem stays_of_trip {a b x y z : R.State} (O : OrderMatters ans a b x y z) (l u : List A)
    (h : R.Possible (l ++ u)) : R.Possible l := by
  obtain ⟨c, W⟩ := H.exists_wide O
  exact H.stays_around W l u h

/-- if the impossible stays impossible, then a further answer makes no sequence more plausible -/
theorem cost_of (S : ∀ l u, R.Possible (l ++ u) → R.Possible l) (w : List A) (Q : A) : R.ge w (w ++ [Q]) := by
  by_cases h : R.Possible w
  · exact H.ext h Q
  · by_contra k; exact h (S w [Q] ⟨w, k⟩)

end Rules

/-- **A further answer makes no sequence more plausible.** -/
theorem Premise1.cost (K : R.Ranks) (H : R.Premise1 ans) (T : R.Premise2 ans) (w : List A) (Q : A) : R.ge w (w ++ [Q]) := by
  obtain ⟨a, b, x, y, z, O, -⟩ := T
  exact (Rules.mk K H).cost_of ((Rules.mk K H).stays_of_trip O) w Q

end ChainLaw.Plausibility
