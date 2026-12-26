import Rankings.Proofs.Sequences

/-!
# States under other names

A one to one correspondence of two sets of states that keeps the exclusion carries sequences to sequences
and rankings to rankings.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Excl

variable {X Y : Type*} {E : Excl X} {E' : Excl Y}

/-- a correspondence of states that keeps the exclusion -/
structure Same (E : Excl X) (E' : Excl Y) (f : X → Y) (g : Y → X) : Prop where
  gf : ∀ x, g (f x) = x
  fg : ∀ y, f (g y) = y
  perp : ∀ x y, E.perp x y ↔ E'.perp (f x) (f y)

namespace Same

variable {f : X → Y} {g : Y → X} (S : Same E E' f g)

include S in
theorem inv : Same E' E g f := ⟨S.fg, S.gf, fun x y => by rw [S.perp, S.fg, S.fg]⟩

include S in
theorem inj {x y : X} (h : f x = f y) : x = y := by rw [← S.gf x, h, S.gf]

/-- a sequence under the other names -/
def map (S : Same E E' f g) {x y : X} : E.Seq x y → ∀ {x' y' : Y}, f x = x' → f y = y' → E'.Seq x' y'
  | .nil x, _, _, h, h' => h.symm.trans h' ▸ .nil _
  | .cons (y := y) x ne h P, _, _, hx, hz => .cons _ (y := f y) (fun k => ne (S.inj (hx.trans k)))
      (fun k => h ((S.perp _ _).2 (by rw [hx]; exact k))) (S.map P rfl hz)

theorem map_nil (x : X) : S.map (.nil x : E.Seq x x) rfl rfl = .nil (f x) := rfl

theorem map_app {x y z : X} (P : E.Seq x y) (Q : E.Seq y z) {x' y' z' : Y} (hx : f x = x') (hy : f y = y') (hz : f z = z') :
    S.map (P.app Q) hx hz = (S.map P hx hy).app (S.map Q hy hz) := by
  induction P generalizing x' with
  | nil x => subst hx; subst hy; rfl
  | cons x ne h P ih =>
    show Seq.cons _ _ _ (S.map (P.app Q) rfl hz) = Seq.cons _ _ _ ((S.map P rfl hy).app (S.map Q hy hz))
    rw [ih Q rfl hy]

theorem map_step {x y : X} (h : ¬ E.perp x y) {x' y' : Y} (hx : f x = x') (hy : f y = y') (h' : ¬ E'.perp x' y') :
    S.map (Seq.step h) hx hy = Seq.step h' := by
  subst hx; subst hy
  by_cases e : x = y
  · subst e; rw [Seq.step_self, Seq.step_self]; rfl
  · rw [Seq.step_ne h e, Seq.step_ne h' fun k => e (S.inj k)]; rfl

theorem map_length {x y : X} (P : E.Seq x y) {x' y' : Y} (hx : f x = x') (hy : f y = y') : (S.map P hx hy).length = P.length := by
  induction P generalizing x' with
  | nil x => subst hx; subst hy; rfl
  | cons x ne h P ih => show (S.map P rfl hy).length + 1 = _; rw [ih rfl hy]; rfl

theorem map_val {M : Type*} [Monoid M] {c : X → X → M} {c' : Y → Y → M} (hc : ∀ x y, c' (f x) (f y) = c x y) {x y : X}
    (P : E.Seq x y) {x' y' : Y} (hx : f x = x') (hy : f y = y') : (S.map P hx hy).val c' = P.val c := by
  induction P generalizing x' with
  | nil x => subst hx; subst hy; rfl
  | cons x ne h P ih =>
    show (S.map P rfl hy).val c' * c' _ (f _) = P.val c * c _ _
    rw [ih rfl hy, ← hx, hc]

/-- there and back -/
theorem map_map {x y : X} (P : E.Seq x y) {x' y' : Y} (hx : f x = x') (hy : f y = y') (hx' : g x' = x) (hy' : g y' = y) :
    S.inv.map (S.map P hx hy) hx' hy' = P := by
  induction P generalizing x' with
  | nil x => subst hx; subst hy; rfl
  | cons x ne h P ih =>
    rename_i y z
    subst hx
    show Seq.cons x (y := g (f y)) _ _ (S.inv.map (S.map P rfl hy) rfl hy') = Seq.cons x ne h P
    have key : ∀ {w : X} (e : w = y) (ne' : x ≠ w) (h' : ¬ E.perp x w) (Q : E.Seq w z),
        (∀ e' : w = y, Q = e' ▸ P) → Seq.cons x ne' h' Q = Seq.cons x ne h P := by
      intro w e ne' h' Q hQ
      subst e
      rw [hQ rfl]
    refine key (S.gf y) _ _ _ fun e' => ?_
    have := ih rfl hy (S.gf y) hy'
    have cast : ∀ {w : X} (e : w = y) (Q : E'.Seq (f y) y') (h1 : g (f y) = w) (h2 : g (f y) = y),
        S.inv.map Q h1 hy' = e ▸ S.inv.map Q h2 hy' := by
      intro w e Q h1 h2; subst e; rfl
    rw [cast e' _ rfl (S.gf y), this]

include S in
theorem leaves {x z w : X} (h : E.Leaves x z w) : E'.Leaves (f x) (f z) (f w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(S.perp _ _).1 h1, fun k => h2 ((S.perp _ _).2 k), fun y hy => ?_⟩
  rw [← S.fg y] at hy ⊢
  rw [← S.perp, ← S.perp]
  exact h3 _ ((S.perp _ _).2 hy)

include S in
theorem implied {x z y : X} (h : E.Implied x z y) : E'.Implied (f x) (f z) (f y) := by
  rcases h with rfl | ⟨ne, w, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨fun k => ne (S.inj k), f w, S.leaves h1, (S.perp _ _).1 h2⟩

/-- **a ranking under the other names** -/
def rank {b : X} (R : E.Ranking b) : E'.Ranking (f b) where
  ge U V := R.ge ⟨g U.1, S.inv.map U.2 (S.gf b) rfl⟩ ⟨g V.1, S.inv.map V.2 (S.gf b) rfl⟩
  refl _ := R.refl _
  trans h h' := R.trans h h'

variable {b : X} {R : E.Ranking b}

/-- a sequence and its name -/
theorem rank_ge {U V : E.From b} : (S.rank R).ge ⟨f U.1, S.map U.2 rfl rfl⟩ ⟨f V.1, S.map V.2 rfl rfl⟩ ↔ R.ge U V := by
  have key : ∀ U : E.From b, (⟨g (f U.1), S.inv.map (S.map U.2 rfl rfl) (S.gf b) rfl⟩ : E.From b) = U := by
    rintro ⟨x, U⟩
    have gen : ∀ {w : X} (e : w = x) (h : g (f x) = w), (⟨w, S.inv.map (S.map U rfl rfl) (S.gf b) h⟩ : E.From b) = ⟨x, U⟩ := by
      intro w e h
      subst e
      rw [S.map_map U rfl rfl (S.gf b) h]
    exact gen (S.gf x) rfl
  show R.ge _ _ ↔ _
  rw [key, key]

theorem rank_total (t : R.Total) : (S.rank R).Total := fun _ _ => t _ _

theorem rank_R1 (h : R.R1) : (S.rank R).R1 := by
  intro x y z b' P Q xy xz zy i
  have p : ∀ {x y : Y}, ¬ E'.perp x y → ¬ E.perp (g x) (g y) := fun h k => h ((S.inv.perp _ _).2 k)
  have := h (S.inv.map P (S.gf b) rfl) (S.inv.map Q rfl rfl) (p xy) (p xz) (p zy) (S.inv.implied i)
  have e1 : S.inv.map (P.app ((Seq.step xy).app Q)) (S.gf b) rfl =
      (S.inv.map P (S.gf b) rfl).app ((Seq.step (p xy)).app (S.inv.map Q rfl rfl)) := by
    rw [S.inv.map_app _ _ _ rfl _, S.inv.map_app _ _ _ rfl _, S.inv.map_step xy rfl rfl (p xy)]
  have e2 : S.inv.map (P.app ((Seq.step xz).app ((Seq.step zy).app Q))) (S.gf b) rfl =
      (S.inv.map P (S.gf b) rfl).app ((Seq.step (p xz)).app ((Seq.step (p zy)).app (S.inv.map Q rfl rfl))) := by
    rw [S.inv.map_app _ _ _ rfl _, S.inv.map_app _ _ _ rfl _, S.inv.map_app _ _ _ rfl _, S.inv.map_step xz rfl rfl (p xz),
      S.inv.map_step zy rfl rfl (p zy)]
  show R.ge _ _ ∧ R.ge _ _
  simp only [Seq.fr] at this ⊢
  rw [e1, e2]; exact this

theorem rank_R2 (h : R.R2) : (S.rank R).R2 := by
  intro x y P hs ne
  have p : ¬ E.perp (g x) (g y) := fun k => hs ((S.inv.perp _ _).2 k)
  have := h (S.inv.map P (S.gf b) rfl) p fun k => ne (S.inv.inj k)
  have e1 : S.inv.map (P.app (Seq.step hs)) (S.gf b) rfl = (S.inv.map P (S.gf b) rfl).app (Seq.step p) := by
    rw [S.inv.map_app _ _ _ rfl _, S.inv.map_step hs rfl rfl p]
  show R.ge _ _ ∧ ¬ R.ge _ _
  simp only [Seq.fr] at this ⊢
  rw [e1]; exact this

theorem rank_R3 (h : R.R3) : (S.rank R).R3 := by
  intro x U V gt
  obtain ⟨L, hL, h1⟩ := h (S.inv.map U (S.gf b) rfl) ⟨g V.1, S.inv.map V.2 (S.gf b) rfl⟩ gt
  refine ⟨S.map L (S.fg x) (S.fg x), by rw [S.map_length]; exact hL, ?_⟩
  have e1 : S.inv.map (U.app (S.map L (S.fg x) (S.fg x))) (S.gf b) rfl = (S.inv.map U (S.gf b) rfl).app L := by
    rw [S.inv.map_app _ _ _ rfl _, S.map_map L (S.fg x) (S.fg x) rfl rfl]
  show R.ge _ _
  simp only [Seq.fr] at h1 ⊢
  rw [e1]; exact h1

end Same

end ChainLaw.Excl
