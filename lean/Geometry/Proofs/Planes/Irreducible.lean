import Geometry.Proofs.Planes.TestProduct

/-!
# Irreducible orthomodular lattices of finite height

An irreducible atomistic orthomodular lattice with the covering property and of height three is an orthocomplemented
projective plane.  In general the points of an irreducible lattice are linked by pairs that are not orthogonal, and a
transition probability on such a lattice is a table with single exclusion.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] (O : Ortho L)

variable {O}

/-- in an orthomodular lattice with the covering property the Sasaki projections of points are points or zero -/
theorem IsCovering.feet (c : O.IsCovering) (m : O.Modular) : O.Feet where
  mod := m
  atom x P hx := by
    -- the part of `x ∨ P^⊥` in `P`
    have k := c x (O.perp P) hx
    have ne : O.foot x.1 P ≠ ⊥ := fun j => by
      have := m.sup_inf (P := O.perp P) (Q := x.1 ⊔ O.perp P) le_sup_right
      rw [O.invol] at this
      have j : (x.1 ⊔ O.perp P) ⊓ P = ⊥ := j
      rw [j, sup_bot_eq] at this
      exact hx (le_sup_left.trans this.symm.le)
    refine isAtom_iff_le_of_ge.2 ⟨ne, fun Q hQ hle => ?_⟩
    have QP : Q ≤ P := hle.trans inf_le_right
    -- `P^⊥ ∨ Q` is `P^⊥` or `P^⊥ ∨ x`
    have mQ := m (O.perp P) Q (by rw [O.invol]; exact QP)
    rw [O.invol] at mQ
    have le : O.perp P ⊔ Q ≤ O.perp P ⊔ x.1 := sup_le le_sup_left (hle.trans (inf_le_left.trans (sup_comm _ _).le))
    have lt : O.perp P < O.perp P ⊔ Q := lt_of_le_of_ne le_sup_left fun e => hQ (by rw [← mQ, ← e, inf_comm]; exact O.disj P)
    have e : O.perp P ⊔ Q = O.perp P ⊔ x.1 := by
      by_contra j
      exact k.2 lt (lt_of_le_of_ne le j)
    show (x.1 ⊔ O.perp P) ⊓ P ≤ Q
    rw [sup_comm, ← e, mQ]

/-- **the points of an irreducible lattice are linked** by pairs that are not orthogonal -/
theorem IsIrred.linked (irr : O.IsIrred) (at' : O.IsAtomistic) [wf : WellFoundedGT L] (x y : Point L) :
    Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x y := by
  classical
  by_contra no
  -- the join of the points that are linked to `x`
  let K : Set L := {c | ∃ B : Finset (Point L), (∀ b ∈ B, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x b) ∧ B.sup (fun b => b.1) = c}
  obtain ⟨c, ⟨B, hB, e⟩, mx⟩ := wf.wf.has_min K ⟨⊥, ∅, by simp, by simp⟩
  have big : ∀ z : Point L, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x z → z.1 ≤ c := by
    intro z hz
    have m : z.1 ⊔ c ∈ K := ⟨insert z B, fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hz
      · exact hB b hb, by rw [Finset.sup_insert, e]⟩
    by_contra k
    exact mx _ m (lt_of_le_of_ne le_sup_right fun j => k (le_sup_left.trans j.symm.le))
  have small : ∀ z : Point L, ¬ Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x z → z.1 ≤ O.perp c := by
    intro z hz
    rw [← e]
    refine orth_symm (Finset.sup_le fun b hb => ?_)
    by_contra k
    exact hz ((hB b hb).tail k)
  -- it is central
  have central : ∀ P, (P ⊓ c) ⊔ (P ⊓ O.perp c) = P := by
    intro P
    refine le_antisymm (sup_le inf_le_left inf_le_left) (at' _ _ fun z hz => ?_)
    by_cases k : Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x z
    · exact (le_inf hz (big z k)).trans le_sup_left
    · exact (le_inf hz (small z k)).trans le_sup_right
  rcases irr.2 c central with k | k
  · exact x.2.1 (le_bot_iff.1 (k ▸ big x .refl))
  · have := small y no
    rw [k, O.perp_top] at this
    exact y.2.1 (le_bot_iff.1 this)

/-! ### Height three -/

section three

variable (h3 : Order.height (⊤ : L) = 3)

include h3

theorem rank_of_height (P : L) : P = ⊥ ∨ IsAtom P ∨ IsCoatom P ∨ P = ⊤ := by
  by_contra k
  push Not at k
  obtain ⟨k1, k2, k3, k4⟩ := k
  -- `0 < a < P < b < 1`
  obtain ⟨a, a0, aP⟩ : ∃ a, a ≠ ⊥ ∧ a < P := by
    by_contra j
    push Not at j
    exact k2 ⟨k1, fun b hb => by by_contra i; exact j b i hb⟩
  obtain ⟨b, b1, Pb⟩ : ∃ b, b ≠ ⊤ ∧ P < b := by
    by_contra j
    push Not at j
    exact k3 ⟨k4, fun b hb => by by_contra i; exact j b i hb⟩
  have h1 := Order.height_add_one_le (bot_lt_iff_ne_bot.2 a0)
  have h2 := Order.height_add_one_le aP
  have h4 := Order.height_add_one_le Pb
  have h5 := Order.height_add_one_le (lt_top_iff_ne_top.2 b1)
  rw [h3] at h5
  have : (4 : ℕ∞) ≤ 3 := by
    calc (4 : ℕ∞) = 0 + 1 + 1 + 1 + 1 := by norm_num
      _ ≤ Order.height (⊥ : L) + 1 + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ Order.height a + 1 + 1 + 1 := by gcongr
      _ ≤ Order.height P + 1 + 1 := by gcongr
      _ ≤ Order.height b + 1 := by gcongr
      _ ≤ 3 := h5
  exact absurd this (by decide)

variable (at' : O.IsAtomistic) (cov : O.IsCovering)

include at' cov

theorem join_of_height (x y : L) (hx : IsAtom x) (hy : IsAtom y) (xy : x ≠ y) : IsCoatom (x ⊔ y) := by
  -- two points whose join is not `1`
  obtain ⟨s, hs, len⟩ := Order.exists_series_of_height_eq_coe (⊤ : L) (n := 3) (by rw [h3]; rfl)
  have l01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := s.strictMono (Fin.mk_lt_mk.2 (by norm_num))
  have l12 : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := s.strictMono (Fin.mk_lt_mk.2 (by norm_num))
  have l23 : s ⟨2, by omega⟩ < s ⟨3, by omega⟩ := s.strictMono (Fin.mk_lt_mk.2 (by norm_num))
  obtain ⟨p, hp⟩ : ∃ p : Point L, p.1 ≤ s ⟨1, by omega⟩ := by
    by_contra k
    push Not at k
    have := at' (s ⟨1, by omega⟩) ⊥ fun z hz => absurd hz (k z)
    exact not_lt_bot (l01.trans_le this)
  obtain ⟨q, hq, hq'⟩ : ∃ q : Point L, q.1 ≤ s ⟨2, by omega⟩ ∧ ¬ q.1 ≤ s ⟨1, by omega⟩ := by
    by_contra k
    push Not at k
    exact l12.not_ge (at' _ _ k)
  have pq : p.1 ⊔ q.1 ≠ ⊤ := fun e => (l23.trans_le le_top).ne (top_le_iff.1 (e.symm.le.trans (sup_le (hp.trans l12.le) hq)))
  have npq : p ≠ q := fun e => hq' (e ▸ hp)
  have nle : ∀ {a b : L}, IsAtom a → IsAtom b → a ≠ b → ¬ b ≤ a := fun ha hb ab k => ab (((ha.le_iff.1 k).resolve_left hb.1).symm)
  have nt : x ⊔ y ≠ ⊤ := by
    intro e
    have c1 : x ⋖ ⊤ := by have := cov ⟨y, hy⟩ x (nle hx hy xy); rwa [e] at this
    have all1 : ∀ z, IsAtom z → x ≠ z → x ⊔ z = ⊤ := by
      intro z hz xz
      by_contra k
      exact c1.2 (cov ⟨z, hz⟩ x (nle hx hz xz)).lt (lt_top_iff_ne_top.2 k)
    by_cases xp : x = p.1
    · exact pq (by rw [← xp]; exact all1 q.1 q.2 fun e => npq (Subtype.ext (xp.symm.trans e)))
    · have c2 : p.1 ⋖ ⊤ := by
        have := cov ⟨x, hx⟩ p.1 (nle p.2 hx (Ne.symm xp))
        rwa [sup_comm, all1 p.1 p.2 xp] at this
      refine c2.2 (cov q p.1 (nle p.2 q.2 fun e => npq (Subtype.ext e))).lt (lt_top_iff_ne_top.2 pq)
  have lt : x < x ⊔ y := (cov ⟨y, hy⟩ x (nle hx hy xy)).lt
  rcases rank_of_height h3 (x ⊔ y) with k | k | k | k
  · exact absurd (k ▸ lt) not_lt_bot
  · exact absurd (k.2 _ lt) hx.1
  · exact k
  · exact absurd k nt

theorem meet_of_height (l m : L) (hl : IsCoatom l) (hm : IsCoatom m) (lm : l ≠ m) : IsAtom (l ⊓ m) := by
  have a1 : IsAtom (O.perp l) := O.perp_coatom hl
  have a2 : IsAtom (O.perp m) := O.perp_coatom hm
  have := O.perp_coatom (join_of_height h3 at' cov _ _ a1 a2 fun e => lm (O.perp_inj e))
  rwa [O.perp_sup, O.invol, O.invol] at this

omit h3 at' cov in
/-- a triangle with third points on two sides has a point on no side -/
theorem fourth (join : ∀ x y : L, IsAtom x → IsAtom y → x ≠ y → IsCoatom (x ⊔ y)) (meet : ∀ l m : L, IsCoatom l → IsCoatom m → l ≠ m → IsAtom (l ⊓ m))
    {a b c u v : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c) (hu : IsAtom u) (hv : IsAtom v) (ab : a ≠ b) (cab : ¬ c ≤ a ⊔ b)
    (hu1 : u ≤ a ⊔ b) (ua : u ≠ a) (ub : u ≠ b) (hv1 : v ≤ b ⊔ c) (vb : v ≠ b) (vc : v ≠ c) :
    ∃ d, IsAtom d ∧ ¬ d ≤ a ⊔ b ∧ ¬ d ≤ a ⊔ c ∧ ¬ d ≤ b ⊔ c := by
  -- the line through two points of a line
  have P1 : ∀ {x y l : L}, IsAtom x → IsAtom y → x ≠ y → IsCoatom l → x ≤ l → y ≤ l → x ⊔ y = l := by
    intro x y l hx hy xy hl h1 h2
    exact ((join x y hx hy xy).le_iff.1 (sup_le h1 h2)).resolve_left hl.1 |>.symm
  have ac : a ≠ c := fun e => cab (e ▸ le_sup_left)
  have bc : b ≠ c := fun e => cab (e ▸ le_sup_right)
  have lab := join a b ha hb ab
  have lac := join a c ha hc ac
  have lbc := join b c hb hc bc
  have abc : ¬ a ≤ b ⊔ c := fun k => cab (by rw [P1 ha hb ab lbc k le_sup_left]; exact le_sup_right)
  have av : a ≠ v := fun e => abc (e ▸ hv1)
  have cu : c ≠ u := fun e => cab (e ▸ hu1)
  have lav := join a v ha hv av
  have lcu := join c u hc hu cu
  have acu : ¬ a ≤ c ⊔ u := fun k => cab (by
    rw [← P1 ha hu ua.symm lab le_sup_left hu1, P1 ha hu ua.symm lcu k le_sup_right]; exact le_sup_left)
  have cav : ¬ c ≤ a ⊔ v := fun k => abc (by
    rw [← P1 hc hv vc.symm lbc le_sup_right hv1, P1 hc hv vc.symm lav k le_sup_right]; exact le_sup_left)
  have ne : a ⊔ v ≠ c ⊔ u := fun e => acu (e ▸ le_sup_left)
  have hd := meet _ _ lav lcu ne
  have d1 : (a ⊔ v) ⊓ (c ⊔ u) ≤ a ⊔ v := inf_le_left
  have d2 : (a ⊔ v) ⊓ (c ⊔ u) ≤ c ⊔ u := inf_le_right
  set d := (a ⊔ v) ⊓ (c ⊔ u) with hd'
  have da : a ≠ d := fun e => acu (e ▸ d2)
  have dc : c ≠ d := fun e => cav (e ▸ d1)
  refine ⟨d, hd, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · -- `a ∨ v = a ∨ b` would put `v` on both sides through `b`
    have e : a ⊔ b = a ⊔ v := (P1 ha hd da lab le_sup_left k).symm.trans (P1 ha hd da lav le_sup_left d1)
    have : v ≤ a ⊔ b := e ▸ le_sup_right
    exact cab (by rw [← P1 hb hv vb.symm lab le_sup_right this, P1 hb hv vb.symm lbc le_sup_left hv1]; exact le_sup_right)
  · have e : a ⊔ c = a ⊔ v := (P1 ha hd da lac le_sup_left k).symm.trans (P1 ha hd da lav le_sup_left d1)
    exact cav (e ▸ le_sup_right)
  · have e : b ⊔ c = c ⊔ u := (P1 hc hd dc lbc le_sup_right k).symm.trans (P1 hc hd dc lcu le_sup_left d2)
    have : u ≤ b ⊔ c := e ▸ le_sup_right
    exact cab (by rw [← P1 hb hu ub.symm lab le_sup_right hu1, P1 hb hu ub.symm lbc le_sup_left this]; exact le_sup_right)

/-- **Lemma**: an irreducible atomistic orthomodular lattice of height three with the covering property is an
    orthocomplemented projective plane. -/
theorem isPlane_of_height (irr : O.IsIrred) : O.IsPlane := by
  have join := join_of_height (O := O) h3 at' cov
  have meet := meet_of_height (O := O) h3 at' cov
  have rank := rank_of_height (L := L) h3
  have wf : WellFoundedGT L := by
    refine ⟨wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩⟩
    have h0 : f 0 < f 1 := hf 0
    have h1 : f 1 < f 2 := hf 1
    have h2 : f 2 < f 3 := hf 2
    have h4 : f 3 < f 4 := hf 3
    rcases rank (f 2) with k | k | k | k
    · exact absurd (k ▸ h1) not_lt_bot
    · have := k.2 _ h1
      exact absurd (this ▸ h0) not_lt_bot
    · have := k.2 _ h2
      exact absurd (this ▸ h4) not_top_lt
    · exact absurd (k ▸ h2) not_top_lt
  have link := irr.linked at'
  have ex : ∀ {P : L}, P ≠ ⊥ → ∃ x : Point L, x.1 ≤ P := by
    intro P hP
    by_contra k
    push Not at k
    exact hP (le_bot_iff.1 (at' P ⊥ fun z hz => absurd hz (k z)))
  -- a frame
  obtain ⟨a, -⟩ := ex irr.1.symm
  have ca := O.perp_atom a.2
  have npa : O.perp a.1 ≠ ⊥ := fun k => by
    -- else `a = 1`, and the height is one
    have : a.1 = ⊤ := by rw [← O.invol a.1, k, O.perp_bot]
    obtain ⟨s, hs, len⟩ := Order.exists_series_of_height_eq_coe (⊤ : L) (n := 3) (by rw [h3]; rfl)
    have l01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := s.strictMono (Fin.mk_lt_mk.2 (by norm_num))
    have l12 : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := s.strictMono (Fin.mk_lt_mk.2 (by norm_num))
    have := a.2.2 (s ⟨1, by omega⟩) (l12.trans_le (le_top.trans this.symm.le))
    exact not_lt_bot (l01.trans_le this.le)
  obtain ⟨b, hb⟩ := ex npa
  have self : ∀ x : Point L, ¬ x.1 ≤ O.perp x.1 := fun x k => x.2.1 (le_bot_iff.1 ((le_inf le_rfl k).trans (O.disj x.1).le))
  have ab : a ≠ b := fun e => self a (by rw [← e] at hb; exact hb)
  have ab' : a.1 ≠ b.1 := fun e => ab (Subtype.ext e)
  have lab := join _ _ a.2 b.2 ab'
  have cc := O.perp_coatom lab
  let c : Point L := ⟨_, cc⟩
  have hc : O.perp c.1 = a.1 ⊔ b.1 := O.invol _
  have oca : c.1 ≤ O.perp a.1 := O.anti le_sup_left
  have ocb : c.1 ≤ O.perp b.1 := O.anti le_sup_right
  have cab : ¬ c.1 ≤ a.1 ⊔ b.1 := fun k => self c (by rw [hc]; exact k)
  have ac : a.1 ≠ c.1 := fun e => cab (e ▸ le_sup_left)
  have bc : b.1 ≠ c.1 := fun e => cab (e ▸ le_sup_right)
  have line : ∀ {x y l : L}, IsAtom x → IsAtom y → x ≠ y → IsCoatom l → x ≤ l → y ≤ l → x ⊔ y = l := by
    intro x y l hx hy xy hl h1 h2
    exact ((join x y hx hy xy).le_iff.1 (sup_le h1 h2)).resolve_left hl.1 |>.symm
  have hbc : O.perp a.1 = b.1 ⊔ c.1 := (line b.2 c.2 bc ca hb oca).symm
  have hac : O.perp b.1 = a.1 ⊔ c.1 := (line a.2 c.2 ac (O.perp_atom b.2) (orth_symm hb) ocb).symm
  have bac : ¬ b.1 ≤ a.1 ⊔ c.1 := fun k => self b (by rw [hac]; exact k)
  have abc : ¬ a.1 ≤ b.1 ⊔ c.1 := fun k => self a (by rw [hbc]; exact k)
  -- every point is linked to a different one that is not orthogonal to it
  have next : ∀ {x y : Point L}, x ≠ y → ∃ z : Point L, z ≠ x ∧ ¬ z.1 ≤ O.perp x.1 := by
    intro x y xy
    rcases Relation.ReflTransGen.cases_head (link x y) with e | ⟨z, h1, -⟩
    · exact absurd e xy
    · by_cases zx : z = x
      · subst zx
        by_contra k
        push Not at k
        -- all points different from `x` are orthogonal to it
        have : ∀ w, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) z w → w = z := by
          intro w hw
          induction hw with
          | refl => rfl
          | @tail p q _ s ih =>
            by_contra j
            exact s (by rw [ih]; exact orth_symm (k q j))
        exact xy (this y (link z y)).symm
      · exact ⟨z, zx, fun k => h1 (orth_symm k)⟩
  refine ⟨rank, join, meet, ?_⟩
  suffices ∃ d, IsAtom d ∧ ¬ d ≤ a.1 ⊔ b.1 ∧ ¬ d ≤ a.1 ⊔ c.1 ∧ ¬ d ≤ b.1 ⊔ c.1 by
    obtain ⟨d, hd, d1, d2, d3⟩ := this
    exact ⟨a.1, b.1, c.1, d, a.2, b.2, c.2, hd, ab', cab, d1, d2, d3⟩
  by_contra no
  push Not at no
  obtain ⟨x, xa, hx⟩ := next ab
  obtain ⟨y, yb, hy⟩ := next (fun e => ab e.symm : b ≠ a)
  obtain ⟨z, zc, hz⟩ := next (fun e => ac (congrArg Subtype.val e).symm : c ≠ a)
  rw [hbc] at hx
  rw [hac] at hy
  rw [hc] at hz
  -- third points on the sides
  have sx : x.1 ≤ a.1 ⊔ b.1 ∨ x.1 ≤ a.1 ⊔ c.1 := by
    by_contra k
    push Not at k
    exact hx (no x.1 x.2 k.1 k.2)
  have sy : y.1 ≤ a.1 ⊔ b.1 ∨ y.1 ≤ b.1 ⊔ c.1 := by
    by_contra k
    push Not at k
    exact k.2 (no y.1 y.2 k.1 hy)
  have sz : z.1 ≤ a.1 ⊔ c.1 ∨ z.1 ≤ b.1 ⊔ c.1 := by
    by_contra k
    push Not at k
    exact k.2 (no z.1 z.2 hz k.1)
  have xa' : x.1 ≠ a.1 := fun e => xa (Subtype.ext e)
  have yb' : y.1 ≠ b.1 := fun e => yb (Subtype.ext e)
  have zc' : z.1 ≠ c.1 := fun e => zc (Subtype.ext e)
  have xb : x.1 ≠ b.1 := fun e => hx (e ▸ le_sup_left)
  have xc : x.1 ≠ c.1 := fun e => hx (e ▸ le_sup_right)
  have ya : y.1 ≠ a.1 := fun e => hy (e ▸ le_sup_left)
  have yc : y.1 ≠ c.1 := fun e => hy (e ▸ le_sup_right)
  have za : z.1 ≠ a.1 := fun e => hz (e ▸ le_sup_left)
  have zb : z.1 ≠ b.1 := fun e => hz (e ▸ le_sup_right)
  rcases sx with sx | sx
  · rcases sz with sz | sz
    · -- sides `ab` and `ac`, common point `a`
      obtain ⟨d, hd, d1, d2, d3⟩ := fourth join meet b.2 a.2 c.2 x.2 z.2 ab'.symm (by rw [sup_comm]; exact cab) (by rw [sup_comm]; exact sx) xb xa' sz za zc'
      exact d2 (no d hd (by rwa [sup_comm] at d1) d3)
    · -- sides `ab` and `bc`
      obtain ⟨d, hd, d1, d2, d3⟩ := fourth join meet a.2 b.2 c.2 x.2 z.2 ab' cab sx xa' xb sz zb zc'
      exact d3 (no d hd d1 d2)
  · rcases sy with sy | sy
    · -- sides `ab` and `ac`
      obtain ⟨d, hd, d1, d2, d3⟩ := fourth join meet b.2 a.2 c.2 y.2 x.2 ab'.symm (by rw [sup_comm]; exact cab) (by rw [sup_comm]; exact sy) yb' ya sx xa' xc
      exact d2 (no d hd (by rwa [sup_comm] at d1) d3)
    · -- sides `ac` and `bc`, common point `c`
      obtain ⟨d, hd, d1, d2, d3⟩ := fourth join meet a.2 c.2 b.2 x.2 y.2 ac bac sx xa' xc (by rw [sup_comm]; exact sy) yc yb'
      exact d3 (by rw [sup_comm]; exact no d hd d2 d1)

end three

end Ortho

end ChainLaw
