import Shared.Grade.Tables

/-!
# The orthogeometry of a table

`Geometry.table_geometry` says that the elements
of a table with their orthogonality are the points of an orthogeometry whose planes are orthocomplemented
projective planes.  This is a result of Paseka and Vetterlein.  Here it is proved from the planes of
three mutually orthogonal elements.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-- **An orthogeometry**: a projective space whose lines have at least three points, with a symmetric and
    irreflexive relation such that (O1) a point orthogonal to two points of a line is orthogonal to every point
    of it, and (O2) every line through a point `x` contains a point orthogonal to `x`. -/
structure IsOrthogeometry {X : Type*} (orth : X → X → Prop) (line : X → X → Set X) : Prop where
  symm : ∀ {x y}, orth x y → orth y x
  irrefl : ∀ x, ¬ orth x x
  left : ∀ {x y}, x ≠ y → x ∈ line x y
  right : ∀ {x y}, x ≠ y → y ∈ line x y
  /-- two points lie on one line only -/
  unique : ∀ {x y u v}, x ≠ y → u ≠ v → u ∈ line x y → v ∈ line x y → line u v = line x y
  /-- the axiom of Veblen and Young: if the lines `ab` and `cd` meet, so do `ac` and `bd` -/
  veblen : ∀ {a b c d e}, a ≠ b → c ≠ d → a ≠ c → b ≠ d → e ∈ line a b → e ∈ line c d →
    ∃ f, f ∈ line a c ∧ f ∈ line b d
  three : ∀ {x y}, x ≠ y → ∃ z ∈ line x y, z ≠ x ∧ z ≠ y
  o1 : ∀ {u v w p}, u ≠ v → w ∈ line u v → orth p u → orth p v → orth p w
  o2 : ∀ {x y}, x ≠ y → ∃ z ∈ line x y, orth z x

namespace OSpace

variable {X : Type u} {S : OSpace X}

/-- the line through two elements, `{x, y}^⊥⊥` -/
def ln (S : OSpace X) (x y : X) : Set X := {z | S.Span2 x y z}

/-- a line is spanned by two orthogonal elements -/
theorem exists_orth_pair {x y : X} (xy : x ≠ y) : ∃ x', S.orth x' y ∧ (∀ t, S.orth t y → (S.orth t x ↔ S.orth t x')) ∧
    S.ln x' y = S.ln x y := by
  obtain ⟨x', h1, h2⟩ := S.ex xy
  refine ⟨x', h1, h2, Set.ext fun z => ⟨fun h t t1 t2 => h t ((h2 t t2).1 t1) t2, fun h t t1 t2 => h t ((h2 t t2).2 t1) t2⟩⟩

variable (T₀ : ∃ a b c, S.Tri a b c)

include T₀

/-- a third element for two orthogonal ones -/
theorem exists_third {x y : X} (xy : S.orth x y) : ∃ l, S.Tri l x y := by
  obtain ⟨a, b, c, T⟩ := T₀
  obtain ⟨u, v, U, hy, -⟩ := exists_plane T (x := a) (fun _ h _ _ => h) y
  obtain ⟨u', v', U', -⟩ := exists_frame U hy
  obtain ⟨p, q, P, hx, -⟩ := exists_plane U' (x := y) (fun _ h _ _ => h) x
  obtain ⟨l, -, L, -⟩ := exists_frame2 P hx (fun _ h _ _ => h) xy
  exact ⟨l, L⟩

/-- **Three elements lie in a plane.** -/
theorem exists_plane3 (x y z : X) : ∃ a b c, S.Tri a b c ∧ S.Span3 a b c x ∧ S.Span3 a b c y ∧ S.Span3 a b c z := by
  -- two orthogonal elements `p`, `q` that span what `x` and `y` span
  obtain ⟨p, q, pq, hx, hy⟩ : ∃ p q, S.orth p q ∧ S.Span2 p q x ∧ S.Span2 p q y := by
    by_cases xy : x = y
    · subst xy
      obtain ⟨a, b, c, T⟩ := T₀
      obtain ⟨u, v, U, hy, -⟩ := exists_plane T (x := a) (fun _ h _ _ => h) x
      obtain ⟨u', v', U', -⟩ := exists_frame U hy
      exact ⟨x, u', U'.ab, fun _ h _ => h, fun _ h _ => h⟩
    · obtain ⟨x', h1, -, h3⟩ := exists_orth_pair (S := S) xy
      refine ⟨x', y, h1, ?_, fun _ _ h => h⟩
      have : x ∈ S.ln x' y := by rw [h3]; exact fun _ h _ => h
      exact this
  -- the part of `z` that is orthogonal to `p` and `q`
  by_cases zp : z = p
  · obtain ⟨l, L⟩ := exists_third T₀ pq
    exact ⟨l, p, q, L, fun t _ t1 t2 => hx t t1 t2, fun t _ t1 t2 => hy t t1 t2, fun t _ t1 _ => by rw [zp]; exact t1⟩
  obtain ⟨z1, h1, h2⟩ := S.ex zp
  by_cases z1q : z1 = q
  · obtain ⟨l, L⟩ := exists_third T₀ pq
    exact ⟨l, p, q, L, fun t _ t1 t2 => hx t t1 t2, fun t _ t1 t2 => hy t t1 t2, fun t _ t1 t2 => (h2 t t1).2 (by rw [z1q]; exact t2)⟩
  obtain ⟨z2, h3, h4⟩ := S.ex z1q
  have pz : S.orth p z2 := (h4 p pq).1 (S.symm h1)
  exact ⟨z2, p, q, ⟨S.symm pz, h3, pq⟩, fun t _ t1 t2 => hx t t1 t2, fun t _ t1 t2 => hy t t1 t2,
    fun t t0 t1 t2 => (h2 t t1).2 ((h4 t t2).2 t0)⟩

omit T₀ in
/-- the points of a line are points of the plane that are orthogonal to the pole of the line -/
theorem mem_ln {a b c : X} (T : S.Tri a b c) (x y : S.Pl a b c) (xy : x ≠ y) (z : X) :
    z ∈ S.ln x.1 y.1 ↔ ∃ hz : S.Span3 a b c z, (plane T).orth ⟨z, hz⟩ ((plane T).pole x y) := by
  obtain ⟨x', h1, h2, h3⟩ := exists_orth_pair (S := S) fun e => xy (Subtype.ext e)
  have hx' : S.Span3 a b c x' := fun t t1 t2 t3 => (h2 t (y.2 t t1 t2 t3)).1 (x.2 t t1 t2 t3)
  have ne : (⟨x', hx'⟩ : S.Pl a b c) ≠ y := fun e => ne_of_orth h1 (congrArg Subtype.val e)
  have p1 := (plane T).left xy
  have p2 := (plane T).right xy
  have e : (plane T).pole x y = (plane T).pole ⟨x', hx'⟩ y := (plane T).unique ne ((h2 _ p2).1 p1) p2
  rw [← h3, e]
  constructor
  · intro h
    have hz : S.Span3 a b c z := fun t t1 t2 t3 => h t (hx' t t1 t2 t3) (y.2 t t1 t2 t3)
    exact ⟨hz, (span2_iff T (x := ⟨x', hx'⟩) h1 ⟨z, hz⟩).2 h⟩
  · rintro ⟨hz, h⟩
    exact (span2_iff T (x := ⟨x', hx'⟩) h1 ⟨z, hz⟩).1 h

/-- **The elements are the points of an orthogeometry.** -/
theorem orthogeometry : IsOrthogeometry S.orth S.ln where
  symm := S.symm
  irrefl := S.irrefl
  left _ := fun _ h _ => h
  right _ := fun _ _ h => h
  unique {x y u v} xy uv hu hv := by
    obtain ⟨a, b, c, T, hx, hy, -⟩ := exists_plane3 T₀ x y y
    have hu' : S.Span3 a b c u := fun t t1 t2 t3 => hu t (hx t t1 t2 t3) (hy t t1 t2 t3)
    have hv' : S.Span3 a b c v := fun t t1 t2 t3 => hv t (hx t t1 t2 t3) (hy t t1 t2 t3)
    have ne : (⟨x, hx⟩ : S.Pl a b c) ≠ ⟨y, hy⟩ := fun e => xy (congrArg Subtype.val e)
    have ne' : (⟨u, hu'⟩ : S.Pl a b c) ≠ ⟨v, hv'⟩ := fun e => uv (congrArg Subtype.val e)
    have p1 := (plane T).left ne
    have p2 := (plane T).right ne
    have e : (plane T).pole ⟨x, hx⟩ ⟨y, hy⟩ = (plane T).pole ⟨u, hu'⟩ ⟨v, hv'⟩ :=
      (plane T).unique ne' (hu _ p1 p2) (hv _ p1 p2)
    refine Set.ext fun z => ?_
    rw [mem_ln T ⟨u, hu'⟩ ⟨v, hv'⟩ ne', mem_ln T ⟨x, hx⟩ ⟨y, hy⟩ ne, e]
  veblen {a b c d e} ab cd ac bd h1 h2 := by
    by_cases ce : c = e
    · -- `c` lies on the line of `a` and `b`
      subst ce
      refine ⟨b, ?_, fun _ h _ => h⟩
      -- `b` lies on the line of `a` and `c`
      obtain ⟨p, q, r, T, ha, hb, -⟩ := exists_plane3 T₀ a b b
      have hc : S.Span3 p q r c := fun t t1 t2 t3 => h1 t (ha t t1 t2 t3) (hb t t1 t2 t3)
      have ne : (⟨a, ha⟩ : S.Pl p q r) ≠ ⟨b, hb⟩ := fun e => ab (congrArg Subtype.val e)
      have ne' : (⟨a, ha⟩ : S.Pl p q r) ≠ ⟨c, hc⟩ := fun e => ac (congrArg Subtype.val e)
      have p1 := (plane T).left ne
      have p2 := (plane T).right ne
      have e : (plane T).pole ⟨a, ha⟩ ⟨b, hb⟩ = (plane T).pole ⟨a, ha⟩ ⟨c, hc⟩ := (plane T).unique ne' p1 (h1 _ p1 p2)
      rw [mem_ln T ⟨a, ha⟩ ⟨c, hc⟩ ne', ← e, ← mem_ln T ⟨a, ha⟩ ⟨b, hb⟩ ne]
      exact fun _ _ h => h
    · -- all points lie in one plane
      obtain ⟨p, q, r, T, ha, hb, hc⟩ := exists_plane3 T₀ a b c
      have he : S.Span3 p q r e := fun t t1 t2 t3 => h1 t (ha t t1 t2 t3) (hb t t1 t2 t3)
      have hd : S.Span3 p q r d := by
        -- `d` lies on the line of `c` and `e`
        obtain ⟨p', q', r', T', hc', hd', -⟩ := exists_plane3 T₀ c d d
        have he' : S.Span3 p' q' r' e := fun t t1 t2 t3 => h2 t (hc' t t1 t2 t3) (hd' t t1 t2 t3)
        have ne : (⟨c, hc'⟩ : S.Pl p' q' r') ≠ ⟨d, hd'⟩ := fun e => cd (congrArg Subtype.val e)
        have ne' : (⟨c, hc'⟩ : S.Pl p' q' r') ≠ ⟨e, he'⟩ := fun k => ce (congrArg Subtype.val k)
        have p1 := (plane T').left ne
        have p2 := (plane T').right ne
        have k : (plane T').pole ⟨c, hc'⟩ ⟨d, hd'⟩ = (plane T').pole ⟨c, hc'⟩ ⟨e, he'⟩ :=
          (plane T').unique ne' p1 (h2 _ p1 p2)
        have : d ∈ S.ln c e := by
          rw [mem_ln T' ⟨c, hc'⟩ ⟨e, he'⟩ ne', ← k, ← mem_ln T' ⟨c, hc'⟩ ⟨d, hd'⟩ ne]
          exact fun _ _ h => h
        exact fun t t1 t2 t3 => this t (hc t t1 t2 t3) (he t t1 t2 t3)
      have ne : (⟨a, ha⟩ : S.Pl p q r) ≠ ⟨c, hc⟩ := fun e => ac (congrArg Subtype.val e)
      have ne' : (⟨b, hb⟩ : S.Pl p q r) ≠ ⟨d, hd⟩ := fun e => bd (congrArg Subtype.val e)
      by_cases k : (plane T).pole ⟨a, ha⟩ ⟨c, hc⟩ = (plane T).pole ⟨b, hb⟩ ⟨d, hd⟩
      · refine ⟨a, fun _ h _ => h, ?_⟩
        rw [mem_ln T ⟨b, hb⟩ ⟨d, hd⟩ ne', ← k, ← mem_ln T ⟨a, ha⟩ ⟨c, hc⟩ ne]
        exact fun _ h _ => h
      · refine ⟨((plane T).pole ((plane T).pole ⟨a, ha⟩ ⟨c, hc⟩) ((plane T).pole ⟨b, hb⟩ ⟨d, hd⟩)).1, ?_, ?_⟩
        · rw [mem_ln T ⟨a, ha⟩ ⟨c, hc⟩ ne]
          exact ⟨_, (plane T).left k⟩
        · rw [mem_ln T ⟨b, hb⟩ ⟨d, hd⟩ ne']
          exact ⟨_, (plane T).right k⟩
  three {x y} xy := by
    obtain ⟨x', h1, h2, h3⟩ := exists_orth_pair (S := S) xy
    by_cases o : S.orth x y
    · obtain ⟨f, f1, f2, f3⟩ := exists_mid o
      exact ⟨f, f1, fun e => f3 (by rw [e]; exact o), fun e => f2 (by rw [e]; exact S.symm o)⟩
    · refine ⟨x', by rw [← h3]; exact fun _ h _ => h, fun e => o (by rw [← e]; exact h1), fun e => S.irrefl y (by rw [e] at h1; exact h1)⟩
  o1 _ hw h1 h2 := hw _ h1 h2
  o2 {x y} xy := by
    obtain ⟨y', h1, h2, -⟩ := exists_orth_pair (S := S) (Ne.symm xy)
    exact ⟨y', fun t t1 t2 => (h2 t t1).1 t2, h1⟩

/-- **Three points that are not on one line span a plane of three mutually orthogonal ones**: every point of the plane
    lies on a line from `x` to a point of the line of `y` and `z`. -/
theorem spanned (x y z : X) (yz : y ≠ z) (hx : x ∉ S.ln y z) : ∃ (a b c : X) (_ : S.Tri a b c),
    ∀ w, S.Span3 a b c w ↔ ∃ v ∈ S.ln y z, w ∈ S.ln x v := by
  obtain ⟨a, b, c, T, h1, h2, h3⟩ := exists_plane3 T₀ x y z
  refine ⟨a, b, c, T, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · by_cases wx : w = x
    · subst wx; exact ⟨y, fun _ h _ => h, fun _ h _ => h⟩
    have ne : (⟨y, h2⟩ : S.Pl a b c) ≠ ⟨z, h3⟩ := fun e => yz (congrArg Subtype.val e)
    have ne' : (⟨x, h1⟩ : S.Pl a b c) ≠ ⟨w, hw⟩ := fun e => wx (congrArg Subtype.val e).symm
    -- the lines `yz` and `xw` are different, so they meet
    have k : (plane T).pole ⟨y, h2⟩ ⟨z, h3⟩ ≠ (plane T).pole ⟨x, h1⟩ ⟨w, hw⟩ := fun k => hx (by
      rw [mem_ln T ⟨y, h2⟩ ⟨z, h3⟩ ne, k, ← mem_ln T ⟨x, h1⟩ ⟨w, hw⟩ ne']
      exact fun _ h _ => h)
    set v := (plane T).pole ((plane T).pole ⟨y, h2⟩ ⟨z, h3⟩) ((plane T).pole ⟨x, h1⟩ ⟨w, hw⟩)
    have v1 : v.1 ∈ S.ln y z := by
      rw [mem_ln T ⟨y, h2⟩ ⟨z, h3⟩ ne]; exact ⟨v.2, (plane T).left k⟩
    have v2 : v.1 ∈ S.ln x w := by
      rw [mem_ln T ⟨x, h1⟩ ⟨w, hw⟩ ne']; exact ⟨v.2, (plane T).right k⟩
    have xv : x ≠ v.1 := fun e => hx (by rw [e]; exact v1)
    refine ⟨v.1, v1, ?_⟩
    have G := orthogeometry T₀
    have wx' : x ≠ w := fun e => wx e.symm
    rw [G.unique wx' xv (G.left wx') v2]
    exact G.right wx'
  · rintro ⟨v, hv, hw⟩ t t1 t2 t3
    exact hw t (h1 t t1 t2 t3) (hv t (h2 t t1 t2 t3) (h3 t t1 t2 t3))

end OSpace

namespace IsGTable

variable {X : Type u} {g : X → X → ℝ} (h : IsGTable g)

include h

/-- **`Geometry.table_geometry`, the geometry**: the elements of the table are the points of an orthogeometry,
    and three points not on one line span an orthocomplemented projective plane. -/
theorem geometry : IsOrthogeometry (fun x y => g x y = 0) (fun x y => {z | ∀ t, g t x = 0 → g t y = 0 → g t z = 0}) :=
  OSpace.orthogeometry h.exists_tri

end IsGTable

end ChainLaw
