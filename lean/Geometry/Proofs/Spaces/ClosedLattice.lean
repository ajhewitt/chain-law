import Shared.Space.Basic

/-!
# The lattice of orthoclosed subspaces

For a Hermitian space `V` of any dimension, the subspaces `P` with `P^⊥⊥ = P` form a lattice with the
orthocomplementation `P ↦ P^⊥`.  The space is orthomodular if `V = P ⊕ P^⊥` for each of them.  This is the
setting of `Geometry.infinite_dimension` and `Geometry.postulate_infinite`.
-/

set_option autoImplicit false

open scoped RightActions

universe u v

namespace ChainLaw.Herm

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

theorem le_perp_perp (P : Submodule Dᵐᵒᵖ V) : P ≤ H.perp (H.perp P) := fun _ hv _ hu => H.symm0 (hu _ hv)

theorem perp_closed (P : Submodule Dᵐᵒᵖ V) : H.perp (H.perp (H.perp P)) = H.perp P :=
  le_antisymm (H.perp_anti (H.le_perp_perp P)) (H.le_perp_perp _)

/-- **the orthoclosed subspaces** -/
def Closed : Type v := {P : Submodule Dᵐᵒᵖ V // H.perp (H.perp P) = P}

namespace Closed

variable {H}

instance : PartialOrder H.Closed := inferInstanceAs (PartialOrder {P : Submodule Dᵐᵒᵖ V // H.perp (H.perp P) = P})

theorem le_iff {P Q : H.Closed} : P ≤ Q ↔ P.1 ≤ Q.1 := Iff.rfl

instance : Lattice H.Closed where
  sup P Q := ⟨H.perp (H.perp (P.1 ⊔ Q.1)), H.perp_closed _⟩
  inf P Q := ⟨P.1 ⊓ Q.1, le_antisymm (le_inf ((H.perp_anti (H.perp_anti inf_le_left)).trans P.2.le) ((H.perp_anti (H.perp_anti inf_le_right)).trans Q.2.le))
    (H.le_perp_perp _)⟩
  le_sup_left P Q := le_sup_left.trans (H.le_perp_perp _)
  le_sup_right P Q := le_sup_right.trans (H.le_perp_perp _)
  sup_le P Q R h1 h2 := (H.perp_anti (H.perp_anti (sup_le h1 h2))).trans R.2.le
  inf_le_left P Q := fun _ hv => hv.1
  inf_le_right P Q := fun _ hv => hv.2
  le_inf P Q R h1 h2 := fun _ hv => ⟨h1 hv, h2 hv⟩

theorem perp_bot' : H.perp (⊥ : Submodule Dᵐᵒᵖ V) = ⊤ := eq_top_iff.2 fun v _ u hu => by rw [(Submodule.mem_bot _).1 hu, H.zero_left]
theorem perp_top' : H.perp (⊤ : Submodule Dᵐᵒᵖ V) = ⊥ := eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (H.aniso v (hv v trivial))

instance : BoundedOrder H.Closed where
  top := ⟨⊤, by rw [perp_top', perp_bot']⟩
  bot := ⟨⊥, by rw [perp_bot', perp_top']⟩
  le_top P := (le_top : P.1 ≤ ⊤)
  bot_le P := (bot_le : ⊥ ≤ P.1)

theorem bot_val : (⊥ : H.Closed).1 = ⊥ := rfl
theorem top_val : (⊤ : H.Closed).1 = ⊤ := rfl
theorem inf_val (P Q : H.Closed) : (P ⊓ Q).1 = P.1 ⊓ Q.1 := rfl
theorem sup_val (P Q : H.Closed) : (P ⊔ Q).1 = H.perp (H.perp (P.1 ⊔ Q.1)) := rfl

/-- a subspace of finite dimension is orthoclosed -/
def ofFG (P : Submodule Dᵐᵒᵖ V) (hP : P.FG) : H.Closed := ⟨P, H.perp_perp hP⟩

variable (H) in
/-- **the orthocomplementation** `P ↦ P^⊥` -/
def ortho : Ortho H.Closed where
  perp P := ⟨H.perp P.1, H.perp_closed _⟩
  anti h := H.perp_anti h
  invol P := Subtype.ext P.2
  disj P := Subtype.ext (eq_bot_iff.2 fun _ hv => (Submodule.mem_bot _).2 (H.disj hv.1 hv.2))

theorem ortho_perp (P : H.Closed) : ((ortho H).perp P).1 = H.perp P.1 := rfl

theorem span_fg (v : V) : (Submodule.span Dᵐᵒᵖ {v}).FG := Submodule.fg_span_singleton v

variable (H) in
/-- the line of a vector -/
def cline (v : V) (hv : v ≠ 0) : Point H.Closed :=
  ⟨ofFG _ (span_fg v), isAtom_iff_le_of_ge.2 ⟨fun k => (line D v hv).2.1 (congrArg Subtype.val k), fun P hP hle => by
    have hP' : P.1 ≠ ⊥ := fun k => hP (Subtype.ext k)
    exact ((line D v hv).2.le_iff.1 hle).resolve_left hP' |>.symm.le⟩⟩

theorem cline_val (v : V) (hv : v ≠ 0) : (cline H v hv).1.1 = (line D v hv).1 := rfl

theorem cline_le {v : V} (hv : v ≠ 0) {P : H.Closed} : (cline H v hv).1 ≤ P ↔ v ∈ P.1 := Submodule.span_singleton_le_iff_mem v P.1

theorem exists_cline (x : Point H.Closed) : ∃ v hv, x = cline H v hv := by
  have : x.1.1 ≠ ⊥ := fun k => x.2.1 (Subtype.ext k)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff x.1.1).1 this
  refine ⟨w, hw0, Subtype.ext ?_⟩
  exact ((x.2.le_iff.1 ((cline_le hw0).2 hw)).resolve_left (cline H w hw0).2.1).symm

theorem cline_eq {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (h : cline H v hv = cline H w hw) : ∃ a : D, a ≠ 0 ∧ v = w <• a :=
  line_eq hv hw (Subtype.ext (congrArg (fun x : Point H.Closed => x.1.1) h))

theorem cline_smul {v : V} (hv : v ≠ 0) {a : D} (ha : a ≠ 0) : cline H (v <• a) (smul_ne hv ha) = cline H v hv :=
  Subtype.ext (Subtype.ext (congrArg (fun x : Point (Submodule Dᵐᵒᵖ V) => x.1) (line_smul hv ha)))

theorem cline_perp {v : V} (hv : v ≠ 0) {P : H.Closed} {u : V} (h : H.IsProj P.1 v u) : (cline H v hv).1 ≤ (ortho H).perp P ↔ u = 0 :=
  H.line_perp hv h

/-- **the Sasaki projection of `⟨v⟩` on `P` is the line of `v_P`** -/
theorem foot_cline {v : V} (hv : v ≠ 0) {P : H.Closed} {u : V} (hu : u ≠ 0) (h : H.IsProj P.1 v u) :
    (ortho H).foot (cline H v hv).1 P = (cline H u hu).1 := by
  apply le_antisymm
  · rintro x ⟨h1, h2⟩
    have h2 : x ∈ P.1 := h2
    -- the vectors orthogonal to `v` and `P^⊥`
    have h1 : x ∈ H.perp (H.perp (Submodule.span Dᵐᵒᵖ {v} ⊔ H.perp P.1)) := h1
    have key : ∀ y ∈ P.1, H.form u y = 0 → H.form y x = 0 := by
      intro y hy k
      refine h1 y fun z hz => ?_
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
      have e : H.form v y = 0 := by
        have : v = u + (v - u) := by abel
        rw [this, H.add_left, k, H.symm0 (h.2 y hy), add_zero]
      have := H.smul_left v y a.unop
      rw [MulOpposite.op_unop] at this
      rw [H.add_left, this, e, mul_zero, zero_add]
      exact H.symm0 (ht y hy)
    -- `x` is a multiple of `u`
    have e : x - u <• H.co u x = 0 := by
      have m : x - u <• H.co u x ∈ P.1 := P.1.sub_mem h2 (P.1.smul_mem _ h.1)
      have o := H.form_co hu x
      have k := key _ m o
      refine H.aniso _ ?_
      rw [H.sub_right, k, H.smul_right, H.symm0 o, zero_mul, sub_zero]
    show x ∈ Submodule.span Dᵐᵒᵖ {u}
    rw [sub_eq_zero.1 e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · refine (cline_le hu).2 ⟨?_, h.1⟩
    refine H.le_perp_perp _ ?_
    have : u = v + -(v - u) := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)) (Submodule.mem_sup_right ((H.perp P.1).neg_mem h.2))

end Closed

/-- **an orthomodular space**: `V = P ⊕ P^⊥` for every orthoclosed subspace `P` -/
def IsOrthomodular : Prop := ∀ (P : H.Closed) (v : V), ∃ u, H.IsProj P.1 v u

variable {H}

/-- projections on the vectors orthogonal to a set -/
theorem IsOrthomodular.set (om : H.IsOrthomodular) (S : Set V) (g : V) : ∃ m, (∀ s ∈ S, H.form s m = 0) ∧ ∀ y, (∀ s ∈ S, H.form s y = 0) → H.form y (g - m) = 0 := by
  obtain ⟨m, h1, h2⟩ := om ⟨H.perp (Submodule.span Dᵐᵒᵖ S), H.perp_closed _⟩ g
  have mem : ∀ y, (∀ s ∈ S, H.form s y = 0) → y ∈ H.perp (Submodule.span Dᵐᵒᵖ S) := by
    intro y hy u hu
    induction hu using Submodule.span_induction with
    | mem s hs => exact hy s hs
    | zero => exact H.zero_left _
    | add a b _ _ ha hb => rw [H.add_left, ha, hb, add_zero]
    | smul a b _ hb =>
      have := H.smul_left b y a.unop
      rw [MulOpposite.op_unop] at this
      rw [this, hb, mul_zero]
  exact ⟨m, fun s hs => h1 s (Submodule.subset_span hs), fun y hy => h2 y (mem y hy)⟩

end ChainLaw.Herm
