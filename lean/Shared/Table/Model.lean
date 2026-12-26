import Shared.Table.Addition
import Shared.Table.System

/-!
# The changes as a real inner product space

The space `N` of the changes with its form is a real inner product space `h.Ch c`,
and with the projections `1 - no v` it has all that the rest of the proof uses (`Three.sys`).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.Table

variable {X : Type*} {T : Table X}

namespace Three

/-- The space of the changes, with its inner product. -/
def Ch (h : T.Three) (c : X) : Type _ := h.N c

noncomputable instance (h : T.Three) (c : X) : AddCommGroup (h.Ch c) :=
  inferInstanceAs (AddCommGroup (h.N c))
noncomputable instance (h : T.Three) (c : X) : Module ℝ (h.Ch c) :=
  inferInstanceAs (Module ℝ (h.N c))

/-- A change, or a combination of changes, as a function of the questions. -/
def Ch.val {h : T.Three} {c : X} : h.Ch c →ₗ[ℝ] T.F := (h.N c).subtype

theorem Ch.mem {h : T.Three} {c : X} (g : h.Ch c) : g.val ∈ h.N c := Subtype.property g

theorem Ch.ext {h : T.Three} {c : X} {g g' : h.Ch c} (e : g.val = g'.val) : g = g' :=
  Subtype.ext e

/-- The inner product. -/
@[instance_reducible]
noncomputable def chCore (h : T.Three) (c : X) : InnerProductSpace.Core ℝ (h.Ch c) where
  inner g g' := h.pair g.val g'.val
  conj_inner_symm g g' := by simp [h.pair_symm]
  re_inner_nonneg g := h.pair_nonneg g.mem
  add_left g g' k := by simp
  smul_left g g' r := by simp
  definite g hg := Ch.ext (by rw [h.pair_definite g.mem hg, map_zero])

noncomputable instance (h : T.Three) (c : X) : NormedAddCommGroup (h.Ch c) :=
  (h.chCore c).toNormedAddCommGroup
noncomputable instance (h : T.Three) (c : X) : InnerProductSpace ℝ (h.Ch c) :=
  InnerProductSpace.ofCore (h.chCore c).toCore

theorem inner_eq (h : T.Three) {c : X} (g g' : h.Ch c) : ⟪g, g'⟫_ℝ = h.pair g.val g'.val := rfl

/-- The change at `x`, as a vector of this space. -/
noncomputable def ch (h : T.Three) (c x : X) : h.Ch c := ⟨h.nu c x, h.nu_mem_N c x⟩

theorem ch_val (h : T.Three) (c x : X) : (h.ch c x).val = h.nu c x := rfl

theorem no_mem (h : T.Three) {c v : X} (hv : T.p v c = 0) {g : T.F} (hg : g ∈ h.N c) :
    h.no v g ∈ h.N c := by
  obtain ⟨g, rfl⟩ := hg
  exact ⟨h.no v g, h.D_no hv g⟩

/-- The no to `v`, on the changes. -/
def noCh (h : T.Three) {c v : X} (hv : T.p v c = 0) : Module.End ℝ (h.Ch c) :=
  ((h.no v).restrict fun _ hg => h.no_mem hv hg : h.N c →ₗ[ℝ] h.N c)

open Classical in
/-- The projection on the changes along `v`: what the no to `v` takes away. -/
noncomputable def proj (h : T.Three) (c v : X) : Module.End ℝ (h.Ch c) :=
  if hv : T.p v c = 0 then 1 - h.noCh hv else 0

theorem proj_val (h : T.Three) {c v : X} (hv : T.p v c = 0) (g : h.Ch c) :
    (h.proj c v g).val = g.val - h.no v g.val := by
  unfold proj; rw [dif_pos hv]; rfl

theorem proj_ch (h : T.Three) {c v : X} (hv : T.p v c = 0) (x : X) :
    (h.proj c v (h.ch c x)).val = h.nu c x - h.nu c (T.lv v x) := by
  rw [h.proj_val hv, h.ch_val, h.no_nu hv]

/-- A linear map of the changes is known from the changes at the states. -/
theorem Ch_ext (h : T.Three) {c : X} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {A B : h.Ch c →ₗ[ℝ] M} (e : ∀ x, T.p x c ≠ 0 → A (h.ch c x) = B (h.ch c x)) : A = B := by
  ext ⟨g, hg⟩
  have hg' := hg
  rw [h.N_eq] at hg'
  have key : ∀ (g : T.F) (hg : g ∈ Submodule.span ℝ (h.G c : Set T.F)) (hg' : g ∈ h.N c),
      A ⟨g, hg'⟩ = B ⟨g, hg'⟩ := by
    intro g hg
    refine Submodule.span_induction (p := fun (g : T.F) _ => ∀ hg' : g ∈ h.N c,
      A ⟨g, hg'⟩ = B ⟨g, hg'⟩) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, hx, rfl⟩ _; exact e x hx
    · intro _; exact (map_zero A).trans (map_zero B).symm
    · intro a b ha hb h1 h2 _
      have ha' : a ∈ h.N c := by rw [h.N_eq]; exact ha
      have hb' : b ∈ h.N c := by rw [h.N_eq]; exact hb
      have k1 : A ⟨a + b, by assumption⟩ = A ⟨a, ha'⟩ + A ⟨b, hb'⟩ :=
        map_add A (⟨a, ha'⟩ : h.Ch c) ⟨b, hb'⟩
      have k2 : B ⟨a + b, by assumption⟩ = B ⟨a, ha'⟩ + B ⟨b, hb'⟩ :=
        map_add B (⟨a, ha'⟩ : h.Ch c) ⟨b, hb'⟩
      rw [k1, k2, h1, h2]
    · intro r a ha h1 _
      have ha' : a ∈ h.N c := by rw [h.N_eq]; exact ha
      have k1 : A ⟨r • a, by assumption⟩ = r • A ⟨a, ha'⟩ := map_smul A r (⟨a, ha'⟩ : h.Ch c)
      have k2 : B ⟨r • a, by assumption⟩ = r • B ⟨a, ha'⟩ := map_smul B r (⟨a, ha'⟩ : h.Ch c)
      rw [k1, k2, h1]
  exact key g hg' hg

theorem ch_span (h : T.Three) {c : X} (g : h.Ch c) :
    g ∈ Submodule.span ℝ {w | ∃ x, T.p x c ≠ 0 ∧ h.ch c x = w} := by
  obtain ⟨g, hg⟩ := g
  have hg' := hg
  rw [h.N_eq] at hg'
  refine Submodule.span_induction (p := fun (g : T.F) _ => ∀ hg' : g ∈ h.N c,
    (⟨g, hg'⟩ : h.Ch c) ∈ Submodule.span ℝ {w | ∃ x, T.p x c ≠ 0 ∧ h.ch c x = w})
    ?_ ?_ ?_ ?_ hg' hg
  · rintro _ ⟨x, hx, rfl⟩ _; exact Submodule.subset_span ⟨x, hx, rfl⟩
  · intro _; exact Submodule.zero_mem _
  · intro a b ha hb h1 h2 _
    have ha' : a ∈ h.N c := by rw [h.N_eq]; exact ha
    have hb' : b ∈ h.N c := by rw [h.N_eq]; exact hb
    exact Submodule.add_mem _ (h1 ha') (h2 hb')
  · intro r a ha h1 _
    have ha' : a ∈ h.N c := by rw [h.N_eq]; exact ha
    exact Submodule.smul_mem _ r (h1 ha')

/-- The part of a change along `u` is the change at a state of the line of `c` and `u`. -/
theorem along (h : T.Three) {c u x : X} (uc : T.p u c = 0) (hx : T.p x c ≠ 0) :
    ∃ y, T.p y c + T.p y u = 1 ∧ T.p y c ≠ 0 ∧ h.nu c x - h.nu c (T.lv u x) = h.nu c y := by
  have cu := T.symm0 uc
  by_cases hxc : x = c
  · subst hxc
    exact ⟨x, by rw [T.self, cu, add_zero], hx, by rw [T.lv_of_perp cu, h.nu_self, sub_zero]⟩
  have on : T.p x c + T.p x (T.lv c x) = 1 := by rw [T.p_lv hxc]; ring
  have dc : T.p (T.lv c x) c = 0 := T.lv_perp hxc
  have xu : x ≠ u := T.ne_of_ne hx uc
  by_cases hd : T.lv c x = u
  · rw [hd] at on
    refine ⟨x, on, hx, ?_⟩
    rw [T.lv_line cu (by linarith) xu, h.nu_self, sub_zero]
  set d := T.lv c x with hdd
  set t := T.lv u d with ht
  have tu : T.p t u = 0 := T.lv_perp hd
  have tc : T.p t c = 0 := T.perp_lv hd cu dc
  have H : T.Tri c u t := ⟨cu, T.symm0 tc, T.symm0 tu⟩
  have x3 : T.On3 c u t x := by
    refine (H.on3_iff x).2 fun s sc su st => ?_
    have k : T.p s d = 0 := T.symm0 (by rw [T.single hd su, ← ht, T.symm0 st, mul_zero])
    exact (T.line_iff (T.symm0 dc) x).1 on s sc k
  have xt : x ≠ t := T.ne_of_ne hx tc
  have ont : T.On3 c u t t := by unfold On3; rw [T.self, tc, tu]; norm_num
  refine ⟨T.lv t x, Tri.on_line (H.lv_on3 x3 ont xt) (T.lv_perp xt), ?_, ?_⟩
  · intro k; exact hx (by rw [T.single xt H.ac, k, mul_zero])
  · rw [H.three_ways h x3 hx]; abel

/-- In the plane of `c`, `a` and `b` the part along `a` is what the no to `b` leaves. -/
theorem part (h : T.Three) {c a b x : X} (H : T.Tri c a b) (hx : T.On3 c a b x)
    (hxc : T.p x c ≠ 0) : h.nu c x - h.nu c (T.lv a x) = h.nu c (T.lv b x) := by
  rw [H.three_ways h hx hxc]; abel

/-- **The changes have all that a `Sys` asks.** -/
noncomputable def sys (h : T.Three) (c : X) : Sys T c (h.Ch c) where
  nu := h.ch c
  pr := h.proj c
  adj := by
    intro v hv g g'
    rw [h.inner_eq, h.inner_eq, h.proj_val hv, h.proj_val hv, map_sub, map_sub,
      LinearMap.sub_apply, h.pair_no]
  idem := by
    intro v hv
    ext g
    apply Ch.ext
    show (h.proj c v (h.proj c v g)).val = _
    rw [h.proj_val hv, h.proj_val hv, map_sub, h.no_no]; simp
  pr_mul := by
    intro u v uc vc
    refine h.Ch_ext fun x hx => ?_
    apply Ch.ext
    obtain ⟨y, hy, hyc, e⟩ := h.along uc hx
    have e1 : h.proj c u (h.ch c x) = h.ch c y := Ch.ext (by rw [h.proj_ch uc, e]; rfl)
    show (h.proj c u (h.proj c v (h.proj c u (h.ch c x)))).val =
      (T.p u v • h.proj c u (h.ch c x)).val
    rw [e1, map_smul, h.ch_val]
    by_cases huv : v = u
    · subst huv
      have hyv : y ≠ v := T.ne_of_ne hyc vc
      have fix : h.proj c v (h.ch c y) = h.ch c y := by
        apply Ch.ext
        rw [h.proj_ch vc, T.lv_line (T.symm0 vc) (by linarith) hyv, h.nu_self, sub_zero]; rfl
      rw [fix, fix, T.self, one_smul]; rfl
    set t := T.lv u v with ht
    have tu : T.p t u = 0 := T.lv_perp huv
    have tc : T.p t c = 0 := T.perp_lv huv (T.symm0 uc) vc
    have von : T.p v u + T.p v t = 1 := by rw [ht, T.p_lv huv]; ring
    obtain ⟨w, R⟩ := Round.of (T.symm0 uc) (T.symm0 tc) (T.symm0 tu) von
    have wc : T.p w c = 0 := T.symm0 R.cv'
    have y3 := (R.on3 y).2 (R.tri.of_line hy).2
    obtain ⟨_, _, _, z1, z2⟩ := R.half hy hyc
    have z3 := (R.on3 _).1 (R.symm.tri.of_line z1).2
    have e2 : h.proj c v (h.ch c y) = h.ch c (T.lv w y) :=
      Ch.ext (by rw [h.proj_ch vc, h.part R.symm.tri y3 hyc]; rfl)
    rw [e2, h.proj_ch uc, h.part R.tri z3 z2, ← h.no_nu tc, ← h.no_nu wc, R.go_round h hy hyc]
  line := by
    intro a b v ac bc ab hv
    have vc : T.p v c = 0 :=
      T.symm0 ((T.line_iff ab v).1 hv c (T.symm0 ac) (T.symm0 bc))
    have H : T.Tri c a b := ⟨T.symm0 ac, T.symm0 bc, ab⟩
    have adj : ∀ {v}, T.p v c = 0 → ∀ g g' : h.Ch c,
        ⟪h.proj c v g, g'⟫_ℝ = ⟪g, h.proj c v g'⟫_ℝ := by
      intro v hv g g'
      rw [h.inner_eq, h.inner_eq, h.proj_val hv, h.proj_val hv, map_sub, map_sub,
        LinearMap.sub_apply, h.pair_no]
    have l' : h.proj c a * h.proj c v + h.proj c b * h.proj c v = h.proj c v := by
      refine h.Ch_ext fun x hx => ?_
      apply Ch.ext
      obtain ⟨y, hy, hyc, e⟩ := h.along vc hx
      have e1 : h.proj c v (h.ch c x) = h.ch c y := Ch.ext (by rw [h.proj_ch vc, e]; rfl)
      show (h.proj c a (h.proj c v (h.ch c x)) + h.proj c b (h.proj c v (h.ch c x))).val =
        (h.proj c v (h.ch c x)).val
      rw [e1, map_add, h.proj_ch ac, h.proj_ch bc]
      have y3 : T.On3 c a b y := by
        refine (H.on3_iff y).2 fun s sc sa sb => ?_
        exact (T.line_iff (T.symm0 vc) y).1 hy s sc ((T.line_iff ab v).1 hv s sa sb)
      have H' : T.Tri c b a := ⟨H.ac, H.ab, T.symm0 ab⟩
      have y3' : T.On3 c b a y := by unfold On3 at *; linarith
      rw [h.part H y3 hyc, h.part H' y3' hyc, h.ch_val, H.three_ways h y3 hyc]
    ext g
    refine ext_inner_left ℝ fun g' => ?_
    show ⟪g', h.proj c v (h.proj c a g) + h.proj c v (h.proj c b g)⟫_ℝ = _
    have k : h.proj c a (h.proj c v g') + h.proj c b (h.proj c v g') = h.proj c v g' :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A g') l'
    rw [inner_add_right, ← adj vc, ← adj vc, ← adj ac, ← adj bc, ← inner_add_left, k, adj vc]
  pr_nu := by
    intro v x vc hx hxc
    apply Ch.ext
    have hxv : x ≠ v := T.ne_of_ne hxc vc
    rw [h.proj_ch vc, T.lv_line (T.symm0 vc) (by linarith) hxv, h.nu_self, sub_zero]; rfl
  gen := by
    intro v vc g
    refine Submodule.span_induction (p := fun g _ => h.proj c v g ∈ Submodule.span ℝ
      {w | ∃ x, T.p x c + T.p x v = 1 ∧ T.p x c ≠ 0 ∧ h.ch c x = w}) ?_ ?_ ?_ ?_ (h.ch_span g)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyc, e⟩ := h.along vc hx
      have e1 : h.proj c v (h.ch c x) = h.ch c y := Ch.ext (by rw [h.proj_ch vc, e]; rfl)
      rw [e1]; exact Submodule.subset_span ⟨y, hy, hyc, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro r a _ h1; rw [map_smul]; exact Submodule.smul_mem _ _ h1
  join := by
    intro a b x y ac bc ab hx hxc hy hyc
    have H : T.Tri c a b := ⟨T.symm0 ac, T.symm0 bc, ab⟩
    obtain ⟨z, z1, z2, _, _, z3, z4⟩ := H.join hx hxc hy hyc
    have e : h.ch c x + h.ch c y = h.ch c z := by
      apply Ch.ext
      rw [map_add, h.ch_val, h.ch_val, h.ch_val, H.three_ways h z1 z2, z3, z4]
    rw [e]
    by_cases hz : z = c
    · refine ⟨a, by rw [T.self, ab, add_zero], ?_⟩
      have : h.ch c z = 0 := Ch.ext (by rw [hz, h.ch_val, h.nu_self, map_zero])
      rw [this, map_zero]
    · have wc : T.p (T.lv c z) c = 0 := T.lv_perp hz
      have onc : T.On3 c a b c := by unfold On3; rw [T.self, H.ab, H.ac]; norm_num
      have w3 := H.lv_on3 z1 onc hz
      refine ⟨T.lv c z, by unfold On3 at w3; linarith, ?_⟩
      apply Ch.ext
      have on : T.p z c + T.p z (T.lv c z) = 1 := by rw [T.p_lv hz]; ring
      rw [h.proj_ch wc, T.lv_line (T.symm0 wc) (by linarith) (T.ne_of_ne z2 wc), h.nu_self,
        sub_zero]; rfl
  nu_ne := by
    intro a ac
    obtain ⟨x, hx, hxc, hxa⟩ := T.third (T.symm0 ac)
    refine ⟨x, hx, hxc, fun k => ?_⟩
    have k1 := h.pair_nu_self hxc
    have k2 : h.nu c x = 0 := by rw [← h.ch_val, k, map_zero]
    rw [k2] at k1
    simp only [map_zero] at k1
    have k3 : (T.p x c)⁻¹ = 1 := by linarith
    have k4 : T.p x c = 1 := by rwa [inv_eq_one] at k3
    exact hxa (by linarith)
  top := by
    intro g
    refine Submodule.span_le.2 ?_ (h.ch_span g)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxc : x = c
    · have : h.ch c x = 0 := Ch.ext (by rw [hxc, h.ch_val, h.nu_self, map_zero])
      rw [this]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨x, hx, hxc, rfl⟩

end Three

end ChainLaw.Table
