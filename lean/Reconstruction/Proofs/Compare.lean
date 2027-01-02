import Reconstruction.Proofs.Cost

/-!
# Any two sequences can be compared

The premises say this only of sequences that end with the same answer.  But for any two states there is one that both exclude
(`AfterNo.shared`).  The no to it is certain after both sequences, so it changes nothing, and with it they end with the same answer.
-/

set_option autoImplicit false

namespace ChainLaw

namespace AfterNo

variable {X : Type*} (F : AfterNo X) (sym : ∀ {x y}, F.E x y → F.E y x)
include sym

/-- if `a` excludes two states, then for every state there is one that it excludes together with `a` -/
theorem shared_with {a b c : X} (ab : F.E a b) (ac : F.E a c) (bc : b ≠ c) (x : X) : ∃ t, F.E a t ∧ F.E x t := by
  by_cases xa : x = a
  · exact ⟨b, ab, xa ▸ ab⟩
  obtain ⟨t, ta, ne⟩ : ∃ t, F.E a t ∧ t ≠ F.n a x := by
    by_cases e : b = F.n a x
    · exact ⟨c, ac, fun k => bc (e.trans k.symm)⟩
    · exact ⟨b, ab, e⟩
  have wa := (F.law ne (sym (F.aft xa))).1 (sym ta)
  exact ⟨_, sym wa, (F.law xa wa).2 (sym (F.aft ne))⟩

/-- **For any two states there is one that both exclude**, if some state excludes two others. -/
theorem shared {a b c : X} (ab : F.E a b) (ac : F.E a c) (bc : b ≠ c) (x y : X) : ∃ t, F.E x t ∧ F.E y t := by
  by_cases e : x = a
  · subst e; exact F.shared_with sym ab ac bc y
  obtain ⟨z, az, xz⟩ := F.shared_with sym ab ac bc x
  obtain ⟨w, zw, xw⟩ := F.shared_with sym (sym xz) (sym az) e x
  exact F.shared_with sym xz xw (fun k => F.irr z (by rw [← k] at zw; exact zw)) y

end AfterNo

namespace Plausibility

variable {A : Type*} {R : Plausibility A} {ans : R.State → A}

namespace Rules

variable (H : Rules R ans) (stays : ∀ l u, R.Possible (l ++ u) → R.Possible l)
include H stays

/-- exclusion is mutual, if the impossible stays impossible -/
theorem excl_symm {x y : R.State} (xy : Excludes ans x y) : Excludes ans y x := by
  obtain ⟨p, h, rfl⟩ := exists_stateOf y
  refine (H.excl h x).2 fun k => ?_
  have e : ¬ Excludes ans (stateOf _ (H.own h)) x := by rw [H.back h]; exact H.out_of h k
  have k' : R.Possible (p ++ [ans (stateOf p h)] ++ [ans x]) := by
    by_contra m; exact e ((H.excl (H.own h) x).2 m)
  have k2 := stays _ _ ((H.law (H.excl_cert.1 xy) _).1 k')
  rw [List.append_assoc] at k2
  exact not_possible.2 (fun v => H.ranks.again v p _) k2

/-- **Any two sequences can be compared.** -/
theorem total {a b c : R.State} (ab : Excludes ans a b) (ac : Excludes ans a c) (bc : b ≠ c) (p q : List A) : R.ge p q ∨ R.ge q p := by
  by_cases hp : R.Possible p
  · by_cases hq : R.Possible q
    · obtain ⟨z, pz, qz⟩ := H.afterNo.shared (H.excl_symm stays) ab ac bc (stateOf p hp) (stateOf q hq)
      have p1 := cert.1 (H.excl_cert.1 pz)
      have q1 := cert.1 (H.excl_cert.1 qz)
      exact (H.ranks.same_end p q _).imp (fun k => H.tr (H.ext hp _) (H.tr k q1)) fun k => H.tr (H.ext hq _) (H.tr k p1)
    · exact .inl (not_possible.1 hq p)
  · exact .inr (not_possible.1 hp q)

end Rules

end Plausibility

end ChainLaw
