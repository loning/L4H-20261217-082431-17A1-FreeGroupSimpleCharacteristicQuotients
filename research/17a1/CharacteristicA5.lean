import CharacteristicIrredundance
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

namespace CharacteristicQuotient

private abbrev A := alternatingGroup (Fin 5)

private theorem a5_power_types : ∀ a : A, a ^ 2 = 1 ∨ a ^ 3 = 1 ∨ a ^ 5 = 1 := by
  decide +kernel

private theorem a5_noncommutative : ¬ ∀ a b : A, a * b = b * a := by
  decide +kernel

private theorem a5_order_three_pairs : ∀ a b : A,
    a ^ 3 = 1 → b ^ 3 = 1 → (a*b)^3 = 1 → (a*b⁻¹)^3 = 1 →
    b = 1 ∨ a = 1 ∨ a = b ∨ a = b^2 := by
  decide +kernel

private theorem a5_order_five_pairs : ∀ a b : A,
    a ^ 5 = 1 → b ^ 5 = 1 → (a*b)^5 = 1 → (a*b⁻¹)^5 = 1 →
    b = 1 ∨ a = 1 ∨ a = b ∨ a = b^2 ∨ a = b^3 ∨ a = b^4 := by
  have check : ∀ a b : A,
      (decide (a ^ 5 = 1) && decide (b ^ 5 = 1) &&
        decide ((a*b)^5 = 1) && decide ((a*b⁻¹)^5 = 1)) = false ||
      (decide (b = 1) || decide (a = 1) || decide (a = b) ||
        decide (a = b^2) || decide (a = b^3) || decide (a = b^4)) = true := by
    decide +kernel
  intro a b ha hb hab hab'
  simpa [ha,hb,hab,hab', or_assoc] using check a b

/-- The alternating group on five letters is excluded in every rank at least two. -/
theorem no_a5_characteristic_quotient {n : ℕ} (hn : 2 ≤ n)
    (f : FreeGroup (Fin n) →* A) (hf : Function.Surjective f) : ¬ f.ker.Characteristic := by
  intro hc
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro he; have := congrArg Fin.val he; simp [i, j] at this
  let x := f (FreeGroup.of i)
  let y := f (FreeGroup.of j)
  have hx : x ≠ 1 := (primitive_image_order f hf hc i i (MulEquiv.refl _)).1
  have hy : y ≠ 1 := (primitive_image_order f hf hc j j (MulEquiv.refl _)).1
  have ho : orderOf y = orderOf x :=
    (primitive_image_order f hf hc j i (MulEquiv.refl _)).2
  let H := Subgroup.closure (f '' otherLetters i)
  have hyH : y ∈ H :=
    Subgroup.subset_closure ⟨FreeGroup.of j,⟨j,hji,rfl⟩,rfl⟩
  have hxy : orderOf (x*y) = orderOf x := basis_image_coset_order f hc i hyH
  have hxy' : orderOf (x*y⁻¹) = orderOf x :=
    basis_image_coset_order f hc i (H.inv_mem hyH)
  have powers (k : ℕ) (hk : x ^ k = 1) :
      y ^ k = 1 ∧ (x*y)^k = 1 ∧ (x*y⁻¹)^k = 1 := by
    have hd : orderOf x ∣ k := orderOf_dvd_of_pow_eq_one hk
    exact ⟨orderOf_dvd_iff_pow_eq_one.mp (ho ▸ hd),
      orderOf_dvd_iff_pow_eq_one.mp (hxy ▸ hd),
      orderOf_dvd_iff_pow_eq_one.mp (hxy' ▸ hd)⟩
  have hgen :
      Subgroup.closure (Set.range (f ∘ (FreeGroup.of : Fin n → FreeGroup (Fin n)))) = ⊤ := by
    have he : FreeGroup.lift (f ∘ FreeGroup.of) = f := by ext a; simp
    rw [← FreeGroup.range_lift_eq_closure, he, MonoidHom.range_eq_top.mpr hf]
  rcases a5_power_types x with ht | ht | ht
  · have ht' : orderOf x = 2 := orderOf_eq_prime ht hx
    have hcomm (a b : Fin n) := involutive_basis_images_commute f hf hc i ht' a b
    apply a5_noncommutative
    intro a b
    let L := Set.range (f ∘ (FreeGroup.of : Fin n → FreeGroup (Fin n)))
    have hcL : L ⊆ Subgroup.centralizer L := by
      rintro _ ⟨r,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨s,rfl⟩
      exact (hcomm s r).eq
    have htop : Subgroup.centralizer L = ⊤ := by
      apply top_unique
      rw [← hgen]
      exact (Subgroup.closure_le _).2 hcL
    have hb : b ∈ Subgroup.centralizer (↑(Subgroup.closure L) : Set A) := by
      rw [Subgroup.centralizer_closure, htop]
      exact Subgroup.mem_top _
    apply (Subgroup.mem_centralizer_iff.mp hb) a
    rw [show Subgroup.closure L = ⊤ from hgen]
    exact Subgroup.mem_top _
  · obtain ⟨hty,hp,hp'⟩ := powers 3 ht
    apply no_redundant_image f hf hc i
    change x ∈ H
    rcases a5_order_three_pairs x y ht hty hp hp' with ha | ha | ha | ha
    · exact (hy ha).elim
    · exact (hx ha).elim
    · exact ha.symm ▸ hyH
    · exact ha.symm ▸ H.pow_mem hyH 2
  · obtain ⟨hty,hp,hp'⟩ := powers 5 ht
    apply no_redundant_image f hf hc i
    change x ∈ H
    rcases a5_order_five_pairs x y ht hty hp hp' with ha | ha | ha | ha | ha | ha
    · exact (hy ha).elim
    · exact (hx ha).elim
    · exact ha.symm ▸ hyH
    · exact ha.symm ▸ H.pow_mem hyH 2
    · exact ha.symm ▸ H.pow_mem hyH 3
    · exact ha.symm ▸ H.pow_mem hyH 4

#print axioms no_a5_characteristic_quotient

end CharacteristicQuotient
