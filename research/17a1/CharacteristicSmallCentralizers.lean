import CharacteristicOuter

namespace CharacteristicQuotient

/-- For a group with abelian outer automorphisms, a nontrivial element centralizing
two noncommuting basis images of order greater than two is necessary in rank at least three. -/
theorem no_characteristic_quotient_of_noninvolution_centralizers
    {S : Type*} [Group S] [Nontrivial S] [IsMulCommutative (OuterAutomorphisms S)]
    (hnc : ¬ IsMulCommutative S)
    (centralizerComm : ∀ {t a b : S}, t ≠ 1 → a ^ 2 ≠ 1 → b ^ 2 ≠ 1 →
      Commute t a → Commute t b → Commute a b)
    {n : ℕ} (hn : 3 ≤ n) (f : FreeGroup (Fin n) →* S)
    (hf : Function.Surjective f) : ¬ f.ker.Characteristic := by
  classical
  intro hc
  let img (i : Fin n) := f (FreeGroup.of i)
  have hgen : Subgroup.closure (Set.range img) = ⊤ := by
    have he : Set.range img = f '' (Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))) :=
      Set.range_comp f FreeGroup.of
    rw [he, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hf]
  have existsBad : ∃ i j, ¬ Commute (img i) (img j) := by
    by_contra! h
    have hr : (Set.range img).Pairwise Commute := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
      exact h i j
    have htop := hgen ▸ Subgroup.isMulCommutative_closure hr
    apply hnc
    let _ : IsMulCommutative (⊤ : Subgroup S) := htop
    exact ⟨⟨fun a b =>
      congrArg Subtype.val (mul_comm' (⟨a,trivial⟩ : (⊤ : Subgroup S)) ⟨b,trivial⟩)⟩⟩
  obtain ⟨i,j,hij⟩ := existsBad
  have hiNe : i ≠ j := fun h => hij (h ▸ Commute.refl _)
  have hiPow (k : Fin n) : img k ^ 2 ≠ 1 := by
    intro h
    have h₁ : img k ≠ 1 := (primitive_image_order f hf hc k k (MulEquiv.refl _)).1
    have h₂ : orderOf (img k) = 2 := by
      have hd := orderOf_dvd_of_pow_eq_one h
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h₀ | h₀
      · exact (h₁ (orderOf_eq_one_iff.mp h₀)).elim
      · exact h₀
    exact hij (involutive_basis_images_commute f hf hc k h₂ i j)
  have hthird : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    let J : Finset (Fin n) := {i,j}
    have hJ : J.card = 2 := by simp [J, hiNe]
    have hlt : J.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [hJ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, by simpa [J, not_or] using hk⟩
  obtain ⟨k,hki,hkj⟩ := hthird
  let H := Subgroup.closure (f '' otherLetters k)
  have memH (l : Fin n) (hl : l ≠ k) : img l ∈ H :=
    Subgroup.subset_closure ⟨_,⟨l,hl,rfl⟩,rfl⟩
  have hz : Subgroup.centralizer (H : Set S) = ⊥ := by
    apply le_antisymm _ bot_le
    intro t ht
    by_contra h
    apply hij
    apply centralizerComm (fun he => h (Subgroup.mem_bot.mpr he)) (hiPow i) (hiPow j)
    · exact (Subgroup.mem_centralizer_iff.mp ht _ (memH i hki.symm)).symm
    · exact (Subgroup.mem_centralizer_iff.mp ht _ (memH j hkj.symm)).symm
  let gi : H := ⟨img i, memH i hki.symm⟩
  let gj : H := ⟨img j, memH j hkj.symm⟩
  let e := complementaryOuterTranslation f hf hc k
  have hmul : gi * gj = gj * gi := by
    apply complementaryOuterTranslation_injective f hf hc k hz
    change e (gi * gj) = e (gj * gi)
    simp only [map_mul]
    exact mul_comm' _ _
  exact hij (congrArg Subtype.val hmul)

#print axioms no_characteristic_quotient_of_noninvolution_centralizers

end CharacteristicQuotient
