import Target
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace CharacteristicQuotient

/-- The free generators indexed outside the singled-out index. -/
def otherLetters {ι : Type*} (i : ι) : Set (FreeGroup ι) :=
  FreeGroup.of '' {j : ι | j ≠ i}

private def translateLetter {ι : Type*} [DecidableEq ι] (i : ι)
    (w : FreeGroup ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift fun j => if j = i then FreeGroup.of i * w else FreeGroup.of j

private theorem translate_fixes_other_closure {ι : Type*} [DecidableEq ι] (i : ι)
    (w : FreeGroup ι) {x : FreeGroup ι} (hx : x ∈ Subgroup.closure (otherLetters i)) :
    translateLetter i w x = x := by
  apply MonoidHom.eqOn_closure (g := MonoidHom.id _) _ hx
  rintro _ ⟨j,hj,rfl⟩
  change j ≠ i at hj
  simp [translateLetter, hj]

private def translation {ι : Type*} [DecidableEq ι] {i : ι} {w : FreeGroup ι}
    (hw : w ∈ Subgroup.closure (otherLetters i)) : FreeGroup ι ≃* FreeGroup ι where
  toFun := translateLetter i w
  invFun := translateLetter i w⁻¹
  left_inv x := by
    have hh : (translateLetter i w⁻¹).comp (translateLetter i w) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      by_cases hj : j = i
      · subst j
        simp only [MonoidHom.comp_apply, translateLetter, FreeGroup.lift_apply_of, ite_eq_left,
          map_mul, MonoidHom.id_apply]
        simpa [translateLetter] using
          (congrArg (fun z => FreeGroup.of i * w⁻¹ * z)
            (translate_fixes_other_closure i w⁻¹ hw)).trans (by simp [mul_assoc])
      · simp [translateLetter, hj]
    exact DFunLike.congr_fun hh x
  right_inv x := by
    have hh : (translateLetter i w).comp (translateLetter i w⁻¹) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      by_cases hj : j = i
      · subst j
        simp only [MonoidHom.comp_apply, translateLetter, FreeGroup.lift_apply_of, ite_eq_left,
          map_mul, MonoidHom.id_apply]
        simpa [translateLetter] using
          (congrArg (fun z => FreeGroup.of i * w * z)
            (translate_fixes_other_closure i w ((Subgroup.closure (otherLetters i)).inv_mem hw))).trans
              (by simp [mul_assoc])
      · simp [translateLetter, hj]
    exact DFunLike.congr_fun hh x
  map_mul' := (translateLetter i w).map_mul

/-- A nontrivial quotient with characteristic kernel has no redundant image of a free generator. -/
theorem no_redundant_image {ι S : Type*} [DecidableEq ι] [Group S] [Nontrivial S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i : ι) :
    f (FreeGroup.of i) ∉ Subgroup.closure (f '' otherLetters i) := by
  intro hred
  let H := Subgroup.closure (otherLetters i)
  have htop : H.map f = ⊤ := by
    have hcontain : Set.range (f ∘ (FreeGroup.of : ι → FreeGroup ι)) ⊆ H.map f := by
      rintro _ ⟨j,rfl⟩
      by_cases hj : j = i
      · subst j
        rwa [MonoidHom.map_closure]
      · exact ⟨FreeGroup.of j, Subgroup.subset_closure ⟨j,hj,rfl⟩, rfl⟩
    apply top_unique
    apply le_trans _ ((Subgroup.closure_le _).2 hcontain)
    have hfl : FreeGroup.lift (f ∘ FreeGroup.of) = f := by
      apply FreeGroup.ext_hom
      intro j
      simp
    rw [← FreeGroup.range_lift_eq_closure, hfl, MonoidHom.range_eq_top.mpr hf]
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have hex : s ∈ H.map f := htop.symm ▸ Subgroup.mem_top s
  obtain ⟨w,hw,hws⟩ := hex
  rw [← MonoidHom.map_closure] at hred
  obtain ⟨v,hv,hvi⟩ := hred
  let φ := translation hw
  have hvfix : φ v = v := translate_fixes_other_closure i w hv
  have hmem : FreeGroup.of i * v⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hvi, mul_inv_cancel]
  have hmem' := (Subgroup.characteristic_iff_le_comap.mp hc φ) hmem
  change f (φ (FreeGroup.of i * v⁻¹)) = 1 at hmem'
  have hshift : φ (FreeGroup.of i) = FreeGroup.of i * w := by
    change translateLetter i w (FreeGroup.of i) = FreeGroup.of i * w
    simp [translateLetter]
  rw [map_mul, map_inv, hshift, hvfix, map_mul, map_inv, map_mul, hvi, hws] at hmem'
  apply hs
  calc
    s = (f (FreeGroup.of i))⁻¹ * (f (FreeGroup.of i) * s * (f (FreeGroup.of i))⁻¹) *
        f (FreeGroup.of i) := by simp [mul_assoc]
    _ = 1 := by simp [hmem']

#print axioms no_redundant_image

/-- An automorphism that preserves the kernel preserves the order of every image. -/
theorem order_preserved {G S : Type*} [Group G] [Group S]
    (f : G →* S) (hc : f.ker.Characteristic) (φ : G ≃* G) (x : G) :
    orderOf (f (φ x)) = orderOf (f x) := by
  have hpres (y : G) : f (φ y) = 1 ↔ f y = 1 := by
    change y ∈ f.ker.comap φ.toMonoidHom ↔ y ∈ f.ker
    rw [hc.fixed φ]
  have hpow (n : ℕ) : f (φ x) ^ n = 1 ↔ f x ^ n = 1 := by
    simpa only [map_pow] using hpres (x ^ n)
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((hpow _).mpr (pow_orderOf_eq_one _)))
    (orderOf_dvd_of_pow_eq_one ((hpow _).mp (pow_orderOf_eq_one _)))

/-- A characteristic kernel forces a common image order on the set of primitive elements. -/
theorem primitive_image_order {ι S : Type*} [DecidableEq ι] [Group S] [Nontrivial S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i j : ι) (φ : FreeGroup ι ≃* FreeGroup ι) :
    f (φ (FreeGroup.of i)) ≠ 1 ∧
    orderOf (f (φ (FreeGroup.of i))) = orderOf (f (FreeGroup.of j)) := by
  have hi : f (FreeGroup.of i) ≠ 1 := by
    intro h
    exact no_redundant_image f hf hc i (h ▸ (Subgroup.closure _).one_mem)
  have hn : f (φ (FreeGroup.of i)) ≠ 1 := by
    intro h
    have hm : FreeGroup.of i ∈ f.ker.comap φ.toMonoidHom := MonoidHom.mem_ker.mpr h
    rw [hc.fixed φ] at hm
    exact hi (MonoidHom.mem_ker.mp hm)
  refine ⟨hn, (order_preserved f hc φ _).trans ?_⟩
  have he := order_preserved f hc (FreeGroup.freeGroupCongr (Equiv.swap i j)) (FreeGroup.of i)
  rw [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, Equiv.swap_apply_left] at he
  exact he.symm

/-- The coset of a basis image modulo the subgroup generated by the other images has
constant element order. -/
theorem basis_image_coset_order {ι S : Type*} [DecidableEq ι] [Group S]
    (f : FreeGroup ι →* S) (hc : f.ker.Characteristic) (i : ι) {s : S}
    (hs : s ∈ Subgroup.closure (f '' otherLetters i)) :
    orderOf (f (FreeGroup.of i) * s) = orderOf (f (FreeGroup.of i)) := by
  rw [← MonoidHom.map_closure] at hs
  obtain ⟨w,hw,rfl⟩ := hs
  have h := order_preserved f hc (translation hw) (FreeGroup.of i)
  change orderOf (f (translateLetter i w (FreeGroup.of i))) = _ at h
  simpa [translateLetter] using h

#print axioms primitive_image_order
#print axioms basis_image_coset_order

/-- If a quotient with characteristic kernel has a basis image of order two, the
basis images commute pairwise because their pairwise products also square to one. -/
theorem involutive_basis_images_commute {ι S : Type*} [DecidableEq ι]
    [Group S] [Nontrivial S] (f : FreeGroup ι →* S) (hf : Function.Surjective f)
    (hc : f.ker.Characteristic) (i₀ : ι) (h₂ : orderOf (f (FreeGroup.of i₀)) = 2)
    (i j : ι) : Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  have power (a : ι) : f (FreeGroup.of a) ^ 2 = 1 := by
    have eq := (primitive_image_order f hf hc a i₀ (MulEquiv.refl _)).2
    have hp := pow_orderOf_eq_one (f (FreeGroup.of a))
    rw [show orderOf (f (FreeGroup.of a)) = 2 from eq.trans h₂] at hp
    exact hp
  have hm : f (FreeGroup.of j) ∈ Subgroup.closure (f '' otherLetters i) :=
    Subgroup.subset_closure ⟨FreeGroup.of j, ⟨j,Ne.symm hij,rfl⟩, rfl⟩
  have hp := pow_orderOf_eq_one (f (FreeGroup.of i) * f (FreeGroup.of j))
  have hi : orderOf (f (FreeGroup.of i)) = 2 :=
    (primitive_image_order f hf hc i i₀ (MulEquiv.refl _)).2.trans h₂
  rw [basis_image_coset_order f hc i hm, hi] at hp
  have involution {x : S} (h : x ^ 2 = 1) : x⁻¹ = x :=
    (mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using h))
  change f (FreeGroup.of i) * f (FreeGroup.of j) = f (FreeGroup.of j) * f (FreeGroup.of i)
  have h := involution hp
  rw [mul_inv_rev, involution (power j), involution (power i)] at h
  exact h.symm

/-- Rank at least two has no simple cyclic characteristic quotient. -/
theorem no_cyclic_quotient {n : ℕ} (hn : 2 ≤ n) {S : Type*}
    [Group S] [IsSimpleGroup S] [IsCyclic S]
    (f : FreeGroup (Fin n) →* S) (hf : Function.Surjective f) : ¬ f.ker.Characteristic := by
  intro hc
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro he; have := congrArg Fin.val he; simp [i, j] at this
  have hj : f (FreeGroup.of j) ≠ 1 :=
    (primitive_image_order f hf hc j j (MulEquiv.refl _)).1
  let _ : CommGroup S := IsCyclic.commGroup
  have hz : Subgroup.zpowers (f (FreeGroup.of j)) = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left (Subgroup.zpowers_ne_bot.mpr hj)
  have hle : Subgroup.zpowers (f (FreeGroup.of j)) ≤ Subgroup.closure (f '' otherLetters i) := by
    apply Subgroup.zpowers_le.mpr
    exact Subgroup.subset_closure ⟨FreeGroup.of j,⟨j,hji,rfl⟩,rfl⟩
  rw [hz] at hle
  exact no_redundant_image f hf hc i (hle (Subgroup.mem_top _))

#print axioms involutive_basis_images_commute
#print axioms no_cyclic_quotient

private theorem quotient_automorphism {G S : Type*} [Group G] [Group S]
    (f : G →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (φ : G ≃* G) : ∃ ψ : MulAut S, ∀ x : G, ψ (f x) = f (φ x) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let a := QuotientGroup.congr f.ker f.ker φ ((Subgroup.characteristic_iff_map_eq.mp hc) φ)
  refine ⟨(e.symm.trans a).trans e, fun x => ?_⟩
  change e (a (e.symm (f x))) = f (φ x)
  have he (y : G) : e (QuotientGroup.mk y) = f y := rfl
  rw [← he x, e.symm_apply_apply]
  change e (QuotientGroup.mk (φ x)) = f (φ x)
  exact he (φ x)

/-- Every right translation of the omitted generator by another generated element
is realized by a quotient automorphism fixing the other images pointwise. -/
theorem basis_image_translations {ι S : Type*} [DecidableEq ι] [Group S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i : ι) (s : S) (hs : s ∈ Subgroup.closure (f '' otherLetters i)) :
    ∃! ψ : MulAut S,
      ψ (f (FreeGroup.of i)) = f (FreeGroup.of i) * s ∧
        ∀ y ∈ Subgroup.closure (f '' otherLetters i), ψ y = y := by
  rw [← MonoidHom.map_closure] at hs
  obtain ⟨w,hw,rfl⟩ := hs
  obtain ⟨ψ,hψ⟩ := quotient_automorphism f hf hc (translation hw)
  have hψi : ψ (f (FreeGroup.of i)) = f (FreeGroup.of i) * f w := by
    rw [hψ]
    change f (translateLetter i w (FreeGroup.of i)) = _
    simp [translateLetter]
  have hψfix (y : S) (hy : y ∈ Subgroup.closure (f '' otherLetters i)) : ψ y = y := by
    rw [← MonoidHom.map_closure] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    rw [hψ]
    change f (translateLetter i w v) = f v
    rw [translate_fixes_other_closure i w hv]
  refine ⟨ψ,⟨hψi,hψfix⟩,?_⟩
  rintro a ⟨ha, hfix⟩
  have he : a.toMonoidHom.comp f = ψ.toMonoidHom.comp f := by
    apply FreeGroup.ext_hom
    intro j
    change a (f (FreeGroup.of j)) = ψ (f (FreeGroup.of j))
    by_cases hj : j = i
    · subst j
      exact ha.trans hψi.symm
    · have hm : f (FreeGroup.of j) ∈ Subgroup.closure (f '' otherLetters i) :=
        Subgroup.subset_closure ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact (hfix _ hm).trans (hψfix _ hm).symm
  ext y
  obtain ⟨x,rfl⟩ := hf y
  exact DFunLike.congr_fun he x

#print axioms basis_image_translations

/-- For a characteristic kernel, a basis image may conjugate an element of the
subgroup generated by its complementary basis images back into that subgroup
only when that element is central there. -/
theorem basis_image_conjugate_intersection {ι S : Type*} [DecidableEq ι] [Group S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i : ι) {u : S}
    (hu : u ∈ Subgroup.closure (f '' otherLetters i))
    (hconj : f (FreeGroup.of i) * u * (f (FreeGroup.of i))⁻¹ ∈
      Subgroup.closure (f '' otherLetters i)) :
    u ∈ Subgroup.centralizer (↑(Subgroup.closure (f '' otherLetters i)) : Set S) := by
  let x := f (FreeGroup.of i)
  let H := Subgroup.closure (f '' otherLetters i)
  apply Subgroup.mem_centralizer_iff.mpr
  intro v hv
  obtain ⟨φ,⟨hφ,hfix⟩,_⟩ := basis_image_translations f hf hc i v hv
  change φ x = x*v at hφ
  have h := hfix _ hconj
  change φ (x*u*x⁻¹) = x*u*x⁻¹ at h
  rw [map_mul, map_mul, map_inv, hfix _ hu, hφ, mul_inv_rev] at h
  have cancelX : v*u*v⁻¹ = u := by
    have he := congrArg (fun a => x⁻¹ * a * x) h
    simpa [mul_assoc] using he
  have he := congrArg (fun a => a*v) cancelX
  simpa [mul_assoc] using he

#print axioms basis_image_conjugate_intersection

/-- If the complementary basis subgroup is centerless, its left and right
translates of the omitted image have a unique pair of multipliers. -/
theorem basis_image_double_coset_injective {ι S : Type*} [DecidableEq ι] [Group S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i : ι) (hz : Subgroup.center (Subgroup.closure (f '' otherLetters i)) = ⊥) :
    let H := Subgroup.closure (f '' otherLetters i)
    Function.Injective (fun p : H × H => (p.1 : S) * f (FreeGroup.of i) * (p.2 : S)) := by
  let H := Subgroup.closure (f '' otherLetters i)
  let x := f (FreeGroup.of i)
  change Function.Injective (fun p : H × H => (p.1 : S) * x * (p.2 : S))
  rintro ⟨a,b⟩ ⟨c,d⟩ (h : (a : S)*x*(b : S) = (c : S)*x*(d : S))
  let u : H := b*d⁻¹
  have hconj : x*(u : S)*x⁻¹ = (a : S)⁻¹*(c : S) := by
    have he := congrArg (fun v : S => (a : S)⁻¹*v*(d : S)⁻¹*x⁻¹) h
    simpa [u, mul_assoc] using he
  have hmem : x*(u : S)*x⁻¹ ∈ H := hconj ▸ H.mul_mem (H.inv_mem a.property) c.property
  have hc' := basis_image_conjugate_intersection f hf hc i u.property hmem
  have hu : u ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp hc' v.val v.property
  rw [hz, Subgroup.mem_bot] at hu
  have hbd : b = d := by
    change b*d⁻¹ = 1 at hu
    exact mul_inv_eq_one.mp hu
  subst d
  have hax : (a : S)*x = (c : S)*x := mul_right_cancel h
  exact Prod.ext (Subtype.ext (mul_right_cancel hax)) rfl

theorem basis_image_subgroup_square_bound {ι S : Type*} [DecidableEq ι] [Group S]
    [Finite S] (f : FreeGroup ι →* S) (hf : Function.Surjective f)
    (hc : f.ker.Characteristic) (i : ι)
    (hz : Subgroup.center (Subgroup.closure (f '' otherLetters i)) = ⊥) :
    Nat.card (Subgroup.closure (f '' otherLetters i)) ^ 2 ≤ Nat.card S := by
  have h := Nat.card_le_card_of_injective _
    (basis_image_double_coset_injective f hf hc i hz)
  rwa [Nat.card_prod, ← pow_two] at h

#print axioms basis_image_subgroup_square_bound

/-- A centerless complementary subgroup and the double coset of the omitted
basis image are disjoint, giving a lower bound for the size of the quotient. -/
theorem basis_image_subgroup_size_bound {ι S : Type*} [DecidableEq ι] [Group S]
    [Finite S] [Nontrivial S] (f : FreeGroup ι →* S) (hf : Function.Surjective f)
    (hc : f.ker.Characteristic) (i : ι)
    (hz : Subgroup.center (Subgroup.closure (f '' otherLetters i)) = ⊥) :
    let H := Subgroup.closure (f '' otherLetters i)
    Nat.card H + Nat.card H ^ 2 ≤ Nat.card S := by
  let H := Subgroup.closure (f '' otherLetters i)
  let x := f (FreeGroup.of i)
  have hx : x ∉ H := no_redundant_image f hf hc i
  let e : H ⊕ (H × H) → S
    | .inl a => a
    | .inr p => (p.1 : S)*x*(p.2 : S)
  have he : Function.Injective e := by
    have disjoint (a b c : H) (h : (a : S) = (b : S)*x*(c : S)) : False := by
      have h' : x = (b : S)⁻¹ * (a : S) * (c : S)⁻¹ := by
        rw [h]
        simp [mul_assoc]
      exact hx (h'.symm ▸ H.mul_mem (H.mul_mem (H.inv_mem b.property) a.property)
        (H.inv_mem c.property))
    intro p r h
    cases p with
    | inl a =>
      cases r with
      | inl b => exact congrArg Sum.inl (Subtype.ext h)
      | inr b => exact (disjoint a b.1 b.2 h).elim
    | inr a =>
      cases r with
      | inl b => exact (disjoint b a.1 a.2 h.symm).elim
      | inr b => exact congrArg Sum.inr (basis_image_double_coset_injective f hf hc i hz h)
  have hcard := Nat.card_le_card_of_injective e he
  rw [Nat.card_sum, Nat.card_prod, ← pow_two] at hcard
  exact hcard

#print axioms basis_image_subgroup_size_bound

/-- When the complementary subgroup has trivial centralizer in the quotient,
its translations give different cosets modulo inner automorphisms. -/
theorem basis_image_outer_index_bound {ι S : Type*} [DecidableEq ι] [Group S] [Finite S]
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
    (i : ι) (hz : Subgroup.centralizer
      (↑(Subgroup.closure (f '' otherLetters i)) : Set S) = ⊥) :
    Nat.card (Subgroup.closure (f '' otherLetters i)) ≤
      Nat.card (MulAut S ⧸ (MulAut.conj (G := S)).range) := by
  classical
  let H := Subgroup.closure (f '' otherLetters i)
  let x := f (FreeGroup.of i)
  let I := (MulAut.conj (G := S)).range
  have existsTranslation (s : H) :
      ∃ ψ : MulAut S, ψ x = x*s.val ∧ ∀ y ∈ H, ψ y = y :=
    (basis_image_translations f hf hc i s.val s.property).exists
  choose ψ prop using existsTranslation
  let e (s : H) : MulAut S ⧸ I := QuotientGroup.mk (ψ s)
  have hinj : Function.Injective e := by
    intro s t he
    have hr : (ψ s)⁻¹ * ψ t ∈ I := QuotientGroup.eq.mp he
    obtain ⟨g,hg⟩ := hr
    have hz' : g ∈ Subgroup.centralizer (H : Set S) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hfix : MulAut.conj g y = y := calc
        _ = (ψ s)⁻¹ (ψ t y) := DFunLike.congr_fun hg y
        _ = y := by
          rw [(prop t).2 y hy, MulAut.inv_apply]
          exact (MulEquiv.symm_apply_eq _).mpr ((prop s).2 y hy).symm
      have he' := congrArg (fun w : S => w*g) hfix
      simpa [mul_assoc] using he'.symm
    rw [hz, Subgroup.mem_bot] at hz'
    have hab : ψ s = ψ t := by
      apply inv_mul_eq_one.mp
      rw [← hg, hz', map_one]
    apply Subtype.ext
    exact mul_left_cancel ((prop s).1.symm.trans ((DFunLike.congr_fun hab x).trans (prop t).1))
  let _ : Finite (MulAut S) :=
    Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  change Nat.card H ≤ Nat.card (MulAut S ⧸ I)
  exact Nat.card_le_card_of_injective e hinj

#print axioms basis_image_outer_index_bound

end CharacteristicQuotient
