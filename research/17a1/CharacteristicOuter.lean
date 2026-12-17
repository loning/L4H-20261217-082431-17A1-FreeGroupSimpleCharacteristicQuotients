import CharacteristicIrredundance
import Mathlib.GroupTheory.Solvable

namespace CharacteristicQuotient

def innerAutomorphisms (S : Type*) [Group S] : Subgroup (MulAut S) :=
  (MulAut.conj (G := S)).range

instance {S : Type*} [Group S] : (innerAutomorphisms S).Normal where
  conj_mem a ha φ := by
    obtain ⟨s, rfl⟩ := ha
    refine ⟨φ s, ?_⟩
    ext y
    simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]

abbrev OuterAutomorphisms (S : Type*) [Group S] := MulAut S ⧸ innerAutomorphisms S

section
variable {ι S : Type*} [DecidableEq ι] [Group S]
variable (f : FreeGroup ι →* S) (hf : Function.Surjective f) (hc : f.ker.Characteristic)
variable (i : ι)

local notation "H" => Subgroup.closure (f '' otherLetters i)
local notation "x" => f (FreeGroup.of i)

private noncomputable def translate (s : H) : MulAut S :=
  Classical.choose (basis_image_translations f hf hc i s.val s.property).exists

private theorem translation_property (s : H) :
    translate f hf hc i s x = x * s.val ∧ ∀ y ∈ H, translate f hf hc i s y = y :=
  Classical.choose_spec (basis_image_translations f hf hc i s.val s.property).exists

private theorem translation_unique (s : H) (a : MulAut S)
    (ha : a x = x * s.val ∧ ∀ y ∈ H, a y = y) : a = translate f hf hc i s := by
  exact (basis_image_translations f hf hc i s.val s.property).unique
    ha (translation_property f hf hc i s)

/-- Right translations of one basis image, fixing its complementary subgroup pointwise. -/
noncomputable def complementaryTranslation : H →* MulAut S where
  toFun := translate f hf hc i
  map_one' := by
    symm
    apply translation_unique
    simp
  map_mul' s t := by
    symm
    apply translation_unique
    constructor
    · rw [MulAut.mul_apply, (translation_property f hf hc i t).1, map_mul,
        (translation_property f hf hc i s).1, (translation_property f hf hc i s).2 _ t.property]
      exact mul_assoc _ _ _
    · intro y hy
      simp [MulAut.mul_apply, (translation_property f hf hc i t).2 y hy,
        (translation_property f hf hc i s).2 y hy]

/-- A translation acts on the omitted generator by right multiplication. -/
theorem complementaryTranslation_apply (s : H) :
    complementaryTranslation f hf hc i s x = x * s.val :=
  (translation_property f hf hc i s).1

theorem complementaryTranslation_fixes (s : H) {y : S} (hy : y ∈ H) :
    complementaryTranslation f hf hc i s y = y :=
  (translation_property f hf hc i s).2 y hy

theorem complementaryTranslation_injective :
    Function.Injective (complementaryTranslation f hf hc i) := by
  intro s t he
  apply Subtype.ext
  apply mul_left_cancel (a := x)
  rw [← complementaryTranslation_apply f hf hc i s, he,
    complementaryTranslation_apply f hf hc i t]

noncomputable def complementaryOuterTranslation : H →* OuterAutomorphisms S :=
  (QuotientGroup.mk' (innerAutomorphisms S)).comp (complementaryTranslation f hf hc i)

theorem complementaryOuterTranslation_injective
    (hz : Subgroup.centralizer (H : Set S) = ⊥) :
    Function.Injective (complementaryOuterTranslation f hf hc i) := by
  intro s t he
  have hr : (complementaryTranslation f hf hc i s)⁻¹ *
      complementaryTranslation f hf hc i t ∈ innerAutomorphisms S := QuotientGroup.eq.mp he
  obtain ⟨g,hg⟩ := hr
  have hz' : g ∈ Subgroup.centralizer (H : Set S) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hfix : MulAut.conj g y = y := calc
      _ = (complementaryTranslation f hf hc i s)⁻¹
          (complementaryTranslation f hf hc i t y) := DFunLike.congr_fun hg y
      _ = y := by
        rw [complementaryTranslation_fixes f hf hc i t hy, MulAut.inv_apply]
        exact (MulEquiv.symm_apply_eq _).mpr (complementaryTranslation_fixes f hf hc i s hy).symm
    have hy' := congrArg (fun w : S => w * g) hfix
    simpa [mul_assoc, MulAut.conj_apply] using hy'.symm
  rw [hz, Subgroup.mem_bot] at hz'
  apply complementaryTranslation_injective f hf hc i
  apply inv_mul_eq_one.mp
  rw [← hg, hz', map_one]

include hf hc in
theorem complementary_isSolvable [Group.IsSolvable (OuterAutomorphisms S)]
    (hz : Subgroup.centralizer (H : Set S) = ⊥) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (complementaryOuterTranslation_injective f hf hc i hz)

end

#print axioms complementaryOuterTranslation_injective
#print axioms complementary_isSolvable

end CharacteristicQuotient
