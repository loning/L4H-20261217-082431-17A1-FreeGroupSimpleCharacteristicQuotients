import CharacteristicIrredundance
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic

namespace CharacteristicQuotient

private abbrev S := Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)

private theorem sl33_center : Subgroup.center S = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨r, hr, hm⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  have hpow : r ^ 3 = 1 := by simpa using hr
  have roots : ∀ r : ZMod 3, r ^ 3 = 1 → r = 1 := by decide +kernel
  have hr' : r = 1 := roots r hpow
  subst r
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  simpa using hm.symm

def psl33EquivSL33 :
    Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3) ≃* S :=
  (QuotientGroup.quotientMulEquivOfEq sl33_center).trans QuotientGroup.quotientBot

/-- The necessary condition on each third generator and its two complementary images. -/
def constantOrderCoset {G : Type*} [Group G] (a b c : G) : Prop :=
  ∀ h ∈ Subgroup.closure ({b,c} : Set G), orderOf (a*h) = orderOf a

theorem no_characteristic_quotient_of_no_order_triple {G : Type*} [Group G] [Nontrivial G]
    (noTriple : ∀ a b c : G, a ≠ 1 → orderOf a = orderOf b → orderOf a = orderOf c →
      constantOrderCoset a b c → constantOrderCoset b a c → constantOrderCoset c a b → False)
    {n : ℕ} (hn : 3 ≤ n) (f : FreeGroup (Fin n) →* G)
    (hf : Function.Surjective f) : ¬ f.ker.Characteristic := by
  intro hc
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
  have hjk : j ≠ k := by intro he; have := congrArg Fin.val he; simp [j,k] at this
  have hik : i ≠ k := by intro he; have := congrArg Fin.val he; simp [i,k] at this
  have horder (a b : Fin n) := primitive_image_order f hf hc a b (MulEquiv.refl _)
  have hcoset {a b c : Fin n} (hba : b ≠ a) (hca : c ≠ a) :
      constantOrderCoset (f (FreeGroup.of a)) (f (FreeGroup.of b)) (f (FreeGroup.of c)) := by
    intro h hh
    apply basis_image_coset_order f hc a
    apply Subgroup.closure_mono _ hh
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨_,⟨b,hba,rfl⟩,rfl⟩
    · exact ⟨_,⟨c,hca,rfl⟩,rfl⟩
  exact noTriple _ _ _ (horder i i).1 (horder i j).2 (horder i k).2
    (hcoset (Ne.symm hij) (Ne.symm hik)) (hcoset hij (Ne.symm hjk)) (hcoset hik hjk)

#print axioms no_characteristic_quotient_of_no_order_triple

end CharacteristicQuotient
