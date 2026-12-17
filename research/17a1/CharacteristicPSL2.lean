import CharacteristicSmallCentralizers
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CharacteristicQuotient

private abbrev M₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K

private theorem square_of_trace_zero {K : Type*} [Field K] (a : SL(2,K))
    (h : Matrix.trace (a : M₂ K) = 0) : (a : M₂ K) ^ 2 = -1 := by
  rw [Matrix.trace_fin_two] at h
  have hd : (a : M₂ K) 0 0 * (a : M₂ K) 1 1 -
      (a : M₂ K) 0 1 * (a : M₂ K) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using a.property
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
      Matrix.one_apply, Fin.isValue] <;>
    norm_num
  · linear_combination (a : M₂ K) 0 0 * h - hd
  · linear_combination (a : M₂ K) 0 1 * h
  · linear_combination (a : M₂ K) 1 0 * h
  · linear_combination (a : M₂ K) 1 1 * h - hd

private def project {K : Type*} [Field K] : SL(2,K) →* PSL(2,K) :=
  QuotientGroup.mk' (Subgroup.center (SL(2,K)))

private theorem lift_commute {K : Type*} [Field K] (t a : SL(2,K))
    (ha : project a ^ 2 ≠ 1) (h : Commute (project t) (project a)) :
    Commute (t : M₂ K) (a : M₂ K) := by
  have h' : project (t*a) = project (a*t) := by simpa only [map_mul] using h.eq
  obtain ⟨z,hz,hz_eq⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center (SL(2,K)))).mp h'
  obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  have hr' : r ^ 2 = 1 := by simpa using hr
  have hm : ((t : M₂ K) * (a : M₂ K)) * Matrix.scalar (Fin 2) r =
      (a : M₂ K) * (t : M₂ K) := by
    simpa only [← he, coe_mul] using congrArg Subtype.val hz_eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr'.trans (one_pow _).symm) with rfl | hrneg
  · exact show (t : M₂ K) * (a : M₂ K) = (a : M₂ K) * (t : M₂ K) by simpa using hm
  have scalarNeg : Matrix.scalar (Fin 2) (-1 : K) = (-1 : M₂ K) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have htneg : (a : M₂ K) * (t : M₂ K) = -((t : M₂ K) * (a : M₂ K)) := by
    simpa only [hrneg, scalarNeg, mul_neg, mul_one] using hm.symm
  have htconj : (t⁻¹ : SL(2,K)).val * (a : M₂ K) * (t : M₂ K) = -(a : M₂ K) := by
    rw [mul_assoc, htneg, mul_neg, ← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]
  by_cases hrone : (-1 : K) = 1
  · exact show (t : M₂ K) * (a : M₂ K) = (a : M₂ K) * (t : M₂ K) by
      simpa [hrneg, hrone] using hm
  have hztrace : Matrix.trace (a : M₂ K) = 0 := by
    have hs := congrArg Matrix.trace htconj
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← coe_mul, mul_inv_cancel, coe_one, one_mul,
      Matrix.trace_neg] at hs
    have h2 : (2 : K) ≠ 0 := by
      intro htwo
      apply hrone
      have h12 : (1 : K) + 1 = 0 := by simpa only [one_add_one_eq_two] using htwo
      exact (eq_neg_of_add_eq_zero_left h12).symm
    apply (mul_eq_zero.mp (_ : (2 : K) * Matrix.trace (a : M₂ K) = 0)).resolve_left h2
    rw [two_mul]
    calc
      _ = -Matrix.trace (a : M₂ K) + Matrix.trace (a : M₂ K) := congrArg (· + _) hs
      _ = 0 := neg_add_cancel _
  exfalso
  apply ha
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨-1, by norm_num, by
    rw [coe_pow, square_of_trace_zero a hztrace]
    exact scalarNeg⟩

private theorem commute_of_nonzero_upper {K : Type*} [Field K] {t a b : M₂ K}
    (hnz : t 0 1 ≠ 0) (ha : Commute t a) (hb : Commute t b) : Commute a b := by
  have hentry {u v : M₂ K} (h : Commute u v) (i j : Fin 2) :=
    congrArg (fun c : M₂ K => c i j) h.eq
  have a00 := hentry ha 0 0
  have a01 := hentry ha 0 1
  have b00 := hentry hb 0 0
  have b01 := hentry hb 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 b00 b01
  show a * b = b * a
  ext i j
  apply (mul_left_cancel₀ hnz)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · change t 0 1 * (a 0 0 * b 0 0 + a 0 1 * b 1 0) =
        t 0 1 * (b 0 0 * a 0 0 + b 0 1 * a 1 0)
    linear_combination a 0 1 * b00 - b 0 1 * a00
  · change t 0 1 * (a 0 0 * b 0 1 + a 0 1 * b 1 1) =
        t 0 1 * (b 0 0 * a 0 1 + b 0 1 * a 1 1)
    linear_combination a 0 1 * b01 - b 0 1 * a01
  · apply (mul_left_cancel₀ hnz)
    change t 0 1 * (t 0 1 * (a 1 0 * b 0 0 + a 1 1 * b 1 0)) =
      t 0 1 * (t 0 1 * (b 1 0 * a 0 0 + b 1 1 * a 1 0))
    linear_combination t 0 1 * (-a 1 0 * b01 + b 1 0 * a01) -
      (t 0 0 - t 1 1) * (a 0 1 * b00 - b 0 1 * a00)
  · change t 0 1 * (a 1 0 * b 0 1 + a 1 1 * b 1 1) =
        t 0 1 * (b 1 0 * a 0 1 + b 1 1 * a 1 1)
    linear_combination b 0 1 * a00 - a 0 1 * b00

private theorem commute_of_nonscalar {K : Type*} [Field K] {t a b : M₂ K}
    (hn : ∀ r : K, Matrix.scalar (Fin 2) r ≠ t) (ha : Commute t a) (hb : Commute t b) :
    Commute a b := by
  by_cases hu : t 0 1 = 0
  · by_cases hl : t 1 0 = 0
    · have hd : t 0 0 - t 1 1 ≠ 0 := by
        intro h
        apply hn (t 0 0)
        have he := sub_eq_zero.mp h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hu, hl, he]
      have offdiag {u : M₂ K} (h : Commute t u) : u 0 1 = 0 ∧ u 1 0 = 0 := by
        have h₀ := congrArg (fun c : M₂ K => c 0 1) h.eq
        have h₁ := congrArg (fun c : M₂ K => c 1 0) h.eq
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hu, hl, zero_mul, mul_zero, add_zero,
          zero_add] at h₀ h₁
        constructor <;> apply (mul_eq_zero.mp (_ : (t 0 0 - t 1 1) * _ = 0)).resolve_left hd
        · linear_combination h₀
        · linear_combination -h₁
      obtain ⟨ha01,ha10⟩ := offdiag ha
      obtain ⟨hb01,hb10⟩ := offdiag hb
      show a*b = b*a
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
        ha01,ha10,hb01,hb10,mul_comm]
    · have haT : Commute tᵀ aᵀ := by
        exact show tᵀ * aᵀ = aᵀ * tᵀ by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose ha.eq.symm
      have hbT : Commute tᵀ bᵀ := by
        exact show tᵀ * bᵀ = bᵀ * tᵀ by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hb.eq.symm
      have hc : Commute aᵀ bᵀ := commute_of_nonzero_upper hl haT hbT
      exact show a*b = b*a by simpa [← Matrix.transpose_mul] using congrArg Matrix.transpose hc.eq.symm
  · exact commute_of_nonzero_upper hu ha hb

/-- Two projective elements whose squares are nonidentity commute if a common
nonidentity projective element centralizes them. -/
theorem psl2_noninvolution_centralizers {K : Type*} [Field K]
    {t a b : PSL(2,K)} (ht : t ≠ 1) (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1)
    (hta : Commute t a) (htb : Commute t b) : Commute a b := by
  have hs : Function.Surjective (project (K := K)) := QuotientGroup.mk'_surjective _
  obtain ⟨T,rfl⟩ := hs t
  obtain ⟨A,rfl⟩ := hs a
  obtain ⟨B,rfl⟩ := hs b
  have hT : ∀ r : K, Matrix.scalar (Fin 2) r ≠ (T : M₂ K) := by
    intro r hr
    apply ht
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨r, ?_, hr⟩
    have he := T.property
    rw [← hr] at he
    simpa [Matrix.scalar, Matrix.det_diagonal, Finset.prod_const] using he
  have hab := commute_of_nonscalar hT (lift_commute T A ha hta) (lift_commute T B hb htb)
  exact (show Commute A B from Subtype.ext hab.eq).map project

private theorem psl2_noncommutative {K : Type*} [Field K] :
    ¬ IsMulCommutative PSL(2,K) := by
  intro hc
  let _ : IsMulCommutative PSL(2,K) := hc
  let u : SL(2,K) := ⟨!![1,1;0,1], by simp [Matrix.det_fin_two_of]⟩
  let v : SL(2,K) := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two_of]⟩
  have eq : project (u*v) = project (v*u) := by
    simp only [map_mul]
    exact mul_comm' _ _
  obtain ⟨z, hz, hz_eq⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center (SL(2,K)))).mp eq
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  have hm : (!![1,1;0,1] : M₂ K) * !![1,0;1,1] * Matrix.scalar (Fin 2) r =
      !![1,0;1,1] * (!![1,1;0,1] : M₂ K) := by
    have h := congrArg Subtype.val hz_eq
    rw [coe_mul, coe_mul, coe_mul, ← hr] at h
    exact h
  have h01 := congrArg (fun m : M₂ K => m 0 1) hm
  have h00 := congrArg (fun m : M₂ K => m 0 0) hm
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h01 h00
  rw [h01, mul_one] at h00
  exact one_ne_zero (add_left_cancel (h00.trans (add_zero 1).symm))

theorem no_psl2_characteristic_quotient {K : Type*} [Field K]
    [IsMulCommutative (OuterAutomorphisms PSL(2,K))]
    {n : ℕ} (hn : 3 ≤ n)
    (f : FreeGroup (Fin n) →* PSL(2,K)) (hf : Function.Surjective f) :
    ¬ f.ker.Characteristic := by
  have : Nontrivial PSL(2,K) := by
    rcases subsingleton_or_nontrivial PSL(2,K) with h | h
    · exfalso
      apply psl2_noncommutative (K := K)
      exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    · exact h
  exact no_characteristic_quotient_of_noninvolution_centralizers psl2_noncommutative
    psl2_noninvolution_centralizers hn f hf

#print axioms psl2_noninvolution_centralizers
#print axioms no_psl2_characteristic_quotient

end CharacteristicQuotient
