import OuterIntegral

open scoped BigOperators ComplexOrder
open Set MeasureTheory Real

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ} {κ : Type*} [Fintype κ]

lemma weightedKernel_integrable_open (P Q : SpectralState d) (p : ℝ) (hp : 0 < p) :
    IntegrableOn (fun t => (1-t)*powerKernel P Q p t) (Ioo 0 1) :=
  (weightedKernel_integrable P Q p hp).1.mono_set Ioo_subset_Ioc_self

lemma divergence_integral_open (P Q : SpectralState d) (q : ℝ) (hq : 1 < q) :
    divergence q P Q = (q-1)* ∫ t in Ioo (0:ℝ) 1, (1-t)*powerKernel P Q (q-1) t := by
  rw [divergence_integral P Q q hq,intervalIntegral.integral_of_le zero_le_one]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

theorem divergence_gap (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (P Q : SpectralState d) (a b : κ → SpectralState d)
    (hP : average w (fun k => (a k).mat) = P.mat)
    (hQ : average w (fun k => (b k).mat) = Q.mat)
    (q : ℝ) (hq : q ∈ Ioo 1 2) :
    0 ≤ (∑ k, w k * divergence q (a k) (b k)) - divergence q P Q ∧
    (((∑ k, w k * divergence q (a k) (b k)) - divergence q P Q) = 0 →
      ∀ s t : ℝ, 0 < s → t ∈ Ioo 0 1 →
        (∑ k, w k * resolvent (a k) (b k) s t) - resolvent P Q s t = 0) := by
  let p := q-1
  have hp : p ∈ Ioo 0 1 := ⟨by dsimp [p]; linarith [hq.1],by dsimp [p]; linarith [hq.2]⟩
  let F : ℝ → ℝ := fun t => (1-t)*((∑ k,w k*powerKernel (a k) (b k) p t)-powerKernel P Q p t)
  have hFi : IntegrableOn F (Ioo (0:ℝ) 1) := by
    unfold F
    simp_rw [mul_sub,Finset.mul_sum,mul_left_comm _ (w _)]
    exact (integrable_finsetSum _ (fun k _ => (weightedKernel_integrable_open (a k) (b k) p hp.1).const_mul (w k))).sub
      (weightedKernel_integrable_open P Q p hp.1)
  have hFnonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ F t := by
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (powerKernel_gap w hw hsum P Q a b hP hQ p t hp ht).1
  have hFcont : ContinuousOn F (Ioo (0:ℝ) 1) := by
    unfold F
    apply ContinuousOn.mul
    · fun_prop
    · exact (continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (powerKernel_continuous (a k) (b k) p))).sub
        (powerKernel_continuous P Q p)
  have hFint : (∑ k, w k * divergence q (a k) (b k)) - divergence q P Q =
      p * ∫ t in Ioo (0:ℝ) 1, F t := by
    simp_rw [divergence_integral_open _ _ q hq.1]
    change (∑ k, w k * (p * ∫ t in Ioo (0:ℝ) 1, (1-t)*powerKernel (a k) (b k) p t)) -
      p * (∫ t in Ioo (0:ℝ) 1, (1-t)*powerKernel P Q p t) = _
    unfold F
    simp_rw [mul_sub,Finset.mul_sum,mul_left_comm _ (w _)]
    rw [integral_sub]
    · rw [integral_finsetSum _ (fun k _ => (weightedKernel_integrable_open (a k) (b k) p hp.1).const_mul (w k))]
      simp_rw [integral_const_mul,mul_sub,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    · exact integrable_finsetSum _ (fun k _ => (weightedKernel_integrable_open (a k) (b k) p hp.1).const_mul (w k))
    · exact weightedKernel_integrable_open P Q p hp.1
  rw [hFint]
  have hFae : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] F := ae_restrict_of_forall_mem measurableSet_Ioo hFnonneg
  refine ⟨mul_nonneg hp.1.le (integral_nonneg_of_ae hFae),?_⟩
  intro he s t hs ht
  have hzero : (∫ t in Ioo (0:ℝ) 1, F t)=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hp.1)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hFae hFi).mp hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hFcont continuousOn_const ht
  change (1-t)*((∑ k,w k*powerKernel (a k) (b k) p t)-powerKernel P Q p t)=0 at hpoint
  have hK := (mul_eq_zero.mp hpoint).resolve_left (ne_of_gt (sub_pos.mpr ht.2))
  exact (powerKernel_gap w hw hsum P Q a b hP hQ p t hp ht).2 hK s hs

end SpectralState
end TsallisEquality
