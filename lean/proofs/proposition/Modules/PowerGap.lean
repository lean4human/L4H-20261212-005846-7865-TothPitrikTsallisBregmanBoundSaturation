import PowerKernel

open scoped BigOperators ComplexOrder
open Set MeasureTheory Real

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ} {κ : Type*} [Fintype κ]

lemma resolvent_continuous (P Q : SpectralState d) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    ContinuousOn (fun s => resolvent P Q s t) (Ioi 0) := by
  unfold resolvent resolventModes
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_const.div
  · unfold modeDenom
    fun_prop
  · intro s hs
    exact ne_of_gt (modeDenom_pos s t _ _ hs ht.1.le ht.2.le (P.nonneg i) (Q.nonneg j))

theorem powerKernel_gap (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (P Q : SpectralState d) (a b : κ → SpectralState d)
    (hP : average w (fun k => (a k).mat) = P.mat)
    (hQ : average w (fun k => (b k).mat) = Q.mat)
    (p t : ℝ) (hp : p ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    0 ≤ (∑ k, w k * powerKernel (a k) (b k) p t) - powerKernel P Q p t ∧
    (((∑ k, w k * powerKernel (a k) (b k) p t) - powerKernel P Q p t) = 0 →
      ∀ s : ℝ, 0 < s → (∑ k, w k * resolvent (a k) (b k) s t) - resolvent P Q s t = 0) := by
  let F : ℝ → ℝ := fun s => s^(p-1)*((∑ k, w k*resolvent (a k) (b k) s t)-resolvent P Q s t)
  have hFi : IntegrableOn F (Ioi 0) := by
    unfold F
    simp_rw [mul_sub,Finset.mul_sum,mul_left_comm _ (w _)]
    exact (integrable_finsetSum _ (fun k _ => (resolvent_integrable (a k) (b k) p t hp ht).const_mul (w k))).sub
      (resolvent_integrable P Q p t hp ht)
  have hFnonneg : ∀ s ∈ Ioi (0:ℝ), 0 ≤ F s := by
    intro s hs
    exact mul_nonneg (rpow_nonneg hs.le _) (resolvent_gap w hw hsum P Q a b hP hQ s t hs ht.1.le ht.2.le).1
  have hFcont : ContinuousOn F (Ioi 0) := by
    unfold F
    apply ContinuousOn.mul
    · apply continuousOn_id.rpow_const
      intro s hs
      exact Or.inl (ne_of_gt hs)
    · apply ContinuousOn.sub
      · exact continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (resolvent_continuous (a k) (b k) t ht))
      · exact resolvent_continuous P Q t ht
  have hFint : (∑ k, w k * powerKernel (a k) (b k) p t) - powerKernel P Q p t =
      (stieltjesConstant p)⁻¹ * ∫ s in Ioi 0, F s := by
    simp_rw [powerKernel_integral _ _ p t hp ht]
    unfold F
    simp_rw [mul_sub,Finset.mul_sum,mul_left_comm _ (w _)]
    rw [integral_sub]
    · rw [integral_finsetSum _ (fun k _ => (resolvent_integrable (a k) (b k) p t hp ht).const_mul (w k))]
      simp_rw [integral_const_mul, mul_sub,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    · exact integrable_finsetSum _ (fun k _ => (resolvent_integrable (a k) (b k) p t hp ht).const_mul (w k))
    · exact resolvent_integrable P Q p t hp ht
  rw [hFint]
  have hc : 0 < (stieltjesConstant p)⁻¹ := inv_pos.mpr (stieltjes_constant_pos hp)
  have hFae : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := ae_restrict_of_forall_mem measurableSet_Ioi hFnonneg
  refine ⟨mul_nonneg hc.le (integral_nonneg_of_ae hFae),?_⟩
  intro he s hs
  have hzero : (∫ s in Ioi 0, F s)=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hFae hFi).mp hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hFcont continuousOn_const hs
  change s^(p-1)*((∑ k, w k*resolvent (a k) (b k) s t)-resolvent P Q s t)=0 at hpoint
  exact (mul_eq_zero.mp hpoint).resolve_left (ne_of_gt (rpow_pos_of_pos hs _))

end SpectralState
end TsallisEquality
