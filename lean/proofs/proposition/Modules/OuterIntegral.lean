import PowerGap

open scoped BigOperators ComplexOrder
open Set MeasureTheory Real

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ}

lemma affine_power_integrable (a b p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (fun t => (t*a+(1-t)*b)^(p-1)) volume 0 1 := by
  by_cases h : a=b
  · subst a
    have heq : (fun t : ℝ => (t*b+(1-t)*b)^(p-1)) = fun _ => b^(p-1) := by
      funext t; congr 1; ring
    rw [heq]
    exact intervalIntegrable_const
  have hc : a-b ≠ 0 := sub_ne_zero.mpr h
  have hi := intervalIntegral.intervalIntegrable_rpow' (a:=b) (b:=a) (by linarith : -1 < p-1)
  have h' := hi.comp_add_right b
  have h'' := h'.comp_mul_left (c:=a-b)
  simp only [sub_self,zero_div,div_self hc] at h''
  have heq : (fun t : ℝ => (t*a+(1-t)*b)^(p-1)) = fun t => ((a-b)*t+b)^(p-1) := by
    funext t; congr 1; ring
  rw [heq]
  exact h''

lemma weightedPower_integrable (a b c p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (fun t => (1-t)*((a-b)^2*c*(t*a+(1-t)*b)^(p-1))) volume 0 1 := by
  apply IntervalIntegrable.continuousOn_mul
  · exact (affine_power_integrable a b p hp).const_mul _
  · fun_prop

lemma weightedPower_continuous (a b c p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (fun t => (a-b)^2*c*(t*a+(1-t)*b)^(p-1)) (Ioo 0 1) := by
  by_cases h : a=0 ∧ b=0
  · simpa [h.1,h.2] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioo 0 1))
  apply continuousOn_const.mul
  apply ContinuousOn.rpow_const
  · fun_prop
  · intro t ht
    rcases mixed_pos_or_zero a b t ha hb ht with hp | h0
    · exact Or.inl (ne_of_gt hp)
    · exact (h h0).elim

lemma powerKernel_continuous (P Q : SpectralState d) (p : ℝ) :
    ContinuousOn (powerKernel P Q p) (Ioo 0 1) := by
  unfold powerKernel
  exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ =>
    weightedPower_continuous (P.e i) (Q.e j) _ p (P.nonneg i) (Q.nonneg j)))

lemma weightedRow_integrable (P Q : SpectralState d) (p : ℝ) (hp : 0 < p) (i : Fin d) :
    IntervalIntegrable (fun t => ∑ j, (1-t)*((P.e i-Q.e j)^2*Complex.normSq (inner (P.v i) (Q.v j))*
      (t*P.e i+(1-t)*Q.e j)^(p-1))) volume 0 1 := by
  convert (IntervalIntegrable.sum (Finset.univ : Finset (Fin d)) (fun j _ =>
    weightedPower_integrable (P.e i) (Q.e j) (Complex.normSq (inner (P.v i) (Q.v j))) p hp)) using 1
  funext t
  simp

lemma weightedKernel_integrable (P Q : SpectralState d) (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (fun t => (1-t)*powerKernel P Q p t) volume 0 1 := by
  unfold powerKernel
  simp_rw [Finset.mul_sum]
  convert (IntervalIntegrable.sum (Finset.univ : Finset (Fin d)) (fun i _ =>
    weightedRow_integrable P Q p hp i)) using 1
  funext t
  simp

lemma divergence_integral (P Q : SpectralState d) (q : ℝ) (hq : 1 < q) :
    divergence q P Q = (q-1)* ∫ t in (0:ℝ)..1, (1-t)*powerKernel P Q (q-1) t := by
  unfold divergence powerKernel
  simp_rw [scalar_taylor hq (P.nonneg _) (Q.nonneg _),Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => weightedRow_integrable P Q (q-1) (by linarith) i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => weightedPower_integrable (P.e _) (Q.e j) _ (q-1) (by linarith)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have heq : (fun t : ℝ => (1-t)*((P.e i-Q.e j)^2*Complex.normSq (inner (P.v i) (Q.v j))*
      (t*P.e i+(1-t)*Q.e j)^(q-1-1))) =
    fun t => ((P.e i-Q.e j)^2*Complex.normSq (inner (P.v i) (Q.v j)))*((1-t)*(Q.e j+(P.e i-Q.e j)*t)^(q-2)) := by
    funext t
    have hf : t*P.e i+(1-t)*Q.e j = Q.e j+(P.e i-Q.e j)*t := by ring
    have hg : q-1-1=q-2 := by ring
    rw [hf,hg]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

end SpectralState
end TsallisEquality
