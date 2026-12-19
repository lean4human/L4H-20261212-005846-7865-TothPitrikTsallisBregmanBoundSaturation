import JointResolvent
import Stieltjes

open scoped BigOperators ComplexOrder
open Set MeasureTheory Real

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ}

noncomputable def powerKernel (P Q : SpectralState d) (p t : ℝ) : ℝ :=
  ∑ i, ∑ j, (P.e i-Q.e j)^2 * Complex.normSq (inner (P.v i) (Q.v j)) *
    (t*P.e i+(1-t)*Q.e j)^(p-1)

lemma mixed_pos_or_zero (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo 0 1) :
    0 < t*a+(1-t)*b ∨ (a=0 ∧ b=0) := by
  by_cases ha0 : a=0
  · by_cases hb0 : b=0
    · exact Or.inr ⟨ha0,hb0⟩
    · left
      rw [ha0,mul_zero,zero_add]
      exact mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hb (Ne.symm hb0))
  · left
    exact add_pos_of_pos_of_nonneg (mul_pos ht.1 (lt_of_le_of_ne ha (Ne.symm ha0)))
      (mul_nonneg (sub_nonneg.mpr ht.2.le) hb)

lemma mode_integrable (p a b t c : ℝ) (hp : p ∈ Ioo 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo 0 1) :
    IntegrableOn (fun s => s^(p-1) * ((a-b)^2*c / modeDenom s t a b)) (Ioi 0) := by
  rcases mixed_pos_or_zero a b t ha hb ht with h | ⟨rfl,rfl⟩
  · have heq : (fun s => s^(p-1) * ((a-b)^2*c / modeDenom s t a b)) =
      fun s => ((a-b)^2*c) * stieltjesKernel p (t*a+(1-t)*b) s := by
      funext s
      unfold modeDenom stieltjesKernel
      rw [← add_assoc]
      ring
    rw [heq]
    exact (stieltjes_integrable hp h).const_mul _
  · simp [modeDenom,IntegrableOn]

lemma mode_integral (p a b t c : ℝ) (hp : p ∈ Ioo 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo 0 1) :
    (a-b)^2*c*(t*a+(1-t)*b)^(p-1) =
      (stieltjesConstant p)⁻¹ * ∫ s in Ioi 0, s^(p-1) * ((a-b)^2*c / modeDenom s t a b) := by
  rcases mixed_pos_or_zero a b t ha hb ht with h | ⟨rfl,rfl⟩
  · have heq : (fun s => s^(p-1) * ((a-b)^2*c / modeDenom s t a b)) =
      fun s => ((a-b)^2*c) * stieltjesKernel p (t*a+(1-t)*b) s := by
      funext s
      unfold modeDenom stieltjesKernel
      rw [← add_assoc]
      ring
    rw [heq,integral_const_mul,stieltjes_identity hp h]
    ring
  · simp [modeDenom]

lemma resolvent_integrable (P Q : SpectralState d) (p t : ℝ) (hp : p ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    IntegrableOn (fun s => s^(p-1)*resolvent P Q s t) (Ioi 0) := by
  unfold resolvent resolventModes
  simp_rw [Finset.mul_sum]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    mode_integrable p (P.e i) (Q.e j) t _ hp (P.nonneg i) (Q.nonneg j) ht))

lemma powerKernel_integral (P Q : SpectralState d) (p t : ℝ) (hp : p ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    powerKernel P Q p t = (stieltjesConstant p)⁻¹ * ∫ s in Ioi 0, s^(p-1)*resolvent P Q s t := by
  unfold powerKernel resolvent resolventModes
  simp_rw [mode_integral p _ _ t _ hp (P.nonneg _) (Q.nonneg _) ht]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    mode_integrable p (P.e i) (Q.e j) t _ hp (P.nonneg i) (Q.nonneg j) ht))]
  simp_rw [integral_finset_sum _ (fun j _ => mode_integrable p (P.e _) (Q.e j) t _ hp (P.nonneg _) (Q.nonneg j) ht)]
  simp_rw [Finset.mul_sum]

end SpectralState
end TsallisEquality
