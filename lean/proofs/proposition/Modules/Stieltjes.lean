import Mathlib

open Set MeasureTheory Real

namespace TsallisEquality

noncomputable def stieltjesKernel (p x t : ℝ) : ℝ := t ^ (p-1) / (t+x)
noncomputable def stieltjesConstant (p : ℝ) : ℝ := ∫ t in Ioi 0, rpowIntegrand₀₁ p t 1

lemma stieltjes_constant_pos {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < stieltjesConstant p := integral_rpowIntegrand₀₁_one_pos hp

lemma stieltjes_integrable {p x : ℝ} (hp : p ∈ Ioo 0 1) (hx : 0 < x) :
    IntegrableOn (stieltjesKernel p x) (Ioi 0) := by
  have heq : EqOn (fun t => x⁻¹ * rpowIntegrand₀₁ p t x) (stieltjesKernel p x) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [rpowIntegrand₀₁_eq_pow_div hp ht.le hx.le]
    unfold stieltjesKernel
    field_simp
  apply (integrableOn_congr_fun heq measurableSet_Ioi).mp
  exact (integrableOn_rpowIntegrand₀₁_Ioi hp hx.le).const_mul _

lemma stieltjes_identity {p x : ℝ} (hp : p ∈ Ioo 0 1) (hx : 0 < x) :
    x ^ (p-1) = (stieltjesConstant p)⁻¹ * ∫ t in Ioi 0, stieltjesKernel p x t := by
  have heq : EqOn (fun t => rpowIntegrand₀₁ p t x) (fun t => x * stieltjesKernel p x t) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [rpowIntegrand₀₁_eq_pow_div hp ht.le hx.le]
    unfold stieltjesKernel
    ring
  have h := rpow_eq_const_mul_integral hp hx.le
  rw [setIntegral_congr_fun measurableSet_Ioi heq,integral_const_mul] at h
  change x ^ p = (stieltjesConstant p)⁻¹ * (x * ∫ t in Ioi 0, stieltjesKernel p x t) at h
  have hpow : x*x^(p-1) = x^p := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  rw [← hpow] at h
  apply mul_left_cancel₀ hx.ne'
  calc
    x*x^(p-1) = (stieltjesConstant p)⁻¹ * (x * ∫ t in Ioi 0, stieltjesKernel p x t) := h
    _ = _ := by ring

end TsallisEquality
