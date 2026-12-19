import Mathlib

open Set MeasureTheory Real intervalIntegral

namespace TsallisEquality

noncomputable def g (q a b : ℝ) : ℝ := a^q/q + (q-1)/q*b^q - a*b^(q-1)

theorem scalar_taylor {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g q a b = (q-1)*(a-b)^2 * ∫ u in (0:ℝ)..1, (1-u)*(b+(a-b)*u)^(q-2) := by
  by_cases hab : a=b
  · subst a
    have hpow : b*b^(q-1)=b^q := by
      rw [mul_comm,← Real.rpow_add_one' hb (by linarith : q-1+1≠0)]
      congr 1
      ring
    rw [g,hpow]
    simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul]
    field_simp
    ring
  have hc : a-b ≠ 0 := sub_ne_zero.mpr hab
  let F := fun x : ℝ => (a-x)*x^(q-2)
  have hF : (∫ u in (0:ℝ)..1, F ((a-b)*u+b)) = (a-b)⁻¹ * ∫ x in b..a, F x := by
    rw [integral_comp_mul_add F hc b]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
    rfl
  have hF' : (∫ u in (0:ℝ)..1, F ((a-b)*u+b)) =
    (a-b) * ∫ u in (0:ℝ)..1, (1-u)*(b+(a-b)*u)^(q-2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro u _
    dsimp only [F]
    rw [add_comm ((a-b)*u) b]
    ring
  have hmove : (a-b)^2 * (∫ u in (0:ℝ)..1, (1-u)*(b+(a-b)*u)^(q-2)) = ∫ x in b..a, F x := by
    rw [hF'] at hF
    field_simp at hF
    nlinarith
  have hFint : (∫ x in b..a, F x) = a*(a^(q-1)-b^(q-1))/(q-1) - (a^q-b^q)/q := by
    have heq : (∫ x in b..a, F x) = ∫ x in b..a, a*x^(q-2)-x^(q-1) := by
      apply integral_congr
      intro x hx
      have hx0 : 0 ≤ x := le_trans (le_min hb ha) hx.1
      dsimp only [F]
      have hxpow : x*x^(q-2)=x^(q-1) := by
        rw [mul_comm,← Real.rpow_add_one' hx0 (by linarith : q-2+1≠0)]
        congr 1
        ring
      rw [sub_mul,hxpow]
    rw [heq, integral_sub ((intervalIntegrable_rpow' (by linarith : -1 < q-2)).const_mul a)
      (intervalIntegrable_rpow' (by linarith : -1 < q-1)), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < q-2)),integral_rpow (Or.inl (by linarith : -1 < q-1))]
    have h1 : q-2+1 = q-1 := by ring
    have h2 : q-1+1 = q := by ring
    rw [h1,h2]
    ring
  rw [mul_assoc,hmove,hFint,g]
  have hap : a*a^(q-1)=a^q := by
    rw [mul_comm,← Real.rpow_add_one' ha (by linarith : q-1+1≠0)]
    congr 1
    ring
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q-1 ≠ 0 := by linarith
  field_simp
  rw [← hap]
  ring

end TsallisEquality
