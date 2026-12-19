import Mathlib

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι]

theorem real_variance (w a : ι → ℝ) (h : ∑ k, w k = 1) :
    ∑ k, w k * (a k - ∑ l, w l * a l)^2 =
        (∑ k, w k * (a k)^2) - (∑ k, w k * a k)^2 := by
  let m := ∑ k, w k * a k
  change ∑ k, w k * (a k - m)^2 = (∑ k, w k * (a k)^2) - m^2
  calc
    _ = ∑ k, (w k * (a k)^2 - 2*m*(w k*a k) + w k*m^2) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, h]
      change (∑ k, w k * (a k)^2) - 2*m*m + 1*m^2 = _
      ring

theorem real_variance_eq_iff (w a : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (h : ∑ k, w k = 1) :
    (∑ k, w k * (a k)^2) = (∑ k, w k * a k)^2 ↔
    ∀ k, 0 < w k → a k = ∑ l, w l * a l := by
  rw [← sub_eq_zero, ← real_variance w a h]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hw k) (sq_nonneg _))]
  constructor
  · intro he k hk
    have hz := he k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hz with hz | hz
    · exact (ne_of_gt hk hz).elim
    · nlinarith [sq_nonneg (a k - ∑ l, w l * a l)]
  · intro he k _
    rcases (hw k).eq_or_lt with hh | hh
    · simp [← hh]
    · simp [he k hh]

variable {j : Type*} [Fintype j]

def energy (a : j → ℝ) : ℝ := ∑ i, (a i)^2

def mean (w : ι → ℝ) (a : ι → j → ℝ) : j → ℝ := fun i => ∑ k, w k * a k i

theorem vector_variance (w : ι → ℝ) (a : ι → j → ℝ) (h : ∑ k, w k = 1) :
    ∑ k, w k * energy (fun i => a k i - mean w a i) =
      (∑ k, w k * energy (a k)) - energy (mean w a) := by
  simp only [energy, mean, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset j))]
  conv_rhs =>
    lhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact real_variance w (fun k => a k i) h

theorem vector_variance_eq_iff (w : ι → ℝ) (a : ι → j → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∑ k, w k = 1) :
    (∑ k, w k * energy (a k)) = energy (mean w a) ↔
      ∀ k, 0 < w k → a k = mean w a := by
  rw [← sub_eq_zero, ← vector_variance w a h]
  have hn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k * energy (fun i => a k i - mean w a i) := by
    intro k _
    exact mul_nonneg (hw k) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro hh k hk
    have hz := hh k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hz with hz | hz
    · exact (ne_of_gt hk hz).elim
    · have hcoord := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
          (a k i - mean w a i))).mp hz
      funext i
      have hi := hcoord i (Finset.mem_univ i)
      nlinarith
  · intro hh k _
    rcases (hw k).eq_or_lt with hh0 | hh0
    · simp [← hh0]
    · rw [hh k hh0]
      simp [energy]

end TsallisEquality
