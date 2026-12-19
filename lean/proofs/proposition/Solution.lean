import Target
import Complete

open scoped BigOperators ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d _
  dsimp only
  intro A B hA hB
  exact TsallisEquality.equality_characterization A B hA hB

