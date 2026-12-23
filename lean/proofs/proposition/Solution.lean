import Target
import Spacing

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨C,hC,h⟩ := Mirror.spacing
  refine ⟨Mirror.word,Mirror.w0,Mirror.w1,Mirror.rule,1/C,by positivity,?_⟩
  intro n _
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<C)).mpr
  rw [mul_comm]
  exact_mod_cast Mirror.many C h n
