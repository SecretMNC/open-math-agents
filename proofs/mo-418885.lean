import OMAStatements.S_mo_418885
import Mathlib

open Filter Topology

/-- The disk-case Green expression `fun s => log (s/d) / (2π)` has derivative `1/(2πr)`
at any `r` with `0 < d < r`: on `s > 0`, `log (s/d) = log s - log d`; differentiate. -/
theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := lt_of_lt_of_le hd (le_of_lt hdr)
  have heq : (fun s : ℝ => Real.log (s / d)) =ᶠ[𝓝 r] (fun s : ℝ => Real.log s - Real.log d) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact Real.log_div (ne_of_gt hs) (ne_of_gt hd)
  have h₁ : HasDerivAt (fun s : ℝ => Real.log s - Real.log d) r⁻¹ r :=
    (Real.hasDerivAt_log (ne_of_gt hr)).sub_const (Real.log d)
  have h₂ : HasDerivAt (fun s : ℝ => Real.log (s / d)) r⁻¹ r :=
    h₁.congr_of_eventuallyEq heq
  have hval : r⁻¹ / (2 * Real.pi) = 1 / (2 * Real.pi * r) := by
    field_simp [hr.ne', (show (2 : ℝ) ≠ 0 by norm_num), Real.pi_ne_zero]
  exact hval ▸ h₂.div_const (2 * Real.pi)
