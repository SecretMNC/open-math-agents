import OMAStatements.S_mo_235894

-- Problem: Fast Fourier Transforms for non-trigonometric bases
-- Upstream: formal-conjectures statements/mo-235894.lean:0 (declaration OMA.S_mo_235894.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)

-- Chebyshev expansion evaluated at cos θ is the cosine series: push the sum
-- through `evalRingHom (cos θ)` and apply `Polynomial.Chebyshev.T_real_cos` termwise.

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  classical
  have h : (∑ k ∈ Finset.range n, Polynomial.C (a k) * T ℝ (k : ℤ)).eval (Real.cos θ)
      = ∑ k ∈ Finset.range n, ((Polynomial.C (a k) * T ℝ (k : ℤ)).eval (Real.cos θ)) :=
    map_sum (evalRingHom (Real.cos θ)) _ _
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  rw [eval_mul, eval_C, T_real_cos]
  simp
