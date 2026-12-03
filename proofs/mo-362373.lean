import OMAStatements.S_mo_362373

-- Problem: Central simple algebras via cohomology
-- Upstream: formal-conjectures statements/mo-362373.lean:0 (declaration OMA.S_mo_362373.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- The mixed-product property of the Kronecker product (`Matrix.mul_kronecker_mul`)
-- plus its compatibility with scalar multiplication:
-- (a • A) ⊗ₖ (b • B) = (a * b) • (A ⊗ₖ B).

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨?_, ?_⟩
  · exact Matrix.mul_kronecker_mul A A' B B'
  · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
