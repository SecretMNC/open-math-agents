import OMAStatements.S_mo_430644

-- Problem: Dimension of the determinantal variety
-- Lean target: det of the 3x3 matrix M i j = a i*b j + c i*d j vanishes.
-- Each column of M is b j • a + d j • c, so the column span is contained in
-- the span of the two vectors a, c: rank M <= 2 < 3, hence det M = 0.
-- Below we discharge the universal identity by expanding det via
-- `Matrix.det_fin_three` and normalizing the resulting polynomial with `ring`.

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  classical
  show Matrix.det (Matrix.of fun i j : Fin 3 => a i * b j + c i * d j) = 0
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring
