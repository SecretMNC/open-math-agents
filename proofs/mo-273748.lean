import OMAStatements.S_mo_273748
import Mathlib.GroupTheory.FiniteAbelian.Basic

-- Problem: group extension with finite abelian group
-- Upstream: formal-conjectures statements/mo-273748.lean:0 (declaration OMA.S_mo_273748.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- The target is exactly the structure theorem for finite abelian groups, which Mathlib
-- provides as `AddCommGroup.equiv_directSum_zmod_of_finite`.

theorem OMA.solution : type_of% @OMA.S_mo_273748.main :=
  fun G _inst _inst_1 => AddCommGroup.equiv_directSum_zmod_of_finite (G := G)

