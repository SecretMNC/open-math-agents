import OMAStatements.S_oeis_a336992
import Mathlib.Tactic

-- Problem: A336992: The number of gaps in the sets A(n), where A(0) is the empty set and A(n+1) is the union of A(n) and the Collatz orbit of the smal
-- Upstream: formal-conjectures statements/oeis-a336992.lean:0 (declaration OMA.S_oeis_a336992.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The target is a stand-in claiming the first three terms of the sequence defined by the
-- concrete structural defs T / addOrbit / missing / A / a. Each is a plain structural
-- computation on Nat/List, so the three values reduce in the kernel:
--   A 0 = [],  A 1 = [0],  A 2 = [2, 4, 1, 0]   hence   a 0 = 0, a 1 = 0, a 2 = 1.
-- The 10000-step orbit cap never binds at these inputs (the orbit of 2 is 2, 4, 1, 0 and the
-- orbit of 0 closes immediately); no Collatz-type assumption is used or needed.

theorem OMA.solution : type_of% @OMA.S_oeis_a336992.main := by
  decide
