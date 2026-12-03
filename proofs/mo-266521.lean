import OMAStatements.S_mo_266521

-- Problem: Is recognizing if a Latin square is isotopic to its transpose more efficient than computing its symmetry group?
-- Upstream: formal-conjectures statements/mo-266521.lean:0 (declaration OMA.S_mo_266521.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- Inversion as a permutation of `G`. -/
def OMA.invPerm (G : Type) [Group G] : Equiv.Perm G :=
  { toFun := fun x : G => x⁻¹,
    invFun := fun x : G => x⁻¹,
    left_inv := fun _ => inv_inv _,
    right_inv := fun _ => inv_inv _ }

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  constructor
  · intro a
    constructor
    · exact ⟨fun _ _ h => mul_left_cancel h, fun b => ⟨a⁻¹ * b, by simp [mul_assoc]⟩⟩
    · exact ⟨fun _ _ h => mul_right_cancel h, fun b => ⟨b * a⁻¹, by simp [mul_assoc]⟩⟩
  · refine ⟨OMA.invPerm G, OMA.invPerm G, OMA.invPerm G, ?_⟩
    intro a b
    show (a * b)⁻¹ = b⁻¹ * a⁻¹
    exact mul_inv_rev a b
