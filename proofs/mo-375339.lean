import OMAStatements.S_mo_375339

-- Problem: Which subsets of the plane are similar to all their affine images?
-- Upstream: formal-conjectures statements/mo-375339.lean:0 (declaration OMA.S_mo_375339.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Function OMA.S_mo_375339

/-- Fourth central difference of the quartic `(a x + b x^2 + e)^2` at 0, ±1, ±2:
only the leading coefficient `b^2` survives, with multiplier 24. -/
theorem hdiff (a b e : ℝ) :
    (2 * a + 4 * b + e) ^ 2 - 4 * (a + b + e) ^ 2 + 6 * e ^ 2
        - 4 * (-a + b + e) ^ 2 + (-2 * a + 4 * b + e) ^ 2 = 24 * b ^ 2 := by
  ring

theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  constructor
  · intro a b c d e f hdet
    constructor
    · intro h
      have hsub : aff a b c d e f '' P ⊆ P := by
        rw [h]
      -- the parabola is mapped into itself: the identity on all of P, pointwise
      have hin : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
        intro x
        have hx : (x, x ^ 2) ∈ P := by simpa [P]
        specialize hsub (Set.mem_image_of_mem _ hx)
        simpa [aff, P] using hsub
      -- rewrite the five squares as linear expressions
      have h0 : e ^ 2 = f := by
        rw [show e = a * 0 + b * 0 ^ 2 + e by ring, ← hin 0]
        ring
      have h1 : (a + b + e) ^ 2 = c + d + f := by
        rw [show a + b + e = a * 1 + b * 1 ^ 2 + e by ring, ← hin 1]
        ring
      have hm1 : (-a + b + e) ^ 2 = -c + d + f := by
        rw [show -a + b + e = a * (-1) + b * (-1) ^ 2 + e by ring, ← hin (-1)]
        ring
      have h2 : (2 * a + 4 * b + e) ^ 2 = 2 * c + 4 * d + f := by
        rw [show 2 * a + 4 * b + e = a * 2 + b * 2 ^ 2 + e by ring, ← hin 2]
        ring
      have hm2 : (-2 * a + 4 * b + e) ^ 2 = -2 * c + 4 * d + f := by
        rw [show -2 * a + 4 * b + e = a * (-2) + b * (-2) ^ 2 + e by ring, ← hin (-2)]
        ring
      -- the quadratic part `(c x + d x^2 + f)` has vanishing fourth difference
      have hb2 : b ^ 2 = 0 := by
        have H : (2 * a + 4 * b + e) ^ 2 - 4 * (a + b + e) ^ 2 + 6 * e ^ 2
            - 4 * (-a + b + e) ^ 2 + (-2 * a + 4 * b + e) ^ 2 = 0 := by
          rw [h2, h1, h0, hm1, hm2]
          ring
        nlinarith [hdiff a b e, H]
      have hb : b = 0 := sq_eq_zero_iff.mp hb2
      rw [hb] at h1 hm1
      -- compare at ±1: linear and quadratic coefficients
      have hc : c = 2 * a * e := by nlinarith [h1, hm1, h0]
      have hd : d = a ^ 2 := by nlinarith [h1, hm1, h0]
      have ha : a ≠ 0 := by
        intro haa
        exact hdet (by rw [hd, hc, hb, haa]; ring)
      have hfun : aff a b c d e f = tau a e := by
        funext p
        cases p with
        | mk x y =>
          show (a * x + b * y + e, c * x + d * y + f) =
            (a * x + e, 2 * a * e * x + a ^ 2 * y + e ^ 2)
          rw [hc, hd, ← h0]
          simp [hb]
      exact ⟨a, e, ha, hfun⟩
    · rintro ⟨s, t, hs, heq⟩
      rw [heq]
      apply Set.ext
      intro p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq2 : q.2 = q.1 ^ 2 := hq
        show 2 * s * t * q.1 + s ^ 2 * q.2 + t ^ 2 = (s * q.1 + t) ^ 2
        rw [hq2]
        ring
      · intro hp
        cases p with
        | mk x y =>
          have hP : (x, y) ∈ P := hp
          rw [P] at hP
          simp only [Set.mem_setOf_eq] at hP
          refine ⟨⟨(x - t) / s, ((x - t) / s) ^ 2⟩, ?_, ?_⟩
          · rw [P]
            simp only [Set.mem_setOf_eq]
          · show (s * ((x - t) / s) + t,
              2 * s * t * ((x - t) / s) + s ^ 2 * ((x - t) / s) ^ 2 + t ^ 2) = (x, y)
            apply Prod.ext
            · field_simp [hs]
              ring
            · rw [hP]
              field_simp [hs]
              ring
  · intro s t s' t'
    funext p
    cases p with
    | mk x y =>
      show (s * (s' * x + t') + t,
          2 * s * t * (s' * x + t') + s ^ 2 * (2 * s' * t' * x + s' ^ 2 * y + t' ^ 2) + t ^ 2) =
        (s * s' * x + (t + s * t'),
          2 * (s * s') * (t + s * t') * x + (s * s') ^ 2 * y + (t + s * t') ^ 2)
      ring
