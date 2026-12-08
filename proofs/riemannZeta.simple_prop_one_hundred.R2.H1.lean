import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2

-- Step riemannZeta.simple_prop_one_hundred.R2.H1: hypothesis H1 of reduction riemannZeta.simple_prop_one_hundred.R2
-- Credit: @lennyRug
-- H1 := (∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,       (j - 1) * N riemannZeta T (2 * T) ≤ j * Ns riemannZeta T (2 * T)) →     ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧       ∀ T > 0, (1 - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T)

namespace OMA.P_riemannZeta_simple_prop_one_hundred_R2_H1

open Filter Asymptotics

/-- The bridge for arbitrary natural-number counts: `o T = max (1 - s/n) 0`, and `0` when `n = 0`. -/
lemma bridge (n s : ℝ → ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀, (j - 1) * n T ≤ j * s T) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ T > 0, (1 - o T) * n T ≤ s T := by
  refine ⟨fun T => if n T = 0 then 0 else max (1 - (s T : ℝ) / n T) 0, ?_, ?_⟩
  · have e1 : (1 : ℝ → ℝ) = fun _ => (1 : ℝ) := rfl
    rw [e1, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := h (k + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    have hj := hT₀ T hT
    simp only [Nat.add_sub_cancel] at hj
    rw [Real.dist_eq, sub_zero]
    split_ifs with h0
    · simpa using hε
    · have hn : (0 : ℝ) < n T := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hj' : (k : ℝ) * n T ≤ (k + 1) * s T := by exact_mod_cast hj
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : (k : ℝ) / (k + 1) ≤ (s T : ℝ) / n T := by
        rw [div_le_div_iff₀ hk0 hn]
        linarith
      have h2 : (1 : ℝ) - k / (k + 1) = 1 / (k + 1) := by
        field_simp
        ring
      have hb : 1 - (s T : ℝ) / n T ≤ 1 / (k + 1) := by linarith
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_lt (lt_of_le_of_lt hb hk) hε
  · intro T _
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have hn : (0 : ℝ) < n T := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h1 : 1 - max (1 - (s T : ℝ) / n T) 0 ≤ (s T : ℝ) / n T := by
        have := le_max_left (1 - (s T : ℝ) / n T) 0
        linarith
      calc (1 - max (1 - (s T : ℝ) / n T) 0) * n T ≤ (s T : ℝ) / n T * n T :=
            mul_le_mul_of_nonneg_right h1 hn.le
        _ = s T := div_mul_cancel₀ _ hn.ne'

end OMA.P_riemannZeta_simple_prop_one_hundred_R2_H1

open OMA.P_riemannZeta_simple_prop_one_hundred_R2_H1 ZetaZeros in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R2.H1 := by
  intro h
  exact bridge (fun T => N riemannZeta T (2 * T)) (fun T => Ns riemannZeta T (2 * T)) h
