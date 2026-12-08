import OMAReductions.R_oeis_a388425_R1_H2_R2

-- Step oeis-a388425.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a388425.R1.H2.R2
-- Credit: @lennyRug
-- H1 := ∀ j : ℕ, 1 ≤ j → A368558 (((3:ℕ)^(10*j) - 1)/11) = (32^(2*j) - 1)/11 + 1

namespace OMA.A388425F

/-- The numbers below `3 ^ k` whose ternary digits are all `0` or `2`. -/
def W : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => W k ∪ (W k).image (fun j => 2 * 3 ^ k + j)

theorem W_eq (k : ℕ) :
    W k = (Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j)) k : Finset ℕ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [W, ih]

theorem W_lt : ∀ (k w : ℕ), w ∈ W k → w < 3 ^ k
  | 0, w, h => by
    simp only [W, Finset.mem_singleton] at h
    simp [h]
  | k + 1, w, h => by
    simp only [W, Finset.mem_union, Finset.mem_image] at h
    rw [pow_succ]
    rcases h with h | ⟨j, hj, rfl⟩
    · have := W_lt k w h
      omega
    · have := W_lt k j hj
      omega

/-- How many words of length `k` lie in the residue class `r` modulo `11`. -/
def N (k r : ℕ) : ℕ := ((W k).filter (fun w => w % 11 = r)).card

theorem N_step (k r t : ℕ) (hr : r < 11) (ht : (2 * 3 ^ k) % 11 = t) :
    N (k + 1) r = N k r + N k ((r + 11 - t) % 11) := by
  unfold N
  rw [W, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.card_image_of_injective _ (add_right_injective _)]
  · refine congrArg _ (congrArg Finset.card (Finset.filter_congr fun j _ => ?_))
    subst ht
    omega
  · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hx hx' => ?_)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
    have := W_lt k _ hx
    omega

theorem pm (m : ℕ) : 3 ^ (5 * m) % 11 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

/-- `(c m, a m)`: the class `0` and the common value of the other ten classes after `5 m` digits. -/
def ca : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => (30 * (ca m).2 + 2 * (ca m).1, 29 * (ca m).2 + 3 * (ca m).1)

theorem N_five (m : ℕ) :
    N (5 * m) 0 = (ca m).1 ∧ ∀ r, 0 < r → r < 11 → N (5 * m) r = (ca m).2 := by
  induction m with
  | zero =>
    refine ⟨by decide, fun r h0 _ => ?_⟩
    have hne : ¬ (0 % 11 = r) := by omega
    simp [N, W, ca, Finset.filter_singleton, hne]
  | succ m ih =>
    obtain ⟨ih0, ihr⟩ := ih
    have p0 := pm m
    have t0 : (2 * 3 ^ (5 * m)) % 11 = 2 := by omega
    have t1 : (2 * 3 ^ (5 * m + 1)) % 11 = 6 := by
      rw [pow_succ]
      omega
    have t2 : (2 * 3 ^ (5 * m + 2)) % 11 = 7 := by
      rw [pow_succ, pow_succ]
      omega
    have t3 : (2 * 3 ^ (5 * m + 3)) % 11 = 10 := by
      rw [pow_succ, pow_succ, pow_succ]
      omega
    have t4 : (2 * 3 ^ (5 * m + 4)) % 11 = 8 := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ]
      omega
    have e1 : ∀ r, r < 11 → N (5 * m + 1) r = N (5 * m) r + N (5 * m) ((r + 11 - 2) % 11) :=
      fun r hr => N_step _ r 2 hr t0
    have e2 : ∀ r, r < 11 →
        N (5 * m + 2) r = N (5 * m + 1) r + N (5 * m + 1) ((r + 11 - 6) % 11) :=
      fun r hr => N_step _ r 6 hr t1
    have e3 : ∀ r, r < 11 →
        N (5 * m + 3) r = N (5 * m + 2) r + N (5 * m + 2) ((r + 11 - 7) % 11) :=
      fun r hr => N_step _ r 7 hr t2
    have e4 : ∀ r, r < 11 →
        N (5 * m + 4) r = N (5 * m + 3) r + N (5 * m + 3) ((r + 11 - 10) % 11) :=
      fun r hr => N_step _ r 10 hr t3
    have e5 : ∀ r, r < 11 →
        N (5 * m + 5) r = N (5 * m + 4) r + N (5 * m + 4) ((r + 11 - 8) % 11) :=
      fun r hr => N_step _ r 8 hr t4
    have key0 : N (5 * m + 5) 0 = 30 * (ca m).2 + 2 * (ca m).1 := by
      simp (disch := omega) only [e5, e4, e3, e2, e1, ih0, ihr, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceMod]
      omega
    have keyr : ∀ r, 0 < r → r < 11 → N (5 * m + 5) r = 29 * (ca m).2 + 3 * (ca m).1 := by
      intro r h0 hr
      interval_cases r <;>
        simp (disch := omega) only [e5, e4, e3, e2, e1, ih0, ihr, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceMod] <;> omega
    rw [show 5 * (m + 1) = 5 * m + 5 by ring]
    exact ⟨key0, keyr⟩

theorem ca_even (j : ℕ) :
    (ca (2 * j)).1 = (ca (2 * j)).2 + 1 ∧ (ca (2 * j)).1 + 10 * (ca (2 * j)).2 = 32 ^ (2 * j) := by
  induction j with
  | zero => simp [ca]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ, pow_succ]
    simp only [ca]
    omega

end OMA.A388425F

open OMA.A388425F OMA.S_oeis_a388425 in
theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2.H1 := by
  intro j hj
  have hk : 0 < 10*j := by omega
  have hmod : (3:ℕ)^5 ≡ 1 [MOD 11] := by decide
  have hpow : (3:ℕ)^(10*j) ≡ 1 [MOD 11] := by
    have h1' : 10*j = 5*(2*j) := by ring
    rw [h1', pow_mul]
    exact (hmod.pow (2*j)).trans (by norm_num)
  have hle : 1 ≤ (3:ℕ)^(10*j) := Nat.one_le_pow _ _ (by decide)
  have hdvd : 11 ∣ (3:ℕ)^(10*j) - 1 := (Nat.modEq_iff_dvd' hle).mp hpow.symm
  have hq11 : ((3:ℕ)^(10*j) - 1)/11 * 11 = (3:ℕ)^(10*j) - 1 := Nat.div_mul_cancel hdvd
  have hbig : 11 ≤ (3:ℕ)^(10*j) - 1 := by
    have h10 : (3:ℕ)^10 ≤ 3^(10*j) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h10 ⊢
    omega
  have hqpos : 0 < ((3:ℕ)^(10*j) - 1)/11 := Nat.div_pos (by omega) (by decide)
  have hkey : ((3:ℕ)^(10*j) - 1)/11 * 11 + 1 = (3:ℕ)^(10*j) := by omega
  rw [ParallelA388425.periodic_digit_count (10*j) (((3:ℕ)^(10*j) - 1)/11) 11 hk hqpos hkey]
  beta_reduce
  rw [← W_eq]
  have hN : (@Finset.filter ℕ (fun i => i * 11 ∈ W (10*j))
      (fun i => Finset.decidableMem (i * 11) (W (10*j)))
      (Finset.range (((3:ℕ)^(10*j) - 1)/11 + 1))).card = N (10*j) 0 := by
    unfold N
    refine Finset.card_bij (fun i _ => i * 11) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.2, Nat.mul_mod_left i 11⟩
    · intro a _ b _ h
      have h' : a * 11 = b * 11 := h
      omega
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hlt := W_lt _ _ hw.1
      have hw11 : w / 11 * 11 = w := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw.2)
      refine ⟨w / 11, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hw11⟩
      rw [hw11]
      exact hw.1
  rw [hN, show 10*j = 5*(2*j) by ring, (N_five (2*j)).1]
  have := ca_even j
  omega
