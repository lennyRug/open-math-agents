import OMAReductions.R_oeis_a103785_R1
import Mathlib

namespace OMA.P103785

open OMA.S_oeis_a103785

def noDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if m < d * d then true else if m % d = 0 then false else noDiv m f (d + 1)

theorem noDiv_spec (m : ℕ) : ∀ f d, noDiv m f d = true → ∀ e, d ≤ e → e * e ≤ m → ¬ e ∣ m := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h e hde hee
    unfold noDiv at h
    by_cases h1 : m < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rw [if_neg h1] at h
      by_cases h2 : m % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hde with he | he
        · subst he; intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · exact ih (d + 1) h e he hee

def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m 150 2

theorem isP_spec (m : ℕ) (h : isP m = true) : m.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun e he hs => noDiv_spec m 150 2 h.2 e he ?_⟩
  exact Nat.le_sqrt.mp hs

/-- Modular exponentiation by repeated squaring. -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else if e % 2 = 0 then (pm a p f (e / 2)) ^ 2 % p
      else (pm a p f (e / 2)) ^ 2 % p * a % p

theorem pm_spec (a p : ℕ) (hp : 1 < p) : ∀ f e, e < 2 ^ f → pm a p f e = a ^ e % p := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by rw [pow_zero] at he; omega
    subst h0
    unfold pm
    rw [pow_zero]
    exact (Nat.mod_eq_of_lt hp).symm
  | succ f ih =>
    intro e he
    unfold pm
    by_cases h0 : e = 0
    · subst h0
      rw [if_pos rfl, pow_zero]
      exact (Nat.mod_eq_of_lt hp).symm
    · rw [if_neg h0]
      have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, ih (e / 2) hlt, ← Nat.pow_mod, ← pow_mul, show e / 2 * 2 = e by omega]
      · rw [if_neg h2, ih (e / 2) hlt, ← Nat.pow_mod, ← pow_mul, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, ← pow_succ, show e / 2 * 2 + 1 = e by omega]

def divOut (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if 1 < q ∧ m % q = 0 then divOut q f (m / q) else m

theorem divOut_pos (q : ℕ) : ∀ f m, 0 < m → 0 < divOut q f m := by
  intro f
  induction f with
  | zero => intro m hm; unfold divOut; exact hm
  | succ f ih =>
    intro m hm
    unfold divOut
    by_cases h : 1 < q ∧ m % q = 0
    · rw [if_pos h]
      exact ih _ (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h.2)) (by omega))
    · rw [if_neg h]; exact hm

theorem divOut_dvd (q : ℕ) (hq : q.Prime) (r : ℕ) (hr : r.Prime) :
    ∀ f m, 0 < m → r ∣ m → r ∣ divOut q f m ∨ r = q := by
  intro f
  induction f with
  | zero => intro m _ hd; unfold divOut; exact Or.inl hd
  | succ f ih =>
    intro m hm hd
    unfold divOut
    by_cases h : 1 < q ∧ m % q = 0
    · rw [if_pos h]
      have hm' : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
      rw [← hm'] at hd
      rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1)
      · exact ih _ (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h.2)) (by omega)) h1
    · rw [if_neg h]; exact Or.inl hd

def strip : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, q :: qs => strip (divOut q 400 m) qs

theorem strip_spec : ∀ (qs : List ℕ) (m : ℕ), (∀ q ∈ qs, q.Prime) → 0 < m → strip m qs = 1 →
    ∀ r : ℕ, r.Prime → r ∣ m → r ∈ qs := by
  intro qs
  induction qs with
  | nil =>
    intro m _ _ h r hr hd
    unfold strip at h
    rw [h] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    have := hr.two_le
    omega
  | cons q qs ih =>
    intro m hq hm h r hr hd
    unfold strip at h
    rcases divOut_dvd q (hq q (List.mem_cons_self ..)) r hr 400 m hm hd with h1 | h1
    · exact List.mem_cons_of_mem _ (ih _ (fun x hx => hq x (List.mem_cons_of_mem _ hx))
        (divOut_pos q 400 m hm) h r hr h1)
    · rw [h1]; exact List.mem_cons_self ..

def stepok (known : List ℕ) (p a : ℕ) (qs : List ℕ) : Bool :=
  decide (2 < p) && decide (p < 2 ^ 400) && qs.all (fun q => isP q || decide (q ∈ known)) &&
    decide (strip (p - 1) qs = 1) && decide (pm a p 400 (p - 1) = 1) &&
    qs.all (fun q => decide (pm a p 400 ((p - 1) / q) ≠ 1))

theorem natpow_one (p g m : ℕ) (hp : 1 < p) (h : ((g : ZMod p)) ^ m = 1) : g ^ m % p = 1 := by
  have h1 : ((g ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact h
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  rw [h2]; exact Nat.mod_eq_of_lt hp

theorem stepok_spec (known : List ℕ) (hk : ∀ x ∈ known, x.Prime) (p a : ℕ) (qs : List ℕ)
    (h : stepok known p a qs = true) : p.Prime := by
  unfold stepok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
    List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h2, hlt⟩, hq⟩, hs⟩, ha⟩, hd⟩ := h
  have hqp : ∀ q ∈ qs, q.Prime := by
    intro q hq'
    have h1 := hq q hq'
    rw [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact isP_spec q h1
    · exact hk q h1
  have hp1 : 1 < p := by omega
  have hfuel : ∀ e, e < p → e < 2 ^ 400 := fun e he => lt_trans he hlt
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by
      rw [← pm_spec a p hp1 400 (p - 1) (hfuel _ (by omega))]; exact ha
    have h3 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [h1]; exact (Nat.mod_eq_of_lt hp1).symm)
    push_cast at h3
    exact h3
  · intro q hq' hdvd hpow
    have hmem := strip_spec qs (p - 1) hqp (by omega) hs q hq' hdvd
    have hne := hd q hmem
    rw [decide_eq_true_eq] at hne
    apply hne
    rw [pm_spec a p hp1 400 _ (hfuel _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))]
    exact natpow_one p a _ hp1 hpow

def pchk : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | known, c :: rest => stepok known c.1 c.2.1 c.2.2 && pchk (c.1 :: known) rest

theorem pchk_spec : ∀ (certs : List (ℕ × ℕ × List ℕ)) (known : List ℕ), (∀ x ∈ known, x.Prime) →
    pchk known certs = true → ∀ c ∈ certs, c.1.Prime := by
  intro certs
  induction certs with
  | nil => intro known _ _ c hc; simp at hc
  | cons c rest ih =>
    intro known hk h c' hc'
    unfold pchk at h
    rw [Bool.and_eq_true] at h
    have hp := stepok_spec known hk _ _ _ h.1
    rcases List.mem_cons.mp hc' with h1 | h1
    · rw [h1]; exact hp
    · refine ih (c.1 :: known) ?_ h.2 c' h1
      intro x hx
      rcases List.mem_cons.mp hx with h2 | h2
      · rw [h2]; exact hp
      · exact hk x h2

def hasDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if m % d = 0 then decide (d < m) else hasDiv m f (d + 1)

theorem hasDiv_spec (m : ℕ) : ∀ f d, 2 ≤ d → hasDiv m f d = true → ¬ m.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [hasDiv] at h
  | succ f ih =>
    intro d hd h hp
    unfold hasDiv at h
    by_cases h2 : m % d = 0
    · rw [if_pos h2, decide_eq_true_eq] at h
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
    · rw [if_neg h2] at h
      exact ih (d + 1) (by omega) h hp

def gap : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => hasDiv (a + 1) 150 2 && gap (a + 1) k

theorem gap_spec : ∀ k a, gap a k = true → ∀ m, a < m → m ≤ a + k → ¬ m.Prime := by
  intro k
  induction k with
  | zero => intro a _ m h1 h2; omega
  | succ k ih =>
    intro a h m h1 h2
    unfold gap at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with he | he
    · rw [← he]; exact hasDiv_spec (a + 1) 150 2 (by omega) h.1
    · exact ih (a + 1) h.2 m he (by omega)

theorem nth_step (a b i : ℕ) (h : Nat.nth Nat.Prime i = a) (hb : b.Prime) (hab : a < b)
    (hgap : ∀ m, a < m → m < b → ¬ m.Prime) : Nat.nth Nat.Prime (i + 1) = b := by
  have hc : Nat.count Nat.Prime b = i + 1 := by
    have h1 : Nat.count Nat.Prime (a + 1) = i + 1 := by
      rw [Nat.count_succ, ← h, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
        if_pos (Nat.prime_nth_prime i)]
    have h2 : ∀ t, a + 1 + t ≤ b → Nat.count Nat.Prime (a + 1 + t) = i + 1 := by
      intro t
      induction t with
      | zero => intro _; simpa using h1
      | succ t ih =>
        intro ht
        rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), if_neg (hgap _ (by omega) (by omega))]
    have h3 := h2 (b - (a + 1)) (by omega)
    rwa [show a + 1 + (b - (a + 1)) = b by omega] at h3
  rw [← hc]
  exact Nat.nth_count hb

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: L => decide (a < b) && isP b && gap a (b - a - 1) && chk b L

theorem chk_spec : ∀ (L : List ℕ) (a i : ℕ), Nat.nth Nat.Prime i = a → chk a L = true →
    ∀ j, j < L.length → Nat.nth Nat.Prime (i + 1 + j) = L.getD j 0 := by
  intro L
  induction L with
  | nil => intro a i _ _ j hj; simp at hj
  | cons b L ih =>
    intro a i h hc j hj
    unfold chk at hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hab, hp⟩, hg⟩, hr⟩ := hc
    have hb : Nat.nth Nat.Prime (i + 1) = b :=
      nth_step a b i h (isP_spec b hp) hab (fun m h1 h2 => gap_spec _ a hg m h1 (by omega))
    cases j with
    | zero => simpa using hb
    | succ j =>
      have := ih b (i + 1) hb hr j (by simpa using hj)
      rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega]
      simpa using this

theorem nth0 : Nat.nth Nat.Prime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by decide
  have := Nat.nth_count Nat.prime_two
  rwa [h] at this


def PL19 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

theorem pl19 : ∀ j, j < 19 → Nat.nth Nat.Prime (0 + 1 + j) = PL19.getD j 0 :=
  fun j hj => chk_spec PL19 2 0 nth0 (by decide +kernel) j (by
    have : PL19.length = 19 := by decide
    omega)

theorem n0 : Nat.nth Nat.Prime 0 = 2 := nth0
theorem n1 : Nat.nth Nat.Prime 1 = 3 := pl19 0 (by norm_num)
theorem n2 : Nat.nth Nat.Prime 2 = 5 := pl19 1 (by norm_num)
theorem n3 : Nat.nth Nat.Prime 3 = 7 := pl19 2 (by norm_num)
theorem n4 : Nat.nth Nat.Prime 4 = 11 := pl19 3 (by norm_num)
theorem n5 : Nat.nth Nat.Prime 5 = 13 := pl19 4 (by norm_num)
theorem n6 : Nat.nth Nat.Prime 6 = 17 := pl19 5 (by norm_num)
theorem n7 : Nat.nth Nat.Prime 7 = 19 := pl19 6 (by norm_num)
theorem n8 : Nat.nth Nat.Prime 8 = 23 := pl19 7 (by norm_num)
theorem n9 : Nat.nth Nat.Prime 9 = 29 := pl19 8 (by norm_num)
theorem n10 : Nat.nth Nat.Prime 10 = 31 := pl19 9 (by norm_num)
theorem n11 : Nat.nth Nat.Prime 11 = 37 := pl19 10 (by norm_num)
theorem n12 : Nat.nth Nat.Prime 12 = 41 := pl19 11 (by norm_num)
theorem n13 : Nat.nth Nat.Prime 13 = 43 := pl19 12 (by norm_num)
theorem n14 : Nat.nth Nat.Prime 14 = 47 := pl19 13 (by norm_num)
theorem n15 : Nat.nth Nat.Prime 15 = 53 := pl19 14 (by norm_num)
theorem n16 : Nat.nth Nat.Prime 16 = 59 := pl19 15 (by norm_num)
theorem n17 : Nat.nth Nat.Prime 17 = 61 := pl19 16 (by norm_num)
theorem n18 : Nat.nth Nat.Prime 18 = 67 := pl19 17 (by norm_num)
theorem n19 : Nat.nth Nat.Prime 19 = 71 := pl19 18 (by norm_num)

def E (k : ℕ) : ℕ :=
  (if k / 2 ^ 0 % 2 = 1 then 2 else 1) *
  (if k / 2 ^ 1 % 2 = 1 then 3 else 1) *
  (if k / 2 ^ 2 % 2 = 1 then 5 else 1) *
  (if k / 2 ^ 3 % 2 = 1 then 7 else 1) *
  (if k / 2 ^ 4 % 2 = 1 then 11 else 1) *
  (if k / 2 ^ 5 % 2 = 1 then 13 else 1) *
  (if k / 2 ^ 6 % 2 = 1 then 17 else 1) *
  (if k / 2 ^ 7 % 2 = 1 then 19 else 1) *
  (if k / 2 ^ 8 % 2 = 1 then 23 else 1) *
  (if k / 2 ^ 9 % 2 = 1 then 29 else 1) *
  (if k / 2 ^ 10 % 2 = 1 then 31 else 1) *
  (if k / 2 ^ 11 % 2 = 1 then 37 else 1) *
  (if k / 2 ^ 12 % 2 = 1 then 41 else 1) *
  (if k / 2 ^ 13 % 2 = 1 then 43 else 1) *
  (if k / 2 ^ 14 % 2 = 1 then 47 else 1) *
  (if k / 2 ^ 15 % 2 = 1 then 53 else 1) *
  (if k / 2 ^ 16 % 2 = 1 then 59 else 1) *
  (if k / 2 ^ 17 % 2 = 1 then 61 else 1) *
  (if k / 2 ^ 18 % 2 = 1 then 67 else 1) *
  (if k / 2 ^ 19 % 2 = 1 then 71 else 1)

theorem aE (k : ℕ) (hk : k < 2 ^ 20) : a019565 k = E k := by
  unfold a019565
  have hf : (Finset.range (k + 1)).filter (fun i => k / 2 ^ i % 2 = 1) =
      (Finset.range 20).filter (fun i => k / 2 ^ i % 2 = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨?_, h⟩
      by_contra hi
      have h1 : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : k / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [h2] at h
      exact absurd h (by decide)
    · rintro ⟨_, h⟩
      refine ⟨?_, h⟩
      by_contra hi
      have h1 : i < 2 ^ i := Nat.lt_two_pow_self
      have h2 : k / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [h2] at h
      exact absurd h (by decide)
  rw [hf, Finset.prod_filter]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19]
  rfl

def CERT0 : List (ℕ × ℕ × List ℕ) := [(85091, 6, [2, 5, 67, 127]), (80831, 7, [2, 5, 59, 137]), (1616621, 2, [2, 5, 80831]), (464777, 3, [2, 13, 41, 109]), (22309297, 5, [2, 3, 464777]), (103231, 3, [2, 3, 5, 31, 37]), (3234846617, 3, [2, 3917, 103231]), (200560490131, 34, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]), (279221, 3, [2, 5, 23, 607]), (987325457, 3, [2, 13, 17, 279221]), (3710369067407, 5, [2, 1879, 987325457]), (20283350901829, 2, [2, 3, 7, 457, 6703, 11261]), (41442397, 5, [2, 3, 17, 53, 3833]), (185413284179, 2, [2, 2237, 41442397]), (872184088778017, 10, [2, 3, 7, 185413284179]), (41077, 2, [2, 3, 7, 163]), (13062487, 6, [2, 3, 53, 41077]), (746573381999, 7, [2, 17, 41, 13062487]), (203067959903729, 3, [2, 17, 746573381999]), (307444891294245707, 2, [2, 757, 203067959903729]), (65349899, 2, [2, 3733, 8753]), (70577890921, 7, [2, 3, 5, 65349899]), (775932344695001107, 2, [2, 3, 41, 14897, 70577890921]), (30391, 3, [2, 3, 5, 1013]), (16584670422942077, 2, [2, 7, 13, 379, 1319, 2999, 30391]), (961380175077106319537, 3, [2, 3623, 16584670422942077]), (169837, 5, [2, 3, 14153]), (1019023, 3, [2, 3, 169837]), (2975501, 2, [2, 5, 11, 541]), (23804009, 3, [2, 2975501]), (19548063559901161830551, 17, [2, 5, 1459, 11047, 1019023, 23804009]), (47129, 3, [2, 43, 137]), (83069221, 2, [2, 3, 5, 13, 281, 379]), (672743, 5, [2, 7, 29, 1657]), (199131929, 3, [2, 37, 672743]), (32743006462834446066163, 2, [2, 3, 7, 47129, 83069221, 199131929]), (1309720258513377842646521, 6, [2, 5, 32743006462834446066163]), (52163, 2, [2, 11, 2371]), (104327, 5, [2, 52163]), (3129811, 2, [2, 3, 5, 104327])]
def CERT1 : List (ℕ × ℕ × List ℕ) := [(97236968149, 2, [2, 3, 863, 3129811]), (3178327, 3, [2, 3, 401, 1321]), (658021752119, 7, [2, 61, 1697, 3178327]), (511872321217155010061849, 3, [2, 97236968149, 658021752119]), (111588166025339792193483083, 2, [2, 109, 511872321217155010061849])]
def CERT : List (ℕ × ℕ × List ℕ) := CERT0 ++ CERT1

theorem CERTok : pchk [] CERT = true := by decide +kernel

/-- Every number that heads a certificate row is prime. -/
theorem pp (N : ℕ) (h : CERT.any (fun c => c.1 == N) = true) : N.Prime := by
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, he⟩ := h
  have hp := pchk_spec CERT [] (by simp) CERTok c hc
  have e : c.1 = N := by simpa using he
  rw [← e]
  exact hp

end OMA.P103785

open OMA.S_oeis_a103785 OMA.P103785 in
theorem OMA.solution : OMA.R_oeis_a103785_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 1 - 1 - 0) + E 0 = 3 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 2 - 1 - 0) + E 0 = 7 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 3 - 1 - 0) + E 0 = 31 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 4 - 1 - 0) + E 0 = 211 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 5 - 1 - 0) + E 0 = 2311 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨1, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 6 - 1 - 1) + E 1 = 15017 := by decide +kernel
    rw [e]
    exact isP_spec _ (by decide +kernel)
  · refine ⟨3, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 7 - 1 - 3) + E 3 = 85091 := by decide +kernel
    rw [e]
    exact pp 85091 (by decide +kernel)
  · refine ⟨3, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 8 - 1 - 3) + E 3 = 1616621 := by decide +kernel
    rw [e]
    exact pp 1616621 (by decide +kernel)
  · refine ⟨5, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 9 - 1 - 5) + E 5 = 22309297 := by decide +kernel
    rw [e]
    exact pp 22309297 (by decide +kernel)
  · refine ⟨1, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 10 - 1 - 1) + E 1 = 3234846617 := by decide +kernel
    rw [e]
    exact pp 3234846617 (by decide +kernel)
  · refine ⟨0, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 11 - 1 - 0) + E 0 = 200560490131 := by decide +kernel
    rw [e]
    exact pp 200560490131 (by decide +kernel)
  · refine ⟨1, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 12 - 1 - 1) + E 1 = 3710369067407 := by decide +kernel
    rw [e]
    exact pp 3710369067407 (by decide +kernel)
  · refine ⟨6, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 13 - 1 - 6) + E 6 = 20283350901829 := by decide +kernel
    rw [e]
    exact pp 20283350901829 (by decide +kernel)
  · refine ⟨6, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 14 - 1 - 6) + E 6 = 872184088778017 := by decide +kernel
    rw [e]
    exact pp 872184088778017 (by decide +kernel)
  · refine ⟨1, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 15 - 1 - 1) + E 1 = 307444891294245707 := by decide +kernel
    rw [e]
    exact pp 307444891294245707 (by decide +kernel)
  · refine ⟨11, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 16 - 1 - 11) + E 11 = 775932344695001107 := by decide +kernel
    rw [e]
    exact pp 775932344695001107 (by decide +kernel)
  · refine ⟨1, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 17 - 1 - 1) + E 1 = 961380175077106319537 := by decide +kernel
    rw [e]
    exact pp 961380175077106319537 (by decide +kernel)
  · refine ⟨3, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 18 - 1 - 3) + E 3 = 19548063559901161830551 := by decide +kernel
    rw [e]
    exact pp 19548063559901161830551 (by decide +kernel)
  · refine ⟨3, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 19 - 1 - 3) + E 3 = 1309720258513377842646521 := by decide +kernel
    rw [e]
    exact pp 1309720258513377842646521 (by decide +kernel)
  · refine ⟨4, by norm_num, ?_⟩
    rw [aE _ (by norm_num), aE _ (by norm_num)]
    have e : E (2 ^ 20 - 1 - 4) + E 4 = 111588166025339792193483083 := by decide +kernel
    rw [e]
    exact pp 111588166025339792193483083 (by decide +kernel)
