import Target

/-!
Proof of Marcus's Conjecture (DD09)

For every integer `n ≥ 2`, let `M(n)` be the least positive integer with `n` positive divisors,
and let `a(n) = gcd {d - 1 | d ∣ n}`. We prove that `M(n)` is an `a(n)`-th power of an integer
`b ≥ 2` and that no larger exponent `e > a(n)` satisfies `M(n) = b ^ e` for `b ≥ 2`.

The upper bound `e ≤ a(n)` (in fact `e ∣ a(n)`) is proved by contradiction using 2-prime and
3-prime local optimality exchanges on `M(n)` together with Bertrand's postulate.
-/


/-- The `i`-th prime (0-indexed: `p 0 = 2, p 1 = 3, ...`). -/
private noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private lemma p_prime (i : ℕ) : Nat.Prime (p i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma p_strictMono : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma p_injective : Function.Injective p := p_strictMono.injective

private lemma p_ge_two (i : ℕ) : 2 ≤ p i := (p_prime i).two_le

private lemma p_pos (i : ℕ) : 0 < p i := (p_prime i).pos

private lemma p_succ_lt_two_mul (i : ℕ) : p (i + 1) < 2 * p i := by
  have hpi : Nat.Prime (p i) := p_prime i
  obtain ⟨q, hq, hgt, hle⟩ := Nat.bertrand (p i) hpi.ne_zero
  have hq_lt : q < 2 * p i := by
    apply lt_of_le_of_ne hle
    intro heq
    have h2dvd : 2 ∣ q := ⟨p i, heq⟩
    rcases (Nat.dvd_prime hq).mp h2dvd with h21 | h2q
    · omega
    · have := hpi.two_le; omega
  have hle_q : p (i + 1) ≤ q := by
    have hcount : p (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hlt_idx : i < Nat.count Nat.Prime q := by
      by_contra h
      push Not at h
      have := p_strictMono.monotone h
      rw [hcount] at this
      omega
    have hle_idx : i + 1 ≤ Nat.count Nat.Prime q := hlt_idx
    calc p (i + 1) ≤ p (Nat.count Nat.Prime q) := p_strictMono.monotone hle_idx
      _ = q := hcount
  exact lt_of_le_of_lt hle_q hq_lt

/-- If `a ^ k ≤ b ^ k` with `0 < k`, then `a ≤ b`. -/
private lemma le_of_pow_le_pow {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (Nat.pow_lt_pow_left hlt hk.ne'))

/-- Helper: product of `q ^ (F q)` over any finset containing `F.support`. -/
private lemma prod_pow_eq_finset_prod (F : ℕ →₀ ℕ) (S : Finset ℕ) (hS : F.support ⊆ S) :
    (F.prod fun q k => q ^ k) = ∏ q ∈ S, q ^ (F q) := by
  rw [Finsupp.prod]
  apply Finset.prod_subset hS
  intro q _ hq
  rw [Finsupp.notMem_support_iff.mp hq, pow_zero]

/-- Helper: `(m'.divisors).card` as a product over any finset containing `F.support`. -/
private lemma card_divisors_eq_finset_prod {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.factorization.support ⊆ S) :
    m.divisors.card = ∏ q ∈ S, (m.factorization q + 1) := by
  rw [Nat.card_divisors hm]
  apply Finset.prod_subset
  · intro q hq
    exact hS (by rwa [Nat.support_factorization])
  · intro q _ hq
    have : m.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hq
    simp [this]

/-- General 2-prime local optimality inequality for minimal `m` with `m.divisors.card = n`. -/
private lemma mod2_le {m n : ℕ} (hm_pos : 1 ≤ m) (hm_card : m.divisors.card = n)
    (hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k)
    {i j c₁ c₂ : ℕ} (hij : i ≠ j) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hprod : c₁ * c₂ = (m.factorization (p i) + 1) * (m.factorization (p j) + 1)) :
    p i ^ (m.factorization (p i) + 1) * p j ^ (m.factorization (p j) + 1) ≤
      p i ^ c₁ * p j ^ c₂ := by
  have hm_ne : m ≠ 0 := by omega
  let F := m.factorization
  let F' := (F.update (p i) (c₁ - 1)).update (p j) (c₂ - 1)
  have hpi_ne_pj : p i ≠ p j := fun h => hij (p_injective h)
  have hF'_prime : ∀ q ∈ F'.support, Nat.Prime q := by
    intro q hq
    have hq_ne : F' q ≠ 0 := Finsupp.mem_support_iff.mp hq
    by_cases hqj : q = p j
    · subst hqj; exact p_prime j
    · by_cases hqi : q = p i
      · subst hqi; exact p_prime i
      · have : F q ≠ 0 := by simpa [F', Finsupp.update_apply, hqj, hqi] using hq_ne
        exact Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
  let m' := F'.prod fun q k => q ^ k
  have hm'_pos : 1 ≤ m' := by
    have : 0 < m' := by
      change 0 < ∏ q ∈ F'.support, q ^ (F' q)
      apply Finset.prod_pos
      intro q hq
      exact pow_pos (hF'_prime q hq).pos _
    omega
  have hm'_ne : m' ≠ 0 := by omega
  have hm'_fac : m'.factorization = F' := Nat.factorization_prod_pow_eq_self hF'_prime
  let S : Finset ℕ := F.support ∪ {p i, p j}
  have hFS : F.support ⊆ S := Finset.subset_union_left
  have hF'S : F'.support ⊆ S := by
    intro q hq
    have hq_ne : F' q ≠ 0 := Finsupp.mem_support_iff.mp hq
    by_cases hqj : q = p j
    · subst hqj; simp [S]
    · by_cases hqi : q = p i
      · subst hqi; simp [S]
      · have : F q ≠ 0 := by simpa [F', Finsupp.update_apply, hqj, hqi] using hq_ne
        exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr this)
  have hpiS : p i ∈ S := by simp [S]
  have hpjS : p j ∈ S := by simp [S]
  let S0 := (S.erase (p i)).erase (p j)
  have hpj_erase : p j ∈ S.erase (p i) := Finset.mem_erase.mpr ⟨hpi_ne_pj.symm, hpjS⟩
  have hF'_pi : F' (p i) = c₁ - 1 := by simp [F', Finsupp.update_apply, hpi_ne_pj]
  have hF'_pj : F' (p j) = c₂ - 1 := by simp [F', Finsupp.update_apply]
  have hF'_S0 : ∀ q ∈ S0, F' q = F q := by
    intro q hq
    have hqj : q ≠ p j := (Finset.mem_erase.mp hq).1
    have hqi : q ≠ p i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    simp [F', Finsupp.update_apply, hqj, hqi]
  have hm'_card : m'.divisors.card = n := by
    rw [card_divisors_eq_finset_prod hm'_ne S (by rwa [hm'_fac]), hm'_fac,
        ← Finset.mul_prod_erase S _ hpiS, ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_erase,
        hF'_pi, hF'_pj, Nat.sub_add_cancel hc₁, Nat.sub_add_cancel hc₂, ← mul_assoc, hprod]
    rw [← hm_card, card_divisors_eq_finset_prod hm_ne S hFS,
        ← Finset.mul_prod_erase S _ hpiS, ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_erase,
        ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hF'_S0 q hq]
  have hle : m ≤ m' := hm_min m' hm'_pos hm'_card
  have hm_eq : m = p i ^ (F (p i)) * p j ^ (F (p j)) * ∏ q ∈ S0, q ^ (F q) := by
    have hm_prod : (F.prod fun q k => q ^ k) = m := Nat.prod_factorization_pow_eq_self hm_ne
    rw [← hm_prod, prod_pow_eq_finset_prod F S hFS,
        ← Finset.mul_prod_erase S _ hpiS, ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_erase,
        ← mul_assoc]
  have hm'_eq : m' = p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * ∏ q ∈ S0, q ^ (F q) := by
    change (F'.prod fun q k => q ^ k) = _
    rw [prod_pow_eq_finset_prod F' S hF'S,
        ← Finset.mul_prod_erase S _ hpiS, ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_erase,
        hF'_pi, hF'_pj, ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hF'_S0 q hq]
  have hR_pos : 0 < ∏ q ∈ S0, q ^ (F q) := by
    apply Finset.prod_pos
    intro q hq
    by_cases hFq : F q = 0
    · simp [hFq]
    · have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors
        (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      exact pow_pos hqp.pos _
  rw [hm_eq, hm'_eq] at hle
  have hpow_le : p i ^ (F (p i)) * p j ^ (F (p j)) ≤ p i ^ (c₁ - 1) * p j ^ (c₂ - 1) :=
    Nat.le_of_mul_le_mul_right hle hR_pos
  have hmul := Nat.mul_le_mul_right (p i * p j) hpow_le
  have hL : p i ^ (F (p i)) * p j ^ (F (p j)) * (p i * p j) =
      p i ^ (F (p i) + 1) * p j ^ (F (p j) + 1) := by
    rw [pow_succ, pow_succ]; ring
  have hR : p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * (p i * p j) = p i ^ c₁ * p j ^ c₂ := by
    have h1 : p i ^ (c₁ - 1) * p i = p i ^ c₁ := by rw [← pow_succ, Nat.sub_add_cancel hc₁]
    have h2 : p j ^ (c₂ - 1) * p j = p j ^ c₂ := by rw [← pow_succ, Nat.sub_add_cancel hc₂]
    calc p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * (p i * p j)
        = (p i ^ (c₁ - 1) * p i) * (p j ^ (c₂ - 1) * p j) := by ring
      _ = p i ^ c₁ * p j ^ c₂ := by rw [h1, h2]
  rw [hL, hR] at hmul
  exact hmul

/-- General 3-prime local optimality inequality for minimal `m` with `m.divisors.card = n`. -/
private lemma mod3_le {m n : ℕ} (hm_pos : 1 ≤ m) (hm_card : m.divisors.card = n)
    (hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k)
    {i j l c₁ c₂ c₃ : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃)
    (hprod : c₁ * c₂ * c₃ =
      (m.factorization (p i) + 1) * (m.factorization (p j) + 1) * (m.factorization (p l) + 1)) :
    p i ^ (m.factorization (p i) + 1) * p j ^ (m.factorization (p j) + 1) *
      p l ^ (m.factorization (p l) + 1) ≤ p i ^ c₁ * p j ^ c₂ * p l ^ c₃ := by
  have hm_ne : m ≠ 0 := by omega
  let F := m.factorization
  let F' := ((F.update (p i) (c₁ - 1)).update (p j) (c₂ - 1)).update (p l) (c₃ - 1)
  have hpi_ne_pj : p i ≠ p j := fun h => hij (p_injective h)
  have hpi_ne_pl : p i ≠ p l := fun h => hil (p_injective h)
  have hpj_ne_pl : p j ≠ p l := fun h => hjl (p_injective h)
  have hF'_prime : ∀ q ∈ F'.support, Nat.Prime q := by
    intro q hq
    have hq_ne : F' q ≠ 0 := Finsupp.mem_support_iff.mp hq
    by_cases hql : q = p l
    · subst hql; exact p_prime l
    · by_cases hqj : q = p j
      · subst hqj; exact p_prime j
      · by_cases hqi : q = p i
        · subst hqi; exact p_prime i
        · have : F q ≠ 0 := by simpa [F', Finsupp.update_apply, hql, hqj, hqi] using hq_ne
          exact Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
  let m' := F'.prod fun q k => q ^ k
  have hm'_pos : 1 ≤ m' := by
    have : 0 < m' := by
      change 0 < ∏ q ∈ F'.support, q ^ (F' q)
      apply Finset.prod_pos
      intro q hq
      exact pow_pos (hF'_prime q hq).pos _
    omega
  have hm'_ne : m' ≠ 0 := by omega
  have hm'_fac : m'.factorization = F' := Nat.factorization_prod_pow_eq_self hF'_prime
  let S : Finset ℕ := F.support ∪ {p i, p j, p l}
  have hFS : F.support ⊆ S := Finset.subset_union_left
  have hF'S : F'.support ⊆ S := by
    intro q hq
    have hq_ne : F' q ≠ 0 := Finsupp.mem_support_iff.mp hq
    by_cases hql : q = p l
    · subst hql; simp [S]
    · by_cases hqj : q = p j
      · subst hqj; simp [S]
      · by_cases hqi : q = p i
        · subst hqi; simp [S]
        · have : F q ≠ 0 := by simpa [F', Finsupp.update_apply, hql, hqj, hqi] using hq_ne
          exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr this)
  have hpiS : p i ∈ S := by simp [S]
  have hpjS : p j ∈ S := by simp [S]
  have hplS : p l ∈ S := by simp [S]
  have hpj_e1 : p j ∈ S.erase (p i) := Finset.mem_erase.mpr ⟨hpi_ne_pj.symm, hpjS⟩
  have hpl_e2 : p l ∈ (S.erase (p i)).erase (p j) :=
    Finset.mem_erase.mpr ⟨hpj_ne_pl.symm, Finset.mem_erase.mpr ⟨hpi_ne_pl.symm, hplS⟩⟩
  let S0 := ((S.erase (p i)).erase (p j)).erase (p l)
  have hF'_pi : F' (p i) = c₁ - 1 := by simp [F', Finsupp.update_apply, hpi_ne_pj, hpi_ne_pl]
  have hF'_pj : F' (p j) = c₂ - 1 := by simp [F', Finsupp.update_apply, hpj_ne_pl]
  have hF'_pl : F' (p l) = c₃ - 1 := by simp [F', Finsupp.update_apply]
  have hF'_S0 : ∀ q ∈ S0, F' q = F q := by
    intro q hq
    have hql : q ≠ p l := (Finset.mem_erase.mp hq).1
    have hqj : q ≠ p j := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqi : q ≠ p i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
    simp [F', Finsupp.update_apply, hql, hqj, hqi]
  have hm'_card : m'.divisors.card = n := by
    rw [card_divisors_eq_finset_prod hm'_ne S (by rwa [hm'_fac]), hm'_fac,
        ← Finset.mul_prod_erase S _ hpiS,
        ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_e1,
        ← Finset.mul_prod_erase ((S.erase (p i)).erase (p j)) _ hpl_e2,
        hF'_pi, hF'_pj, hF'_pl, Nat.sub_add_cancel hc₁, Nat.sub_add_cancel hc₂, Nat.sub_add_cancel hc₃,
        ← mul_assoc, ← mul_assoc, hprod]
    rw [← hm_card, card_divisors_eq_finset_prod hm_ne S hFS,
        ← Finset.mul_prod_erase S _ hpiS,
        ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_e1,
        ← Finset.mul_prod_erase ((S.erase (p i)).erase (p j)) _ hpl_e2,
        ← mul_assoc, ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hF'_S0 q hq]
  have hle : m ≤ m' := hm_min m' hm'_pos hm'_card
  have hm_eq : m = p i ^ (F (p i)) * p j ^ (F (p j)) * p l ^ (F (p l)) * ∏ q ∈ S0, q ^ (F q) := by
    have hm_prod : (F.prod fun q k => q ^ k) = m := Nat.prod_factorization_pow_eq_self hm_ne
    rw [← hm_prod, prod_pow_eq_finset_prod F S hFS,
        ← Finset.mul_prod_erase S _ hpiS,
        ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_e1,
        ← Finset.mul_prod_erase ((S.erase (p i)).erase (p j)) _ hpl_e2,
        ← mul_assoc, ← mul_assoc]
  have hm'_eq : m' = p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * p l ^ (c₃ - 1) * ∏ q ∈ S0, q ^ (F q) := by
    change (F'.prod fun q k => q ^ k) = _
    rw [prod_pow_eq_finset_prod F' S hF'S,
        ← Finset.mul_prod_erase S _ hpiS,
        ← Finset.mul_prod_erase (S.erase (p i)) _ hpj_e1,
        ← Finset.mul_prod_erase ((S.erase (p i)).erase (p j)) _ hpl_e2,
        hF'_pi, hF'_pj, hF'_pl, ← mul_assoc, ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hF'_S0 q hq]
  have hR_pos : 0 < ∏ q ∈ S0, q ^ (F q) := by
    apply Finset.prod_pos
    intro q hq
    by_cases hFq : F q = 0
    · simp [hFq]
    · have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors
        (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      exact pow_pos hqp.pos _
  rw [hm_eq, hm'_eq] at hle
  have hpow_le : p i ^ (F (p i)) * p j ^ (F (p j)) * p l ^ (F (p l)) ≤
      p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * p l ^ (c₃ - 1) :=
    Nat.le_of_mul_le_mul_right hle hR_pos
  have hmul := Nat.mul_le_mul_right (p i * p j * p l) hpow_le
  have hL : p i ^ (F (p i)) * p j ^ (F (p j)) * p l ^ (F (p l)) * (p i * p j * p l) =
      p i ^ (F (p i) + 1) * p j ^ (F (p j) + 1) * p l ^ (F (p l) + 1) := by
    rw [pow_succ, pow_succ, pow_succ]; ring
  have hR : p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * p l ^ (c₃ - 1) * (p i * p j * p l) =
      p i ^ c₁ * p j ^ c₂ * p l ^ c₃ := by
    have h1 : p i ^ (c₁ - 1) * p i = p i ^ c₁ := by rw [← pow_succ, Nat.sub_add_cancel hc₁]
    have h2 : p j ^ (c₂ - 1) * p j = p j ^ c₂ := by rw [← pow_succ, Nat.sub_add_cancel hc₂]
    have h3 : p l ^ (c₃ - 1) * p l = p l ^ c₃ := by rw [← pow_succ, Nat.sub_add_cancel hc₃]
    calc p i ^ (c₁ - 1) * p j ^ (c₂ - 1) * p l ^ (c₃ - 1) * (p i * p j * p l)
        = (p i ^ (c₁ - 1) * p i) * (p j ^ (c₂ - 1) * p j) * (p l ^ (c₃ - 1) * p l) := by ring
      _ = p i ^ c₁ * p j ^ c₂ * p l ^ c₃ := by rw [h1, h2, h3]
  rw [hL, hR] at hmul
  exact hmul

/-- If `e ∣ (q - 1)` for every prime `q ∣ d`, then `e ∣ (d - 1)` (for `1 ≤ d`). -/
private lemma dvd_sub_one_of_prime_dvd {e d : ℕ} (hd : 1 ≤ d)
    (h : ∀ q, Nat.Prime q → q ∣ d → e ∣ q - 1) : e ∣ d - 1 := by
  have hd_ne : d ≠ 0 := by omega
  have hmod : d ≡ 1 [MOD e] := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd1 : d = 1
      · subst hd1; rfl
      · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
        obtain ⟨k, rfl⟩ := hqd
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hd
        have hk_lt : k < q * k := lt_mul_of_one_lt_left (by omega) hq.one_lt
        have hk_mod : k ≡ 1 [MOD e] := ih k hk_lt hk_pos
          (fun r hr hrk => h r hr (dvd_mul_of_dvd_right hrk q)) (by omega)
        have hq_mod : q ≡ 1 [MOD e] := by
          obtain ⟨t, ht⟩ := h q hq (dvd_mul_right q k)
          have hq1 : 1 ≤ q := hq.one_lt.le
          have : q = e * t + 1 := by omega
          rw [this]
          exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right e t))
        simpa using hq_mod.mul hk_mod
  have h1 : 1 ≤ d := hd
  exact (Nat.modEq_iff_dvd' h1).mp hmod.symm

/-- Exchange lemma: if `f i = a * r` and `f s > r`, then `p s < p i ^ a`. -/
private lemma lt_pow_of_gt {m n i s a r : ℕ} (hm_pos : 1 ≤ m) (hm_card : m.divisors.card = n)
    (hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k)
    (his : i ≠ s) (ha : 2 ≤ a) (hr : 1 ≤ r)
    (hfi : m.factorization (p i) + 1 = a * r) (hfs : r < m.factorization (p s) + 1) :
    p s < p i ^ a := by
  set fs := m.factorization (p s) + 1
  have hle := mod2_le hm_pos hm_card hm_min his (c₁ := a * fs) (c₂ := r)
    (Nat.mul_pos (by omega) (by omega)) hr (by rw [hfi]; ring)
  rw [hfi] at hle
  -- p i ^ (a * r) * p s ^ fs ≤ p i ^ (a * fs) * p s ^ r
  have h1 : p s ^ (fs - r) ≤ (p i ^ a) ^ (fs - r) := by
    have hmul : p i ^ (a * r) * p s ^ r * p s ^ (fs - r) ≤
        p i ^ (a * r) * p s ^ r * (p i ^ a) ^ (fs - r) := by
      have hL : p i ^ (a * r) * p s ^ r * p s ^ (fs - r) = p i ^ (a * r) * p s ^ fs := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hfs.le]
      have hR : p i ^ (a * r) * p s ^ r * (p i ^ a) ^ (fs - r) = p i ^ (a * fs) * p s ^ r := by
        rw [← pow_mul]
        calc p i ^ (a * r) * p s ^ r * p i ^ (a * (fs - r))
            = (p i ^ (a * r) * p i ^ (a * (fs - r))) * p s ^ r := by ring
          _ = p i ^ (a * r + a * (fs - r)) * p s ^ r := by rw [← pow_add]
          _ = p i ^ (a * fs) * p s ^ r := by
              rw [← mul_add, Nat.add_sub_cancel' hfs.le]
      rw [hL, hR]; exact hle
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos (p_pos i) _) (pow_pos (p_pos s) _))
  have hps_le : p s ≤ p i ^ a := le_of_pow_le_pow (by omega) h1
  apply lt_of_le_of_ne hps_le
  intro heq
  have hprime : Nat.Prime (p i ^ a) := heq ▸ p_prime s
  have hnot : ¬ Nat.Prime (p i ^ a) := Nat.Prime.not_prime_pow (by omega)
  exact hnot hprime

/-- Exchange lemma: if `f i = a * r` and `f s < r`, then `p i ^ a < p s`. -/
private lemma pow_lt_of_lt {m n i s a r : ℕ} (hm_pos : 1 ≤ m) (hm_card : m.divisors.card = n)
    (hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k)
    (his : i ≠ s) (ha : 2 ≤ a) (hr : 1 ≤ r)
    (hfi : m.factorization (p i) + 1 = a * r) (hfs : m.factorization (p s) + 1 < r) :
    p i ^ a < p s := by
  set fs := m.factorization (p s) + 1
  have hfs_pos : 1 ≤ fs := Nat.succ_pos _
  have hle := mod2_le hm_pos hm_card hm_min his (c₁ := a * fs) (c₂ := r)
    (Nat.mul_pos (by omega) hfs_pos) hr (by rw [hfi]; ring)
  rw [hfi] at hle
  -- p i ^ (a * r) * p s ^ fs ≤ p i ^ (a * fs) * p s ^ r
  have h1 : (p i ^ a) ^ (r - fs) ≤ p s ^ (r - fs) := by
    have hmul : p i ^ (a * fs) * p s ^ fs * (p i ^ a) ^ (r - fs) ≤
        p i ^ (a * fs) * p s ^ fs * p s ^ (r - fs) := by
      have hL : p i ^ (a * fs) * p s ^ fs * (p i ^ a) ^ (r - fs) = p i ^ (a * r) * p s ^ fs := by
        rw [← pow_mul]
        calc p i ^ (a * fs) * p s ^ fs * p i ^ (a * (r - fs))
            = (p i ^ (a * fs) * p i ^ (a * (r - fs))) * p s ^ fs := by ring
          _ = p i ^ (a * fs + a * (r - fs)) * p s ^ fs := by rw [← pow_add]
          _ = p i ^ (a * r) * p s ^ fs := by
              rw [← mul_add, Nat.add_sub_cancel' hfs.le]
      have hR : p i ^ (a * fs) * p s ^ fs * p s ^ (r - fs) = p i ^ (a * fs) * p s ^ r := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hfs.le]
      rw [hL, hR]; exact hle
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos (p_pos i) _) (pow_pos (p_pos s) _))
  have hpa_le : p i ^ a ≤ p s := le_of_pow_le_pow (by omega) h1
  apply lt_of_le_of_ne hpa_le
  intro heq
  have hprime : Nat.Prime (p i ^ a) := heq.symm ▸ p_prime s
  have hnot : ¬ Nat.Prime (p i ^ a) := Nat.Prime.not_prime_pow (by omega)
  exact hnot hprime

/-- Core contradiction: if `m = b ^ e` is minimal with `τ(m) = n`, then no prime `r ∣ n`
can satisfy `¬ (e ∣ r - 1)`. -/
private lemma prime_dvd_sub_one {m n b e : ℕ}
    (hm_pos : 1 ≤ m) (hm_card : m.divisors.card = n)
    (hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k)
    (hm_eq : m = b ^ e) :
    ∀ q, Nat.Prime q → q ∣ n → e ∣ q - 1 := by
  intro q0 hq0 hq0_dvd
  by_contra hnot_dvd
  have hm_ne : m ≠ 0 := by omega
  let f : ℕ → ℕ := fun s => m.factorization (p s) + 1
  -- Every f s satisfies e ∣ f s - 1
  have hf_dvd : ∀ s, e ∣ f s - 1 := by
    intro s
    change e ∣ m.factorization (p s)
    rw [hm_eq, Nat.factorization_pow]
    exact dvd_mul_right e _
  -- Find an index i with q0 ∣ f i
  have hex_i : ∃ i, q0 ∣ f i := by
    have hprod : ∏ x ∈ m.primeFactors, (m.factorization x + 1) = n := by
      rw [← Nat.card_divisors hm_ne, hm_card]
    rw [← hprod] at hq0_dvd
    obtain ⟨x, hx_mem, hxq⟩ := (hq0.prime.dvd_finsetProd_iff (fun x => m.factorization x + 1)).mp hq0_dvd
    have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactors hx_mem
    refine ⟨Nat.count Nat.Prime x, ?_⟩
    dsimp only [f, p]
    rw [Nat.nth_count hxp]
    exact hxq
  obtain ⟨i, hi_dvd⟩ := hex_i
  obtain ⟨a0, ha0_eq⟩ := hi_dvd
  -- Both a0 and q0 are ≥ 2 and do not satisfy e ∣ _ - 1
  have ha0_ge2 : 2 ≤ a0 := by
    by_contra hlt
    have ha0_1 : a0 = 1 := by
      have ha0_ne0 : a0 ≠ 0 := by
        intro h0; subst h0; simp [f] at ha0_eq
      omega
    subst ha0_1
    have : f i = q0 := by omega
    rw [← this] at hnot_dvd
    exact hnot_dvd (hf_dvd i)
  have ha0_not_dvd : ¬ e ∣ a0 - 1 := by
    intro ha0_dvd
    have ha0_mod : a0 ≡ 1 [MOD e] := by
      obtain ⟨t, ht⟩ := ha0_dvd
      have : a0 = e * t + 1 := by omega
      rw [this]
      exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right e t))
    have hfi_mod : f i ≡ 1 [MOD e] := by
      obtain ⟨t, ht⟩ := hf_dvd i
      have hfi_pos : 1 ≤ f i := Nat.succ_pos _
      have : f i = e * t + 1 := by omega
      rw [this]
      exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right e t))
    have hq0_mod : q0 ≡ 1 [MOD e] := by
      have h1 : q0 * a0 ≡ q0 * 1 [MOD e] := Nat.ModEq.mul_left q0 ha0_mod
      rw [mul_one, ← ha0_eq] at h1
      exact h1.symm.trans hfi_mod
    exact hnot_dvd ((Nat.modEq_iff_dvd' hq0.one_lt.le).mp hq0_mod.symm)
  -- Symmetrize so f i = a * r with a ≥ r ≥ 2 and neither satisfies e ∣ _ - 1
  obtain ⟨a, r, hfi_eq, har_le, hr_ge2, ha_not, hr_not⟩ :
      ∃ a r, f i = a * r ∧ r ≤ a ∧ 2 ≤ r ∧ ¬ e ∣ a - 1 ∧ ¬ e ∣ r - 1 := by
    by_cases hle : q0 ≤ a0
    · exact ⟨a0, q0, by rw [ha0_eq, mul_comm], hle, hq0.two_le, ha0_not_dvd, hnot_dvd⟩
    · exact ⟨q0, a0, ha0_eq, by omega, ha0_ge2, hnot_dvd, ha0_not_dvd⟩
  have ha_ge2 : 2 ≤ a := le_trans hr_ge2 har_le
  have hf_ne_a : ∀ s, f s ≠ a := fun s hs => ha_not (hs ▸ hf_dvd s)
  have hf_ne_r : ∀ s, f s ≠ r := fun s hs => hr_not (hs ▸ hf_dvd s)
  -- Step 2: f (i + 1) > a
  have hfi1_gt_a : a < f (i + 1) := by
    by_contra hle
    have hlt : f (i + 1) < a := lt_of_le_of_ne (not_lt.mp hle) (hf_ne_a (i + 1))
    have hpow : p i ^ r < p (i + 1) := pow_lt_of_lt hm_pos hm_card hm_min (by omega) hr_ge2 (by omega)
      (by change f i = r * a; rw [hfi_eq, mul_comm]) hlt
    have hbert : p (i + 1) < 2 * p i := p_succ_lt_two_mul i
    have hsq : 2 * p i ≤ p i ^ r := by
      calc 2 * p i ≤ p i * p i := Nat.mul_le_mul_right (p i) (p_ge_two i)
        _ = p i ^ 2 := (sq (p i)).symm
        _ ≤ p i ^ r := Nat.pow_le_pow_right (p_pos i) hr_ge2
    omega
  -- Step 3: There exists s > i with f s < r (since m.primeFactors is finite)
  have hex_lt_r : ∃ s, i < s ∧ f s < r := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ m.primeFactors, q < B :=
      ⟨m.primeFactors.sup id + 1, fun q hq =>
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)⟩
    let s := max (i + 1) B
    have hps_gt : B ≤ p s := le_trans (le_max_right _ _) (StrictMono.id_le p_strictMono s)
    have hnot_mem : p s ∉ m.primeFactors := fun hmem => by linarith [hB (p s) hmem]
    have hfac0 : m.factorization (p s) = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hnot_mem
    refine ⟨s, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _), ?_⟩
    simp [f, hfac0]; omega
  classical
  let s0 := Nat.find hex_lt_r
  have hs0_spec : i < s0 ∧ f s0 < r := Nat.find_spec hex_lt_r
  have hs0_gt : i + 1 < s0 := by
    by_contra hle
    have : s0 = i + 1 := by omega
    rw [this] at hs0_spec
    omega
  let t := s0 - 1
  have ht_ge : i + 1 ≤ t := by omega
  have ht_succ : t + 1 = s0 := by omega
  have hft1_lt_r : f (t + 1) < r := ht_succ ▸ hs0_spec.2
  have hft_gt_r : r < f t := by
    have hge : r ≤ f t := by
      by_contra hlt
      push Not at hlt
      have := Nat.find_min hex_lt_r (m := t) (by omega)
      exact this ⟨by omega, hlt⟩
    exact lt_of_le_of_ne hge (hf_ne_r t).symm
  -- Sandwich: p t < p i ^ a < p (t + 1) < 2 * p t
  have hpt_lt : p t < p i ^ a :=
    lt_pow_of_gt hm_pos hm_card hm_min (by omega) ha_ge2 (by omega) hfi_eq hft_gt_r
  have hpa_lt : p i ^ a < p (t + 1) :=
    pow_lt_of_lt hm_pos hm_card hm_min (by omega) ha_ge2 (by omega) hfi_eq hft1_lt_r
  have hbert_t : p (t + 1) < 2 * p t := p_succ_lt_two_mul t
  -- Step 4: Case split on a < f t vs f t < a
  by_cases hft_gt_a : a < f t
  · -- Case 4A: f t > a
    have hpt_lt_r : p t < p i ^ r :=
      lt_pow_of_gt hm_pos hm_card hm_min (by omega) hr_ge2 (by omega)
        (by change f i = r * a; rw [hfi_eq, mul_comm]) hft_gt_a
    have har_eq : a = r := by
      by_contra hne
      have hlt : r + 1 ≤ a := by omega
      have h1 : 2 * p i ^ r ≤ p i ^ a := by
        calc 2 * p i ^ r ≤ p i * p i ^ r := Nat.mul_le_mul_right _ (p_ge_two i)
          _ = p i ^ (r + 1) := by rw [pow_succ']
          _ ≤ p i ^ a := Nat.pow_le_pow_right (p_pos i) hlt
      omega
    rw [har_eq] at hfi_eq hpa_lt hpt_lt
    -- 3-prime move at (i, t, t+1): (r^2, f t, f (t+1)) -> (f t * f (t+1), r, r)
    have hmod3 := mod3_le hm_pos hm_card hm_min
      (i := i) (j := t) (l := t + 1) (c₁ := f t * f (t + 1)) (c₂ := r) (c₃ := r)
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by omega) (by omega)
      (by change f t * f (t + 1) * r * r = f i * f t * f (t + 1); rw [hfi_eq]; ring)
    change p i ^ f i * p t ^ f t * p (t + 1) ^ f (t + 1) ≤
      p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ r at hmod3
    rw [hfi_eq] at hmod3
    set x := f t - r
    set y := r - f (t + 1)
    have hx_pos : 1 ≤ x := by omega
    have hy_pos : 1 ≤ y := by omega
    have hft_eq : f t = r + x := by omega
    have hft1_eq : f (t + 1) + y = r := by omega
    -- Show strict reverse inequality: p i ^ (f t * f (t+1)) * p t ^ r * p (t+1) ^ r < p i ^ (r * r) * p t ^ f t * p (t+1) ^ f (t+1)
    -- Equivalent after cancelling p t ^ r * p (t+1) ^ f (t+1) and multiplying by p i ^ (r * x):
    -- p i ^ (r * x) * p (t+1) ^ y < p i ^ (x * y + r * y) * p t ^ x
    have hkey : p i ^ (r * x) * p (t + 1) ^ y < p i ^ (x * y + r * y) * p t ^ x := by
      have hpt1_le : p (t + 1) < p i * p t :=
        lt_of_lt_of_le hbert_t (Nat.mul_le_mul_right (p t) (p_ge_two i))
      have hpir_lt : p i ^ r < p i * p t := lt_trans hpa_lt hpt1_le
      by_cases hxy : y ≤ x
      · have h1 : p (t + 1) ^ y < (p i * p t) ^ y := Nat.pow_lt_pow_left hpt1_le (by omega)
        have h2 : (p i ^ r) ^ (x - y) ≤ (p i * p t) ^ (x - y) :=
          Nat.pow_le_pow_left hpir_lt.le (x - y)
        have h3 : (p i ^ r) ^ (x - y) * p (t + 1) ^ y < (p i * p t) ^ (x - y) * (p i * p t) ^ y :=
          Nat.mul_lt_mul_of_le_of_lt h2 h1 (pow_pos (Nat.mul_pos (p_pos i) (p_pos t)) _)
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hxy, mul_pow] at h3
        have h4 := Nat.mul_lt_mul_of_pos_left h3 (pow_pos (p_pos i) (r * y))
        have hL : p i ^ (r * y) * (p i ^ (r * (x - y)) * p (t + 1) ^ y) =
            p i ^ (r * x) * p (t + 1) ^ y := by
          rw [← mul_assoc, ← pow_add, ← mul_add, Nat.add_sub_cancel' hxy]
        have hR : p i ^ (r * y) * (p i ^ x * p t ^ x) ≤ p i ^ (x * y + r * y) * p t ^ x := by
          rw [← mul_assoc, ← pow_add]
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right (p_pos i)
          have : x ≤ x * y := Nat.le_mul_of_pos_right x hy_pos
          omega
        rw [hL] at h4
        exact lt_of_lt_of_le h4 hR
      · have hxy' : x ≤ y := by omega
        have hpt1_lt_pir : p (t + 1) < p i ^ (r + 1) := by
          calc p (t + 1) < p i * p t := hpt1_le
            _ < p i * p i ^ r := Nat.mul_lt_mul_of_pos_left hpt_lt (p_pos i)
            _ = p i ^ (r + 1) := by rw [pow_succ']
        have h1 : p (t + 1) ^ x < (p i * p t) ^ x := Nat.pow_lt_pow_left hpt1_le (by omega)
        have h2 : p (t + 1) ^ (y - x) ≤ (p i ^ (r + 1)) ^ (y - x) :=
          Nat.pow_le_pow_left hpt1_lt_pir.le (y - x)
        have h3 : p (t + 1) ^ x * p (t + 1) ^ (y - x) <
            (p i * p t) ^ x * (p i ^ (r + 1)) ^ (y - x) :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos (pow_pos (p_pos i) _) _)
        rw [← pow_add, Nat.add_sub_cancel' hxy', mul_pow, ← pow_mul] at h3
        have h4 := Nat.mul_lt_mul_of_pos_left h3 (pow_pos (p_pos i) (r * x))
        have hR : p i ^ (r * x) * (p i ^ x * p t ^ x * p i ^ ((r + 1) * (y - x))) ≤
            p i ^ (x * y + r * y) * p t ^ x := by
          have heq_rhs : p i ^ (r * x) * (p i ^ x * p t ^ x * p i ^ ((r + 1) * (y - x))) =
              p i ^ (y + r * y) * p t ^ x := by
            have hexp : r * x + x + (r + 1) * (y - x) = y + r * y := by
              have : r * x + x = (r + 1) * x := by ring
              rw [this, ← mul_add, Nat.add_sub_cancel' hxy']; ring
            calc p i ^ (r * x) * (p i ^ x * p t ^ x * p i ^ ((r + 1) * (y - x)))
                = (p i ^ (r * x) * p i ^ x * p i ^ ((r + 1) * (y - x))) * p t ^ x := by ring
              _ = p i ^ (r * x + x + (r + 1) * (y - x)) * p t ^ x := by rw [← pow_add, ← pow_add]
              _ = p i ^ (y + r * y) * p t ^ x := by rw [hexp]
          rw [heq_rhs]
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right (p_pos i)
          have : y ≤ x * y := Nat.le_mul_of_pos_left y hx_pos
          omega
        exact lt_of_lt_of_le h4 hR
    -- Multiply hkey by p i ^ (f t * f (t+1)) * p t ^ r * p (t+1) ^ f (t+1) and compare with hmod3
    have hcontra : p i ^ (r * x) * (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ r) <
        p i ^ (r * x) * (p i ^ (r * r) * p t ^ f t * p (t + 1) ^ f (t + 1)) := by
      have hmul := Nat.mul_lt_mul_of_pos_right hkey
        (Nat.mul_pos (Nat.mul_pos (pow_pos (p_pos i) (f t * f (t + 1))) (pow_pos (p_pos t) r))
          (pow_pos (p_pos (t + 1)) (f (t + 1))))
      have hL : p i ^ (r * x) * p (t + 1) ^ y *
          (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ f (t + 1)) =
          p i ^ (r * x) * (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ r) := by
        calc p i ^ (r * x) * p (t + 1) ^ y *
              (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ f (t + 1))
            = p i ^ (r * x) * (p i ^ (f t * f (t + 1)) * p t ^ r *
                (p (t + 1) ^ f (t + 1) * p (t + 1) ^ y)) := by ring
          _ = p i ^ (r * x) * (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ r) := by
              rw [← pow_add, hft1_eq]
      have hR : p i ^ (x * y + r * y) * p t ^ x *
          (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ f (t + 1)) =
          p i ^ (r * x) * (p i ^ (r * r) * p t ^ f t * p (t + 1) ^ f (t + 1)) := by
        have hexp : x * y + r * y + f t * f (t + 1) = r * x + r * r := by
          zify [hft_eq, hft1_eq]
          have hft1_z : (f (t + 1) : ℤ) = r - y := by omega
          have hft_z : (f t : ℤ) = r + x := by omega
          rw [hft1_z]; ring
        calc p i ^ (x * y + r * y) * p t ^ x *
              (p i ^ (f t * f (t + 1)) * p t ^ r * p (t + 1) ^ f (t + 1))
            = (p i ^ (x * y + r * y) * p i ^ (f t * f (t + 1))) *
                (p t ^ r * p t ^ x) * p (t + 1) ^ f (t + 1) := by ring
          _ = p i ^ (x * y + r * y + f t * f (t + 1)) * p t ^ (r + x) *
                p (t + 1) ^ f (t + 1) := by rw [← pow_add, ← pow_add]
          _ = p i ^ (r * x + r * r) * p t ^ f t * p (t + 1) ^ f (t + 1) := by
              rw [hexp, ← hft_eq]
          _ = p i ^ (r * x) * (p i ^ (r * r) * p t ^ f t * p (t + 1) ^ f (t + 1)) := by
              rw [pow_add]; ring
      rw [hL, hR] at hmul
      exact hmul
    have := Nat.mul_le_mul_left (p i ^ (r * x)) hmod3
    omega
  · -- Case 4B: f t < a
    have hft_lt_a : f t < a := lt_of_le_of_ne (not_lt.mp hft_gt_a) (hf_ne_a t)
    have hex_lt_a : ∃ s, i < s ∧ f s < a := ⟨t, by omega, hft_lt_a⟩
    let j := Nat.find hex_lt_a
    have hj_spec : i < j ∧ f j < a := Nat.find_spec hex_lt_a
    have hj_le_t : j ≤ t := Nat.find_min' hex_lt_a ⟨by omega, hft_lt_a⟩
    have hj_gt : i + 1 < j := by
      by_contra hle
      have : j = i + 1 := by omega
      rw [this] at hj_spec
      omega
    have hfj1_gt_a : a < f (j - 1) := by
      have hge : a ≤ f (j - 1) := by
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex_lt_a (m := j - 1) (by omega) ⟨by omega, hlt⟩
      exact lt_of_le_of_ne hge (hf_ne_a (j - 1)).symm
    have hbert_j : p j < 2 * p (j - 1) := by
      have := p_succ_lt_two_mul (j - 1)
      rwa [Nat.sub_add_cancel (by omega)] at this
    -- Move 1 at (i, j-1, t+1): (a*r, f (j-1), f (t+1)) -> (f (j-1) * f (t+1), a, r)
    have hmove1 := mod3_le hm_pos hm_card hm_min
      (i := i) (j := j - 1) (l := t + 1) (c₁ := f (j - 1) * f (t + 1)) (c₂ := a) (c₃ := r)
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by omega) (by omega)
      (by change f (j - 1) * f (t + 1) * a * r = f i * f (j - 1) * f (t + 1); rw [hfi_eq]; ring)
    change p i ^ f i * p (j - 1) ^ f (j - 1) * p (t + 1) ^ f (t + 1) ≤
      p i ^ (f (j - 1) * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ r at hmove1
    rw [hfi_eq] at hmove1
    set u := f (j - 1) - a
    set y := r - f (t + 1)
    have hu_pos : 1 ≤ u := by omega
    have hy_pos : 1 ≤ y := by omega
    have hfj1_eq : f (j - 1) = a + u := by omega
    have hft1_eq : f (t + 1) + y = r := by omega
    -- Deduce: p i ^ (a * y) * p (j - 1) ^ u ≤ p i ^ (u * f (t + 1)) * p (t + 1) ^ y
    have hm1_clean : p i ^ (a * y) * p (j - 1) ^ u ≤ p i ^ (u * f (t + 1)) * p (t + 1) ^ y := by
      have hmul : p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
          (p i ^ (a * y) * p (j - 1) ^ u) ≤
          p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
          (p i ^ (u * f (t + 1)) * p (t + 1) ^ y) := by
        have hL : p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
            (p i ^ (a * y) * p (j - 1) ^ u) =
            p i ^ (a * r) * p (j - 1) ^ f (j - 1) * p (t + 1) ^ f (t + 1) := by
          calc p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
                (p i ^ (a * y) * p (j - 1) ^ u)
              = (p i ^ (a * f (t + 1)) * p i ^ (a * y)) * (p (j - 1) ^ a * p (j - 1) ^ u) *
                  p (t + 1) ^ f (t + 1) := by ring
            _ = p i ^ (a * f (t + 1) + a * y) * p (j - 1) ^ (a + u) * p (t + 1) ^ f (t + 1) := by
                rw [← pow_add, ← pow_add]
            _ = p i ^ (a * r) * p (j - 1) ^ f (j - 1) * p (t + 1) ^ f (t + 1) := by
                rw [← mul_add, hft1_eq, ← hfj1_eq]
        have hR : p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
            (p i ^ (u * f (t + 1)) * p (t + 1) ^ y) =
            p i ^ (f (j - 1) * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ r := by
          calc p i ^ (a * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ f (t + 1) *
                (p i ^ (u * f (t + 1)) * p (t + 1) ^ y)
              = (p i ^ (a * f (t + 1)) * p i ^ (u * f (t + 1))) * p (j - 1) ^ a *
                  (p (t + 1) ^ f (t + 1) * p (t + 1) ^ y) := by ring
            _ = p i ^ (a * f (t + 1) + u * f (t + 1)) * p (j - 1) ^ a *
                  p (t + 1) ^ (f (t + 1) + y) := by rw [← pow_add, ← pow_add]
            _ = p i ^ (f (j - 1) * f (t + 1)) * p (j - 1) ^ a * p (t + 1) ^ r := by
                rw [← add_mul, ← hfj1_eq, hft1_eq]
        rw [hL, hR]; exact hmove1
      exact Nat.le_of_mul_le_mul_left hmul
        (Nat.mul_pos (Nat.mul_pos (pow_pos (p_pos i) _) (pow_pos (p_pos (j - 1)) _))
          (pow_pos (p_pos (t + 1)) _))
    -- Check j = t vs j < t
    by_cases hjt : j = t
    · -- If j = t, then p (j - 1) < p i ^ r, so p t < 2 * p i ^ r, so p (t+1) < 4 * p i ^ r ≤ p i ^ a
      have hpj1_lt : p (j - 1) < p i ^ r := by
        have h1 : p (j - 1) ^ u < (p i ^ r) ^ u := by
          have hpt1_lt : p (t + 1) < p i ^ (a + 1) := by
            calc p (t + 1) < 2 * p t := hbert_t
              _ ≤ p i * p t := Nat.mul_le_mul_right _ (p_ge_two i)
              _ < p i * p i ^ a := Nat.mul_lt_mul_of_pos_left hpt_lt (p_pos i)
              _ = p i ^ (a + 1) := by rw [pow_succ']
          have h2 : p i ^ (a * y) * p (j - 1) ^ u < p i ^ (u * f (t + 1)) * (p i ^ (a + 1)) ^ y :=
            lt_of_le_of_lt hm1_clean
              (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpt1_lt (by omega))
                (pow_pos (p_pos i) _))
          rw [← pow_mul, ← pow_add] at h2
          have hexp_le : u * f (t + 1) + (a + 1) * y ≤ a * y + r * u := by
            have : u * f (t + 1) + y ≤ u * r := by
              calc u * f (t + 1) + y ≤ u * f (t + 1) + u * y := by
                    have : y ≤ u * y := Nat.le_mul_of_pos_left y hu_pos; omega
                _ = u * (f (t + 1) + y) := by rw [← mul_add]
                _ = u * r := by rw [hft1_eq]
            have : (a + 1) * y = a * y + y := by ring
            rw [this]; linarith
          have h3 : p i ^ (u * f (t + 1) + (a + 1) * y) ≤ p i ^ (a * y) * (p i ^ r) ^ u := by
            rw [← pow_mul, ← pow_add]
            exact Nat.pow_le_pow_right (p_pos i) hexp_le
          exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 h3)
        by_contra hge
        push Not at hge
        exact absurd h1 (not_lt.mpr (Nat.pow_le_pow_left hge u))
      have hpt_lt2 : p t < 2 * p i ^ r := by
        rw [← hjt]
        exact lt_trans hbert_j (Nat.mul_lt_mul_of_pos_left hpj1_lt (by omega))
      have hpt1_lt4 : p (t + 1) < 4 * p i ^ r := by omega
      have ha_ge_r2 : r + 2 ≤ a := by omega
      have h4_le : 4 * p i ^ r ≤ p i ^ a := by
        calc 4 * p i ^ r = 2 ^ 2 * p i ^ r := by norm_num
          _ ≤ p i ^ 2 * p i ^ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (p_ge_two i) 2)
          _ = p i ^ (r + 2) := by rw [← pow_add, add_comm]
          _ ≤ p i ^ a := Nat.pow_le_pow_right (p_pos i) ha_ge_r2
      omega
    · -- j < t: Move 2 at (i, j, t): (a*r, f j, f t) -> (f j * f t, a, r)
      have hj_lt_t : j < t := lt_of_le_of_ne hj_le_t hjt
      have hmove2 := mod3_le hm_pos hm_card hm_min
        (i := i) (j := j) (l := t) (c₁ := f j * f t) (c₂ := a) (c₃ := r)
        (by omega) (by omega) (by omega)
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by omega) (by omega)
        (by change f j * f t * a * r = f i * f j * f t; rw [hfi_eq]; ring)
      change p i ^ f i * p j ^ f j * p t ^ f t ≤
        p i ^ (f j * f t) * p j ^ a * p t ^ r at hmove2
      rw [hfi_eq] at hmove2
      set v := a - f j
      set w := f t - r
      have hv_pos : 1 ≤ v := by omega
      have hw_pos : 1 ≤ w := by omega
      have hfj_eq : f j + v = a := by omega
      have hft_eq : r + w = f t := by omega
      -- Deduce: p i ^ (v * w + r * v) * p t ^ w ≤ p i ^ (a * w) * p j ^ v
      have hm2_clean : p i ^ (v * w + r * v) * p t ^ w ≤ p i ^ (a * w) * p j ^ v := by
        have hmul : p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (v * w + r * v) * p t ^ w) ≤
            p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (a * w) * p j ^ v) := by
          have hexp_L : f j * f t + (v * w + r * v) = a * r + a * w := by
            have : f j * f t + (v * w + r * v) = f j * f t + v * (r + w) := by ring
            rw [this, hft_eq, ← add_mul, hfj_eq, ← hft_eq]; ring
          have hL : p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (v * w + r * v) * p t ^ w) =
              p i ^ (a * w) * (p i ^ (a * r) * p j ^ f j * p t ^ f t) := by
            calc p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (v * w + r * v) * p t ^ w)
                = (p i ^ (f j * f t) * p i ^ (v * w + r * v)) * p j ^ f j *
                    (p t ^ r * p t ^ w) := by ring
              _ = p i ^ (f j * f t + (v * w + r * v)) * p j ^ f j * p t ^ (r + w) := by
                  rw [← pow_add, ← pow_add]
              _ = p i ^ (a * w + a * r) * p j ^ f j * p t ^ f t := by
                  rw [hexp_L, add_comm (a * r), hft_eq]
              _ = p i ^ (a * w) * (p i ^ (a * r) * p j ^ f j * p t ^ f t) := by
                  rw [pow_add]; ring
          have hR : p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (a * w) * p j ^ v) =
              p i ^ (a * w) * (p i ^ (f j * f t) * p j ^ a * p t ^ r) := by
            calc p i ^ (f j * f t) * p j ^ f j * p t ^ r * (p i ^ (a * w) * p j ^ v)
                = p i ^ (a * w) * (p i ^ (f j * f t) * (p j ^ f j * p j ^ v) * p t ^ r) := by ring
              _ = p i ^ (a * w) * (p i ^ (f j * f t) * p j ^ a * p t ^ r) := by
                  rw [← pow_add, hfj_eq]
          rw [hL, hR]
          exact Nat.mul_le_mul_left _ hmove2
        exact Nat.le_of_mul_le_mul_left hmul
          (Nat.mul_pos (Nat.mul_pos (pow_pos (p_pos i) _) (pow_pos (p_pos j) _))
            (pow_pos (p_pos t) _))
      -- Raise hm1_clean to v and hm2_clean to u
      have hm1_v : p i ^ (a * y * v) * p (j - 1) ^ (u * v) ≤
          p i ^ (u * f (t + 1) * v) * p (t + 1) ^ (y * v) := by
        have := Nat.pow_le_pow_left hm1_clean v
        simpa only [mul_pow, ← pow_mul] using this
      have hm2_u : p i ^ ((v * w + r * v) * u) * p t ^ (w * u) ≤
          p i ^ (a * w * u) * p j ^ (v * u) := by
        have := Nat.pow_le_pow_left hm2_clean u
        simpa only [mul_pow, ← pow_mul] using this
      have hbert_uv : p j ^ (v * u) < 2 ^ (v * u) * p (j - 1) ^ (u * v) := by
        rw [mul_comm u v, ← mul_pow]
        exact Nat.pow_lt_pow_left hbert_j (Nat.mul_pos hv_pos hu_pos).ne'
      -- Combine hm2_u, hbert_uv, hm1_v:
      -- p i ^ (u * v * w + u * v * y + a * y * v) * p t ^ (w * u) < 2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v)
      have hcomb : p i ^ (u * v * w + u * v * y + a * y * v) * p t ^ (w * u) <
          2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v) := by
        have h1 : p i ^ ((v * w + r * v) * u) * p t ^ (w * u) <
            p i ^ (a * w * u) * (2 ^ (v * u) * p (j - 1) ^ (u * v)) :=
          lt_of_le_of_lt hm2_u (Nat.mul_lt_mul_of_pos_left hbert_uv (pow_pos (p_pos i) _))
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (pow_pos (p_pos i) (a * y * v))
        have h3 : p i ^ (a * y * v) * (p i ^ (a * w * u) * (2 ^ (v * u) * p (j - 1) ^ (u * v))) ≤
            p i ^ (u * f (t + 1) * v) * (2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v)) := by
          calc p i ^ (a * y * v) * (p i ^ (a * w * u) * (2 ^ (v * u) * p (j - 1) ^ (u * v)))
              = (2 ^ (v * u) * p i ^ (a * w * u)) * (p i ^ (a * y * v) * p (j - 1) ^ (u * v)) := by ring
            _ ≤ (2 ^ (v * u) * p i ^ (a * w * u)) *
                  (p i ^ (u * f (t + 1) * v) * p (t + 1) ^ (y * v)) :=
                Nat.mul_le_mul_left _ hm1_v
            _ = p i ^ (u * f (t + 1) * v) *
                  (2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v)) := by ring
        have h4 := lt_of_lt_of_le h2 h3
        have hL_eq : p i ^ (a * y * v) * (p i ^ ((v * w + r * v) * u) * p t ^ (w * u)) =
            p i ^ (u * f (t + 1) * v) *
              (p i ^ (u * v * w + u * v * y + a * y * v) * p t ^ (w * u)) := by
          have hexp : a * y * v + (v * w + r * v) * u =
              u * f (t + 1) * v + (u * v * w + u * v * y + a * y * v) := by
            have : r * v * u = u * f (t + 1) * v + u * v * y := by
              have : r = f (t + 1) + y := hft1_eq.symm
              rw [this]; ring
            linarith
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp]
        rw [hL_eq] at h4
        exact Nat.lt_of_mul_lt_mul_left h4
      -- Now split on y * v ≤ w * u vs w * u < y * v
      by_cases hyw : y * v ≤ w * u
      · -- Cancel p i ^ (a * y * v)
        have hcancel : p i ^ (u * v * w + u * v * y) * p t ^ (w * u) <
            2 ^ (v * u) * p i ^ (a * (w * u - y * v)) * p (t + 1) ^ (y * v) := by
          have hL : p i ^ (a * y * v) * (p i ^ (u * v * w + u * v * y) * p t ^ (w * u)) =
              p i ^ (u * v * w + u * v * y + a * y * v) * p t ^ (w * u) := by
            rw [← mul_assoc, ← pow_add, add_comm (a * y * v)]
          have hR : p i ^ (a * y * v) *
              (2 ^ (v * u) * p i ^ (a * (w * u - y * v)) * p (t + 1) ^ (y * v)) =
              2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v) := by
            calc p i ^ (a * y * v) *
                  (2 ^ (v * u) * p i ^ (a * (w * u - y * v)) * p (t + 1) ^ (y * v))
                = 2 ^ (v * u) * (p i ^ (a * (y * v)) * p i ^ (a * (w * u - y * v))) *
                    p (t + 1) ^ (y * v) := by ring
              _ = 2 ^ (v * u) * p i ^ (a * (y * v + (w * u - y * v))) *
                    p (t + 1) ^ (y * v) := by rw [← pow_add, ← mul_add]
              _ = 2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v) := by
                  rw [Nat.add_sub_cancel' hyw, ← mul_assoc]
          rw [← hL, ← hR] at hcomb
          exact Nat.lt_of_mul_lt_mul_left hcomb
        have hpa_le : p i ^ a ≤ 2 * p t := (lt_trans hpa_lt hbert_t).le
        have hRHS_le : 2 ^ (v * u) * p i ^ (a * (w * u - y * v)) * p (t + 1) ^ (y * v) ≤
            2 ^ (v * u + w * u) * p t ^ (w * u) := by
          have h1 : p i ^ (a * (w * u - y * v)) ≤ (2 * p t) ^ (w * u - y * v) := by
            rw [pow_mul]; exact Nat.pow_le_pow_left hpa_le _
          have h2 : p (t + 1) ^ (y * v) ≤ (2 * p t) ^ (y * v) :=
            Nat.pow_le_pow_left hbert_t.le _
          calc 2 ^ (v * u) * p i ^ (a * (w * u - y * v)) * p (t + 1) ^ (y * v)
              ≤ 2 ^ (v * u) * (2 * p t) ^ (w * u - y * v) * (2 * p t) ^ (y * v) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
            _ = 2 ^ (v * u) * ((2 * p t) ^ (w * u - y * v) * (2 * p t) ^ (y * v)) := by ring
            _ = 2 ^ (v * u) * (2 * p t) ^ (w * u) := by
                rw [← pow_add, Nat.sub_add_cancel hyw]
            _ = 2 ^ (v * u + w * u) * p t ^ (w * u) := by
                rw [mul_pow, ← mul_assoc, ← pow_add]
        have hLHS_ge : 2 ^ (v * u + w * u) * p t ^ (w * u) ≤
            p i ^ (u * v * w + u * v * y) * p t ^ (w * u) := by
          apply Nat.mul_le_mul_right
          have hexp : v * u + w * u ≤ u * v * w + u * v * y := by
            have h1 : v * u ≤ u * v * y := by
              calc v * u = u * v := mul_comm v u
                _ ≤ u * v * y := Nat.le_mul_of_pos_right _ hy_pos
            have h2 : w * u ≤ u * v * w := by
              calc w * u = u * w := mul_comm w u
                _ ≤ u * w * v := Nat.le_mul_of_pos_right _ hv_pos
                _ = u * v * w := by ring
            omega
          calc 2 ^ (v * u + w * u) ≤ 2 ^ (u * v * w + u * v * y) :=
                Nat.pow_le_pow_right (by omega) hexp
            _ ≤ p i ^ (u * v * w + u * v * y) :=
                Nat.pow_le_pow_left (p_ge_two i) _
        omega
      · -- w * u < y * v: cancel p i ^ (a * w * u)
        have hwy : w * u ≤ y * v := by omega
        have hcancel : p i ^ (u * v * w + u * v * y + a * (y * v - w * u)) * p t ^ (w * u) <
            2 ^ (v * u) * p (t + 1) ^ (y * v) := by
          have hL : p i ^ (a * w * u) *
              (p i ^ (u * v * w + u * v * y + a * (y * v - w * u)) * p t ^ (w * u)) =
              p i ^ (u * v * w + u * v * y + a * y * v) * p t ^ (w * u) := by
            have hexp : a * w * u + (u * v * w + u * v * y + a * (y * v - w * u)) =
                u * v * w + u * v * y + a * y * v := by
              have hsub : a * (w * u) + a * (y * v - w * u) = a * (y * v) := by
                rw [← mul_add, Nat.add_sub_cancel' hwy]
              linarith
            rw [← mul_assoc, ← pow_add, hexp]
          have hR : p i ^ (a * w * u) * (2 ^ (v * u) * p (t + 1) ^ (y * v)) =
              2 ^ (v * u) * p i ^ (a * w * u) * p (t + 1) ^ (y * v) := by ring
          rw [← hL, ← hR] at hcomb
          exact Nat.lt_of_mul_lt_mul_left hcomb
        have hpt1_le2pa : p (t + 1) ≤ 2 * p i ^ a :=
          (lt_trans hbert_t (Nat.mul_lt_mul_of_pos_left hpt_lt (by omega))).le
        have hRHS_le : 2 ^ (v * u) * p (t + 1) ^ (y * v) ≤
            2 ^ (v * u + y * v) * p i ^ (a * (y * v - w * u)) * p t ^ (w * u) := by
          have h1 : p (t + 1) ^ (w * u) ≤ (2 * p t) ^ (w * u) :=
            Nat.pow_le_pow_left hbert_t.le _
          have h2 : p (t + 1) ^ (y * v - w * u) ≤ (2 * p i ^ a) ^ (y * v - w * u) :=
            Nat.pow_le_pow_left hpt1_le2pa _
          calc 2 ^ (v * u) * p (t + 1) ^ (y * v)
              = 2 ^ (v * u) * (p (t + 1) ^ (w * u) * p (t + 1) ^ (y * v - w * u)) := by
                rw [← pow_add, Nat.add_sub_cancel' hwy]
            _ ≤ 2 ^ (v * u) * ((2 * p t) ^ (w * u) * (2 * p i ^ a) ^ (y * v - w * u)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
            _ = 2 ^ (v * u) * (2 ^ (w * u) * 2 ^ (y * v - w * u)) *
                  (p i ^ a) ^ (y * v - w * u) * p t ^ (w * u) := by
                rw [mul_pow, mul_pow]; ring
            _ = 2 ^ (v * u + y * v) * p i ^ (a * (y * v - w * u)) * p t ^ (w * u) := by
                rw [← pow_add, Nat.add_sub_cancel' hwy, ← pow_add, ← pow_mul]
        have hLHS_ge : 2 ^ (v * u + y * v) * p i ^ (a * (y * v - w * u)) * p t ^ (w * u) ≤
            p i ^ (u * v * w + u * v * y + a * (y * v - w * u)) * p t ^ (w * u) := by
          rw [pow_add (p i) (u * v * w + u * v * y)]
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          have hexp : v * u + y * v ≤ u * v * w + u * v * y := by
            have h1 : v * u ≤ u * v * w := by
              calc v * u = u * v := mul_comm v u
                _ ≤ u * v * w := Nat.le_mul_of_pos_right _ hw_pos
            have h2 : y * v ≤ u * v * y := by
              calc y * v = v * y := mul_comm y v
                _ ≤ v * y * u := Nat.le_mul_of_pos_right _ hu_pos
                _ = u * v * y := by ring
            omega
          calc 2 ^ (v * u + y * v) ≤ 2 ^ (u * v * w + u * v * y) :=
                Nat.pow_le_pow_right (by omega) hexp
            _ ≤ p i ^ (u * v * w + u * v * y) :=
                Nat.pow_le_pow_left (p_ge_two i) _
        omega


theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  set g := n.divisors.gcd (fun d => d - 1)
  -- Existence of least positive integer m with m.divisors.card = n
  have hex : ∃ m, 1 ≤ m ∧ m.divisors.card = n := by
    refine ⟨2 ^ (n - 1), Nat.one_le_pow _ _ (by omega), ?_⟩
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    omega
  classical
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ m.divisors.card = n := Nat.find_spec hex
  have hm_pos : 1 ≤ m := hm_spec.1
  have hm_ne : m ≠ 0 := by omega
  have hm_card : m.divisors.card = n := hm_spec.2
  have hm_min : ∀ k, 1 ≤ k → k.divisors.card = n → m ≤ k := fun k hk1 hk2 =>
    Nat.find_min' hex ⟨hk1, hk2⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hm_card
    simp at hm_card
    omega
  -- 1 ≤ g
  have hg_pos : 1 ≤ g := by
    have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hg_dvd : g ∣ n - 1 := Finset.gcd_dvd hn_mem
    have hg_ne : g ≠ 0 := by
      intro hg0
      rw [hg0, zero_dvd_iff] at hg_dvd
      omega
    omega
  -- m = b ^ g for some b ≥ 2
  have hpow_g : ∃ b, 2 ≤ b ∧ m = b ^ g := by
    have hdvd_exp : ∀ q, g ∣ m.factorization q := by
      intro q
      by_cases hq : q ∈ m.primeFactors
      · have hdvd_n : m.factorization q + 1 ∣ n := by
          rw [← hm_card, Nat.card_divisors hm_ne]
          exact Finset.dvd_prod_of_mem _ hq
        have hmem : m.factorization q + 1 ∈ n.divisors :=
          Nat.mem_divisors.mpr ⟨hdvd_n, by omega⟩
        have hdvd : g ∣ m.factorization q + 1 - 1 := Finset.gcd_dvd (f := fun d => d - 1) hmem
        simpa using hdvd
      · have : m.factorization q = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hq
        simp [this]
    let b := m.factorization.prod fun q k => q ^ (k / g)
    have hbg : b ^ g = m := by
      calc b ^ g = ∏ q ∈ m.factorization.support, (q ^ (m.factorization q / g)) ^ g := by
            change (∏ q ∈ m.factorization.support, q ^ (m.factorization q / g)) ^ g = _
            rw [Finset.prod_pow]
        _ = ∏ q ∈ m.factorization.support, q ^ (m.factorization q) := by
            apply Finset.prod_congr rfl
            intro q _
            rw [← pow_mul, Nat.div_mul_cancel (hdvd_exp q)]
        _ = m := Nat.prod_factorization_pow_eq_self hm_ne
    have hb_ge2 : 2 ≤ b := by
      by_contra hlt
      have hb_le1 : b ≤ 1 := by omega
      have : b ^ g ≤ 1 := by
        calc b ^ g ≤ 1 ^ g := Nat.pow_le_pow_left hb_le1 g
          _ = 1 := one_pow g
      omega
    exact ⟨b, hb_ge2, hbg.symm⟩
  -- Every b ≥ 2, e ≥ 1 with m = b ^ e satisfies e ≤ g
  have hmax : ∀ b e, 2 ≤ b → 1 ≤ e → m = b ^ e → e ≤ g := by
    intro b e hb he hmeq
    have he_dvd_g : e ∣ g := by
      rw [Finset.dvd_gcd_iff]
      intro d hd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      exact dvd_sub_one_of_prime_dvd hd_pos fun q hq hqd =>
        prime_dvd_sub_one hm_pos hm_card hm_min hmeq q hq (dvd_trans hqd hd_dvd)
    exact Nat.le_of_dvd (by omega) he_dvd_g
  exact ⟨m, hm_pos, hm_card, hm_min, hg_pos, hpow_g, hmax⟩
