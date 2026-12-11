import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let exponent := n.divisors.gcd (fun d => d - 1)
    ∃ m : ℕ,
      1 ≤ m ∧
      m.divisors.card = n ∧
      (∀ k : ℕ, 1 ≤ k → k.divisors.card = n → m ≤ k) ∧
      1 ≤ exponent ∧
      (∃ b : ℕ, 2 ≤ b ∧ m = b ^ exponent) ∧
      (∀ (b e : ℕ), 2 ≤ b → 1 ≤ e → m = b ^ e → e ≤ exponent)
