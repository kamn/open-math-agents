import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
Reduction of step `oeis-a402155.R1.H4` (bounded discrepancy of every landing count of the
A402155 rotor walk). Credit: @kamn.

Let `S(N) = 2 (c(N,0) + c(N,1)) - N`: the integer walk that rises for a landing at `0` or `1`
and falls for every other landing. If the discrepancies at a fixed site `m` and at `0` differ by
a bounded amount (H1: a dipole has an absolutely summable rotor potential, unlike a single
site) and `q 0 + q 1 = 1/2` (H2), then `S(N) = 2 (e(N,0) + e(N,1))` with
`e(N,m) = c(N,m) - N q(m)`, so bounded discrepancy at every site follows from the two one-sided
bounds on `S` (H3, H4).
-/

namespace OMA.R_oeis_a402155_R1_H4_R1
open OMA.S_oeis_a402155

/-- The discrepancies at a fixed site and at the origin differ by a bounded amount. -/
def H1 : Prop := ∀ m : ℤ, ∃ D : ℝ, ∀ N : ℕ,
    |((c N m : ℝ) - N * q m) - ((c N 0 : ℝ) - N * q 0)| ≤ D

/-- A random walk from `(0,1)` lands at `0` or `1` with probability one half. -/
def H2 : Prop := q 0 + q 1 = 1 / 2

/-- The score `2 (c(N,0) + c(N,1)) - N` is bounded above. -/
def H3 : Prop := ∃ B : ℤ, ∀ N : ℕ, 2 * ((c N 0 : ℤ) + c N 1) - N ≤ B

/-- The score `2 (c(N,0) + c(N,1)) - N` is bounded below. -/
def H4 : Prop := ∃ B : ℤ, ∀ N : ℕ, (N : ℤ) - 2 * ((c N 0 : ℤ) + c N 1) ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a402155_R1.H4 := by
  intro h1 h2 ⟨B₃, h3⟩ ⟨B₄, h4⟩ m
  obtain ⟨D₁, hD₁⟩ := h1 1
  obtain ⟨Dm, hDm⟩ := h1 m
  refine ⟨(|(B₃ : ℝ)| + |(B₄ : ℝ)| + D₁) / 2 + Dm, fun N => ?_⟩
  have u : (2 * ((c N 0 : ℝ) + c N 1) - N) ≤ B₃ := by exact_mod_cast h3 N
  have l : ((N : ℝ) - 2 * ((c N 0 : ℝ) + c N 1)) ≤ B₄ := by exact_mod_cast h4 N
  have d1 := abs_le.mp (hD₁ N)
  have dm := abs_le.mp (hDm N)
  have a3 := le_abs_self (B₃ : ℝ)
  have a4 := le_abs_self (B₄ : ℝ)
  have hq : (N : ℝ) * q 1 = N / 2 - N * q 0 := by
    have h2' : q 0 + q 1 = 1 / 2 := h2
    have : q 1 = 1 / 2 - q 0 := by linarith
    rw [this]; ring
  have n3 := abs_nonneg (B₃ : ℝ)
  have n4 := abs_nonneg (B₄ : ℝ)
  rw [hq] at d1
  rw [abs_le]
  constructor <;> linarith [d1.1, d1.2, dm.1, dm.2]

end OMA.R_oeis_a402155_R1_H4_R1
