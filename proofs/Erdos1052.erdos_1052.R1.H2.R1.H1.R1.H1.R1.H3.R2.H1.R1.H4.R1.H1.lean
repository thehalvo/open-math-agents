import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! The factors 134382593 and 3499 force two units of weight at 5. -/

open Erdos1052R2H1R1Helpers

private theorem forced_prime : Nat.Prime 134382593 := by
  apply lucas_primality 134382593 (5 : ZMod 134382593)
  · change (5 : ZMod 134382593) ^ 134382592 = 1
    reduce_mod_char
  intro q hq hd
  change q ∣ 2 ^ 10 * 19 * 6907 at hd
  have cases : q = 2 ∨ q = 19 ∨ q = 6907 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases cases with rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem forced_divisor (e : ℕ) (he : e % 1024 = 512) :
    134382593 ∣ 3 ^ e + 1 :=
  (by decide +kernel : 134382593 ∣ (3 : ℕ) ^ 512 + 1).trans
    (pow_add_one_dvd_of_mod (x := 3) (d := 512) (by decide) he)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1.H1 := by
  intro W mult _ _ shift
  refine ⟨0, ?_⟩
  intro e a _ he _ _ _ _ bound
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by decide) (by decide)
  have h25 : 2 ≤ W 5 (5 * 5) := by
    rw [mult 5 5 5 (by decide) (by decide)]
    omega
  have h3499 : 2 ≤ W 5 3499 := h25.trans
    (W_step_dvd mult shift (by norm_num : Nat.Prime 3499) (by decide)
      (by decide : 5 * 5 ∣ 3499 + 1))
  have hfactor : 2 ≤ W 5 134382593 := h3499.trans
    (W_step_dvd mult shift forced_prime (by decide)
      (by decide : 3499 ∣ 134382593 + 1))
  have hweight : 2 ≤ W 5 (3 ^ e + 1) := hfactor.trans
    (weight_mono_dvd mult (Nat.succ_ne_zero _) (forced_divisor e he))
  have hbound := bound 5 (by decide) (by decide)
  omega
