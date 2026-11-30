import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3

/-! The largest power of two dividing a positive natural number is bounded by that number. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H1 := by
  intro n hn
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  exact ⟨hd, Nat.le_of_dvd hn hd⟩
