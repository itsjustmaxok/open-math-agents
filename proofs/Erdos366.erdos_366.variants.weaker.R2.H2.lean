import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2 := by
  intro a b c ha hb hc p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rcases (Nat.Prime.dvd_mul hpr).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
    · have h1 := pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow h) 3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
    · have h1 := pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow h) 4
      have h2 : p ^ 3 ∣ p ^ 4 := pow_dvd_pow p (by norm_num)
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (h2.trans h1) _) _
  · have h1 := pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow h) 5
    have h2 : p ^ 3 ∣ p ^ 5 := pow_dvd_pow p (by norm_num)
    exact Dvd.dvd.mul_left (h2.trans h1) _
