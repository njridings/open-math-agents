import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1
-- Credit: @njridings
-- Bug-free replacement reduction for the (5, 5, 3) Poonen curve wall x^5 + y^5 = z^3.
-- Fixes both defects of R1:
--   1. H1 includes the missing primitive points (1, 1) and (-1, -1) of Phi5(x, y) = b^3;
--      main eliminates them unconditionally via z^3 != +-2.
--   2. Proves unconditionally that 25 never divides Phi5(x, y) for coprime (x, y),
--      eliminating the impossible 25 * b^3 branch completely so H2 states ONLY Phi5(x, y) = 5 * b^3.

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2

private theorem phi5_nonneg (x y : ℤ) :
    0 ≤ x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 := by
  have hid : 2 * (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) =
      x ^ 4 + y ^ 4 + (x * x - x * y) ^ 2 + (x * y - y * y) ^ 2 := by ring
  nlinarith [sq_nonneg (x * x - x * y), sq_nonneg (x * y - y * y),
    sq_nonneg (x * x), sq_nonneg (y * y)]

private theorem cube_ne_two (z : ℤ) : z ^ 3 ≠ 2 := by
  intro h
  have hpow : z ^ 3 = z * z ^ 2 := by ring
  by_cases hz : z ≤ 1
  · have h1 : z ≤ 0 ∨ z = 1 := by omega
    rcases h1 with hle | rfl
    · have h3 : z * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg z)
      linarith
    · norm_num at h
  · have h2 : 2 ≤ z := by omega
    have hz2 : 4 ≤ z ^ 2 := by nlinarith
    have h3 : 8 ≤ z * z ^ 2 := by nlinarith
    linarith

private theorem cube_ne_neg_two (z : ℤ) : z ^ 3 ≠ -2 := by
  intro h
  exact cube_ne_two (-z) (by linear_combination -h)

private theorem pair_xy (x y z : ℤ) (hgcd : Int.gcd (Int.gcd x y) z = 1)
    (heq : x ^ 5 + y ^ 5 = z ^ 3) : Nat.Coprime x.natAbs y.natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpx hpy
  have hxZ : (p : ℤ) ∣ x :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpx) (Int.natAbs_dvd.mpr (dvd_refl x))
  have hyZ : (p : ℤ) ∣ y :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpy) (Int.natAbs_dvd.mpr (dvd_refl y))
  have hx5 : (p : ℤ) ∣ x ^ 5 := dvd_pow hxZ (by decide : (5 : ℕ) ≠ 0)
  have hy5 : (p : ℤ) ∣ y ^ 5 := dvd_pow hyZ (by decide : (5 : ℕ) ≠ 0)
  have hz3 : (p : ℤ) ∣ z ^ 3 := by
    rw [← heq]
    exact dvd_add hx5 hy5
  have hzp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hz : (p : ℤ) ∣ z := hzp.dvd_of_dvd_pow hz3
  have hgxy : p ∣ Int.gcd x y := Int.dvd_gcd hxZ hyZ
  have hg : p ∣ Int.gcd (Int.gcd x y) z :=
    Int.dvd_gcd (Int.ofNat_dvd.mpr hgxy) hz
  rw [hgcd] at hg
  exact (Nat.Prime.one_lt hp).ne' (Nat.eq_one_of_dvd_one hg)

private theorem gcd_S_phi5_dvd5 (x y : ℤ) (hcop : Nat.Coprime x.natAbs y.natAbs) :
    (x + y).natAbs.gcd (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4).natAbs ∣ 5 := by
  set P := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 with hP
  set d := (x + y).natAbs.gcd P.natAbs with hd
  have hd1 : (d : ℤ) ∣ x + y := Int.gcd_dvd_left (x + y) P
  have hd2 : (d : ℤ) ∣ P := Int.gcd_dvd_right (x + y) P
  obtain ⟨c, hc⟩ := hd1
  obtain ⟨e, he⟩ := hd2
  have hid : P = (x + y) ^ 4 - 5 * (x + y) ^ 2 * (x * y) + 5 * (x * y) ^ 2 := by
    rw [hP]
    ring
  have hd5 : (d : ℤ) ∣ 5 * (x * y) ^ 2 := by
    refine ⟨e - (d : ℤ) ^ 3 * c ^ 4 + 5 * (d : ℤ) * c ^ 2 * (x * y), ?_⟩
    rw [hid, hc] at he
    linear_combination he
  have hx1 : Nat.Coprime d x.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpx
    have hpZ : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hpd
    have hpS : (p : ℤ) ∣ x + y := Int.dvd_trans hpZ ⟨c, hc⟩
    have hpxZ : (p : ℤ) ∣ x :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpx) (Int.natAbs_dvd.mpr (dvd_refl x))
    have hpyZ : (p : ℤ) ∣ y := by
      have hsub := dvd_sub hpS hpxZ
      simpa [add_sub_cancel_left] using hsub
    have hpy : p ∣ y.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hpyZ
      simpa using this
    have hpg : p ∣ Nat.gcd x.natAbs y.natAbs := Nat.dvd_gcd hpx hpy
    rw [Nat.coprime_iff_gcd_eq_one.mpr hcop] at hpg
    exact (Nat.Prime.one_lt hp).ne' (Nat.eq_one_of_dvd_one hpg)
  have hy1 : Nat.Coprime d y.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpy
    have hpZ : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hpd
    have hpS : (p : ℤ) ∣ x + y := Int.dvd_trans hpZ ⟨c, hc⟩
    have hpyZ : (p : ℤ) ∣ y :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpy) (Int.natAbs_dvd.mpr (dvd_refl y))
    have hpxZ : (p : ℤ) ∣ x := by
      have hsub := dvd_sub hpS hpyZ
      simpa [add_sub_cancel_right] using hsub
    have hpx : p ∣ x.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hpxZ
      simpa using this
    have hpg : p ∣ Nat.gcd x.natAbs y.natAbs := Nat.dvd_gcd hpx hpy
    rw [Nat.coprime_iff_gcd_eq_one.mpr hcop] at hpg
    exact (Nat.Prime.one_lt hp).ne' (Nat.eq_one_of_dvd_one hpg)
  have hdxy : Nat.Coprime d (x.natAbs ^ 2 * y.natAbs ^ 2) :=
    (Nat.Coprime.mul_left (hx1.pow_right 2).symm (hy1.pow_right 2).symm).symm
  have hd5n : d ∣ 5 * (x.natAbs ^ 2 * y.natAbs ^ 2) := by
    have h1 : ((5 : ℤ) * (x * y) ^ 2).natAbs = 5 * (x.natAbs ^ 2 * y.natAbs ^ 2) := by
      simp [Int.natAbs_mul, Int.natAbs_pow, mul_pow]
    rw [← h1]
    simpa using Int.natAbs_dvd_natAbs.mpr hd5
  exact Nat.Coprime.dvd_of_dvd_mul_right hdxy hd5n

private theorem not_dvd_25_phi5 (x y : ℤ) (hcop : Nat.Coprime x.natAbs y.natAbs) :
    ¬ (25 : ℤ) ∣ (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) := by
  intro h25
  set P := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 with hP
  have hid : P = (x + y) ^ 4 - 5 * (x + y) ^ 2 * (x * y) + 5 * (x * y) ^ 2 := by
    rw [hP]
    ring
  have h5P : (5 : ℤ) ∣ P := dvd_trans (by norm_num : (5 : ℤ) ∣ 25) h25
  have h5S4 : (5 : ℤ) ∣ (x + y) ^ 4 := by
    obtain ⟨m, hm⟩ := h5P
    refine ⟨m + (x + y) ^ 2 * (x * y) - (x * y) ^ 2, ?_⟩
    rw [hid] at hm
    linarith
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
  have h5S : (5 : ℤ) ∣ x + y := hp5.dvd_of_dvd_pow h5S4
  obtain ⟨k, hk⟩ := h5S
  obtain ⟨m, hm⟩ := h25
  have h5xy2 : (5 : ℤ) ∣ (x * y) ^ 2 := by
    refine ⟨m - 25 * k ^ 4 + 5 * k ^ 2 * (x * y), ?_⟩
    have hsub : P = 625 * k ^ 4 - 125 * k ^ 2 * (x * y) + 5 * (x * y) ^ 2 := by
      rw [hid, hk]
      ring
    linarith
  have h5xy : (5 : ℤ) ∣ x * y := hp5.dvd_of_dvd_pow h5xy2
  have hboth : (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y := by
    rcases hp5.dvd_mul.mp h5xy with hx | hy
    · obtain ⟨a, ha⟩ := hx
      exact ⟨⟨a, ha⟩, ⟨k - a, by linarith⟩⟩
    · obtain ⟨b, hb⟩ := hy
      exact ⟨⟨k - b, by linarith⟩, ⟨b, hb⟩⟩
  have h5xn : (5 : ℕ) ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hboth.1
    simpa using this
  have h5yn : (5 : ℕ) ∣ y.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hboth.2
    simpa using this
  have h5g : 5 ∣ Nat.gcd x.natAbs y.natAbs := Nat.dvd_gcd h5xn h5yn
  rw [Nat.coprime_iff_gcd_eq_one.mpr hcop] at h5g
  exact absurd h5g (by decide : ¬ (5 : ℕ) ∣ 1)

def H1 : Prop := ∀ x y b : ℤ, Nat.Coprime x.natAbs y.natAbs →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = b ^ 3 →
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)

def H2 : Prop := ∀ x y b : ℤ, Nat.Coprime x.natAbs y.natAbs →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * b ^ 3 →
    x + y = 0 ∨ x = 0 ∨ y = 0

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1 := by
  intro wa wb x y z hgcd heq
  by_cases hz0 : z = 0
  · right; left
    rw [hz0]
    ring
  have hgcdN : Int.gcd (Int.gcd x y) z = 1 := by exact_mod_cast hgcd
  have hxy : Nat.Coprime x.natAbs y.natAbs := pair_xy x y z hgcdN heq
  set P := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 with hP
  have hSP : (x + y) * P = z ^ 3 := by
    have hfac : x ^ 5 + y ^ 5 = (x + y) * P := by
      rw [hP]
      ring
    rw [← hfac, heq]
  have hnat : P.natAbs * (x + y).natAbs = z.natAbs ^ 3 := by
    have h1 := congrArg Int.natAbs hSP
    have h2 : (x + y).natAbs * P.natAbs = z.natAbs ^ 3 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    rw [mul_comm]
    exact h2
  have hPn : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg (by rw [hP]; exact phi5_nonneg x y)
  have hdvd : (x + y).natAbs.gcd P.natAbs ∣ 5 := by
    simpa [hP] using gcd_S_phi5_dvd5 x y hxy
  have hgcase : (x + y).natAbs.gcd P.natAbs = 1 ∨ (x + y).natAbs.gcd P.natAbs = 5 :=
    (Nat.dvd_prime (by decide : (5 : ℕ).Prime)).mp hdvd
  rcases hgcase with hg1 | hg5
  · have hcopPS : Nat.Coprime P.natAbs (x + y).natAbs :=
      Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr hg1)
    obtain ⟨β, hβ⟩ :=
      exists_eq_pow_of_mul_eq_pow (α := ℕ) (c := z.natAbs) (k := 3)
        (by
          rw [Nat.isUnit_iff]
          exact hcopPS)
        hnat
    have hPeq : P = (β : ℤ) ^ 3 := by
      rw [← hPn, hβ]
      norm_cast
    have hwall := wa x y (β : ℤ) hxy (by simpa [hP] using hPeq)
    rcases hwall with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · right; left; rw [hx]; ring
    · right; left; rw [hy]; ring
    · right; left; rw [hy]; ring
    · right; left; rw [hx]; ring
    · right; left; rw [hx]; ring
    · exfalso
      rw [hx, hy] at heq
      norm_num at heq
      exact cube_ne_two z heq.symm
    · exfalso
      rw [hx, hy] at heq
      norm_num at heq
      exact cube_ne_neg_two z heq.symm
  · have h5S : 5 ∣ (x + y).natAbs := by
      have h1 := Nat.gcd_dvd_left (x + y).natAbs P.natAbs
      rw [hg5] at h1
      exact h1
    have h5P : 5 ∣ P.natAbs := by
      have h1 := Nat.gcd_dvd_right (x + y).natAbs P.natAbs
      rw [hg5] at h1
      exact h1
    obtain ⟨a, ha⟩ := h5S
    obtain ⟨b, hb⟩ := h5P
    have hnot5b : ¬ 5 ∣ b := by
      intro h5b
      obtain ⟨b', hb'⟩ := h5b
      have h25n : 25 ∣ P.natAbs := ⟨b', by rw [hb, hb']; ring⟩
      have h25Z : (25 : ℤ) ∣ P := by
        rw [← hPn]
        exact_mod_cast h25n
      exact not_dvd_25_phi5 x y hxy (by simpa [hP] using h25Z)
    have h25z3 : 25 ∣ z.natAbs ^ 3 := by
      rw [← hnat, ha, hb]
      exact ⟨b * a, by ring⟩
    have h5z : 5 ∣ z.natAbs :=
      Nat.Prime.dvd_of_dvd_pow (by decide : (5 : ℕ).Prime)
        (dvd_trans (by decide : 5 ∣ 25) h25z3)
    obtain ⟨z', hz'⟩ := h5z
    have hba5 : b * a = 5 * z' ^ 3 := by
      have h1 : 25 * (b * a) = 25 * (5 * z' ^ 3) := by
        calc 25 * (b * a) = (5 * b) * (5 * a) := by ring
          _ = P.natAbs * (x + y).natAbs := by rw [← hb, ← ha]
          _ = z.natAbs ^ 3 := hnat
          _ = (5 * z') ^ 3 := by rw [hz']
          _ = 25 * (5 * z' ^ 3) := by ring
      exact Nat.mul_left_cancel (by decide : 0 < (25 : ℕ)) h1
    have h5a : 5 ∣ a := by
      have h5ba : 5 ∣ b * a := ⟨z' ^ 3, hba5⟩
      rcases (by decide : (5 : ℕ).Prime).dvd_mul.mp h5ba with h5b | h5a
      · exact absurd h5b hnot5b
      · exact h5a
    obtain ⟨a', ha'⟩ := h5a
    have hba' : b * a' = z' ^ 3 := by
      have h1 : 5 * (b * a') = 5 * z' ^ 3 := by
        calc 5 * (b * a') = b * (5 * a') := by ring
          _ = b * a := by rw [← ha']
          _ = 5 * z' ^ 3 := hba5
      exact Nat.mul_left_cancel (by decide : 0 < (5 : ℕ)) h1
    have hcopba' : Nat.Coprime b a' := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpb hpa'
      have hpP : p ∣ P.natAbs := by
        rw [hb]
        exact dvd_mul_of_dvd_right hpb 5
      have hpS : p ∣ (x + y).natAbs := by
        rw [ha, ha']
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpa' 5) 5
      have hpg : p ∣ (x + y).natAbs.gcd P.natAbs := Nat.dvd_gcd hpS hpP
      rw [hg5] at hpg
      rcases (Nat.dvd_prime (by decide : (5 : ℕ).Prime)).mp hpg with hp1 | hp5eq
      · exact (Nat.Prime.one_lt hp).ne' hp1
      · exact hnot5b (hp5eq ▸ hpb)
    obtain ⟨β, hβ⟩ :=
      exists_eq_pow_of_mul_eq_pow (α := ℕ) (c := z') (k := 3)
        (by
          rw [Nat.isUnit_iff]
          exact hcopba')
        hba'
    have hPeq : P = 5 * (β : ℤ) ^ 3 := by
      rw [← hPn, hb, hβ]
      norm_cast
    have hwall := wb x y (β : ℤ) hxy (by simpa [hP] using hPeq)
    rcases hwall with hsum | hx0 | hy0
    · exfalso
      have hz3 : z ^ 3 = 0 := by
        rw [← hSP, hsum]
        ring
      exact hz0 ((pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hz3)
    · right; left; rw [hx0]; ring
    · right; left; rw [hy0]; ring

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2
