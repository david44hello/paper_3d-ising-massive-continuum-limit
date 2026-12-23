-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The arithmetic of the comparison of a bond with a polynomial
-/

@[expose] public section

namespace IsingMag

/-- Two functions that are multiples `b` of a bond up to small errors: the bond is a multiple of the one,
with the factor read off from the other. -/
theorem bond_algebra {a A b DD eB eP m eF ρ dr CF Mp η ν κ c₁ c₃ m₀ n : ℝ}
    (hA : |A - b * DD| ≤ η * ρ * Mp * CF) (hP : |eP - b * eB| ≤ η * ρ * Mp * n) (hB : |eB| ≤ dr * n)
    (hD : |DD| ≤ dr * CF) (hD' : c₁ * dr ≤ DD) (ha : |a - A| ≤ ν) (hm : |m| ≤ ν) (hF : |eF| ≤ n)
    (hn : 0 ≤ n) (hdr : 0 < dr) (hρ : 0 < ρ) (hρ0 : m₀ ≤ ρ) (hc₃ : c₃ * ρ ≤ |a|) (hc₁0 : 0 < c₁)
    (hc₃0 : 0 < c₃) (hκ : 0 < κ) (hCF : 0 ≤ CF) (hMp : 0 ≤ Mp) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (h1 : ν * (1 + CF) ≤ κ * c₃ * c₁ * m₀ / 2) (h2 : 2 * η * Mp * CF ≤ κ * c₃ * c₁ / 2) :
    |eB - DD * (a⁻¹ * (eP + m * eF))| ≤ κ * DD * n := by
  have ha0 : 0 < |a| := (mul_pos hc₃0 hρ).trans_le hc₃
  have ha1 : a ≠ 0 := abs_pos.mp ha0
  have hDD : 0 < DD := (mul_pos hc₁0 hdr).trans_le hD'
  have e1 : a * eB - DD * (eP + m * eF)
      = (a - A) * eB + (A - b * DD) * eB - DD * (eP - b * eB) - DD * (m * eF) := by ring
  have b1 : |(a - A) * eB| ≤ ν * (dr * n) := by
    rw [abs_mul]; exact mul_le_mul ha hB (abs_nonneg _) hν
  have b2 : |(A - b * DD) * eB| ≤ η * ρ * Mp * CF * (dr * n) := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) (by positivity)
  have b3 : |DD * (eP - b * eB)| ≤ dr * CF * (η * ρ * Mp * n) := by
    rw [abs_mul]; exact mul_le_mul hD hP (abs_nonneg _) (by positivity)
  have b4 : |DD * (m * eF)| ≤ dr * CF * (ν * n) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hD (mul_le_mul hm hF (abs_nonneg _) hν) (by positivity) (by positivity)
  have e2 : |a * eB - DD * (eP + m * eF)| ≤ dr * n * (ν * (1 + CF) + 2 * η * Mp * CF * ρ) := by
    rw [e1]
    calc _ ≤ |(a - A) * eB| + |(A - b * DD) * eB| + |DD * (eP - b * eB)| + |DD * (m * eF)| := by
          refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ ν * (dr * n) + η * ρ * Mp * CF * (dr * n) + dr * CF * (η * ρ * Mp * n) + dr * CF * (ν * n) := by
          linarith
      _ = _ := by ring
  have e3 : ν * (1 + CF) + 2 * η * Mp * CF * ρ ≤ κ * c₃ * c₁ * ρ := by
    have k1 : κ * c₃ * c₁ * m₀ / 2 ≤ κ * c₃ * c₁ * ρ / 2 := by gcongr
    have k2 : 2 * η * Mp * CF * ρ ≤ κ * c₃ * c₁ / 2 * ρ := mul_le_mul_of_nonneg_right h2 hρ.le
    linarith
  have e4 : dr * n * (κ * c₃ * c₁ * ρ) ≤ |a| * (κ * DD * n) := by
    calc dr * n * (κ * c₃ * c₁ * ρ) = (c₃ * ρ) * (κ * (c₁ * dr) * n) := by ring
      _ ≤ |a| * (κ * DD * n) := by gcongr
  have e5 : eB - DD * (a⁻¹ * (eP + m * eF)) = a⁻¹ * (a * eB - DD * (eP + m * eF)) := by
    field_simp
  rw [e5, abs_mul, abs_inv, inv_mul_le_iff₀ ha0]
  exact (e2.trans (mul_le_mul_of_nonneg_left e3 (by positivity))).trans e4

/-- The lower bound for the factor. -/
theorem bond_factor_lower {a A' v b DD du ρ dr CF η ν c₀ c₁ m₀ : ℝ} (hv : 1 / 2 ≤ v)
    (hA : |A' / v - b * DD| ≤ η * ρ * CF) (hb : c₀ ≤ |b| * du) (hD' : c₁ * dr ≤ DD) (hdr : 0 < dr)
    (hdu : 0 < du) (hρ : ρ = dr / du) (hρ0 : m₀ ≤ ρ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (ha : |a - A'| ≤ ν)
    (h1 : η * CF ≤ c₀ * c₁ / 2) (h2 : ν ≤ c₀ * c₁ / 8 * m₀) : c₀ * c₁ / 8 * ρ ≤ |a| := by
  have hρp : 0 < ρ := by rw [hρ]; positivity
  have hv0 : 0 < v := by linarith
  have hDD : 0 < DD := (mul_pos hc₁ hdr).trans_le hD'
  have k1 : c₀ * c₁ * ρ ≤ |b * DD| := by
    rw [abs_mul, abs_of_pos hDD, hρ]
    calc c₀ * c₁ * (dr / du) = c₀ / du * (c₁ * dr) := by ring
      _ ≤ |b| * DD := mul_le_mul ((div_le_iff₀ hdu).mpr hb) hD' (by positivity) (abs_nonneg _)
  have k2 : |b * DD| ≤ |A' / v| + η * ρ * CF := by
    have := abs_sub_abs_le_abs_sub (b * DD) (A' / v)
    rw [abs_sub_comm] at this
    linarith
  have k3 : η * ρ * CF ≤ c₀ * c₁ / 2 * ρ := by
    calc η * ρ * CF = η * CF * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hρp.le
  have k4 : c₀ * c₁ / 2 * ρ ≤ |A'| / v := by
    rw [abs_div, abs_of_pos hv0] at k2
    linarith
  rw [le_div_iff₀ hv0] at k4
  have k5 : c₀ * c₁ / 4 * ρ ≤ |A'| := by
    refine le_trans ?_ k4
    calc c₀ * c₁ / 4 * ρ = c₀ * c₁ / 2 * ρ * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have k6 : ν ≤ c₀ * c₁ / 8 * ρ := h2.trans (by gcongr)
  have k7 : |A'| ≤ |a| + ν := by
    have := abs_sub_abs_le_abs_sub A' a
    rw [abs_sub_comm] at this
    linarith
  linarith

end IsingMag
