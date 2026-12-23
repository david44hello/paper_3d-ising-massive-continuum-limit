-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CriticalResponse

/-!
# The covariance of a bond with a pair of spins

* `exists_odd_near`: an odd function near one site against the spin at another site.
* `exists_bond_pair`: a bond against the pair `σ_0 σ_z`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ} {J : Site → Site → ℝ} {f g : (Site → Bool) → ℝ}

/-! ### Averages at comparable radii -/

theorem avg_comparable {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {k : ℝ} (hk : 1 ≤ k) (hab : (b : ℝ) ≤ k * a) :
    cubeAverage criticalCorr a ≤ K * k ^ 2 * cubeAverage criticalCorr b := by
  have hK := hA.one_le
  have hb0 : 0 < cubeAverage criticalCorr b := avg_pos criticalCoupling_nonneg hb
  rcases le_total b a with h | h
  · refine (hA.avg_le criticalCoupling_nonneg hb h).trans ?_
    change K * cubeAverage criticalCorr b ≤ _
    refine mul_le_mul_of_nonneg_right ?_ hb0.le
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hk)
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    refine (hA.growth a b ha h).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hb0.le
    have hq1 : 1 ≤ (b : ℝ) / a := by rw [one_le_div ha0]; exact_mod_cast h
    calc ((b : ℝ) / a) ^ (3 / 2 : ℝ) ≤ ((b : ℝ) / a) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = ((b : ℝ) / a) ^ 2 := Real.rpow_natCast _ _
      _ ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) ((div_le_iff₀ ha0).mpr hab) 2

/-! ### Supports and signs -/

theorem spin_flip (p : Site) (σ : Site → Bool) : spin ((fun y => !σ y) p) = -spin (σ p) := spin_not _

theorem dependsOn_spin_mem {A : Set Site} {p : Site} (h : p ∈ A) :
    DependsOn (fun σ : Site → Bool => spin (σ p)) A := fun σ τ hs => by simp only [hs p h]

theorem dependsOn_spin_ball (p : Site) {ρ : ℝ} (hρ : 0 < ρ) (T : Finset Site) :
    DependsOn (fun σ : Site → Bool => spin (σ p)) ((eBall p ρ ∪ T : Finset Site) : Set Site) :=
  dependsOn_spin_mem (Finset.mem_coe.mpr (Finset.mem_union_left _
    (mem_eBall.mpr (by rw [norm_scaled_self]; exact hρ))))

theorem dependsOn_spin_off {p q : Site} {ρ : ℝ} (h : ρ ≤ ‖scaled 1 (q - p)‖) :
    DependsOn (fun σ : Site → Bool => spin (σ q)) ((eBall p ρ : Set Site)ᶜ) :=
  dependsOn_spin_mem fun hq => absurd (mem_eBall.mp (Finset.mem_coe.mp hq)) (not_lt.mpr h)

theorem dependsOn_predict_off (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) {p q : Site} {ρ ρ' : ℝ}
    (h : ρ' + 1 + ρ ≤ ‖scaled 1 (q - p)‖) :
    DependsOn (predict J (eRim q ρ') f) ((eBall p ρ : Set Site)ᶜ) := by
  refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_predict J (eRim q ρ') f)
  have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
  have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
  have h3 := norm_scaled_sub_le p q y
  rw [norm_scaled_sub_comm y q] at h3
  linarith

theorem predict_flip_odd (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (hf : IsLocal f)
    (hodd : ∀ σ, (f fun x => !σ x) = -f σ) (τ : Site → Bool) :
    predict J S f (fun x => !τ x) = -predict J S f τ := by
  have h : ∀ σ : Site → Bool, agreeOn (S : Set Site) (fun x => !τ x) (fun x => !σ x)
      = agreeOn (S : Set Site) τ σ := fun σ => by
    by_cases hs : ∀ x ∈ (S : Set Site), σ x = τ x
    · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => by simp only [hs x hx]]
    · rw [agreeOn_of_not hs, agreeOn_of_not fun hh => hs fun x hx => by
        have := hh x hx
        revert this
        cases σ x <;> cases τ x <;> simp]
  have h1 : (couplingMean J fun σ => agreeOn (S : Set Site) (fun x => !τ x) σ * f σ)
      = -couplingMean J fun σ => agreeOn (S : Set Site) τ σ * f σ := by
    rw [← couplingMean_flip hJ ((isLocal_agreeOn S _).mul' hf), ← neg_one_mul, ← couplingMean_const_mul]
    congr 1
    funext σ
    rw [h, hodd]; ring
  have h2 : couplingMean J (agreeOn (S : Set Site) fun x => !τ x)
      = couplingMean J (agreeOn (S : Set Site) τ) := by
    rw [← couplingMean_flip hJ (isLocal_agreeOn S _)]
    congr 1
    funext σ
    exact h σ
  rw [predict_eq, predict_eq, h1, h2, neg_div]

theorem couplingMean_eq_zero_of_odd (hJ : IsCoupling 0 criticalCoupling J) (hf : IsLocal f)
    (hodd : ∀ σ, (f fun x => !σ x) = -f σ) : couplingMean J f = 0 := by
  have h1 := couplingMean_flip hJ hf
  have h2 : (fun σ : Site → Bool => f fun x => !σ x) = fun σ => (-1) * f σ :=
    funext fun σ => by rw [hodd]; ring
  rw [h2, couplingMean_const_mul] at h1
  linarith

theorem couplingMean_abs_le_norm (J : Site → Site → ℝ) (hf : IsLocal f) :
    (couplingMean J fun σ => |f σ|) ≤ couplingNorm J f := by
  have hl : IsLocal fun σ => |f σ| := hf.comp_real fun y => |y|
  have h1 := abs_couplingMean_mul_le J hl (isLocal_const 1)
  simp only [mul_one] at h1
  have h2 : couplingNorm J (fun _ => (1 : ℝ)) ≤ 1 :=
    couplingNorm_le_const (isLocal_const 1) zero_le_one fun _ => by rw [abs_one]
  have h3 : couplingNorm J (fun σ => |f σ|) = couplingNorm J f := by
    refine (sq_eq_sq₀ (couplingNorm_nonneg _ _) (couplingNorm_nonneg _ _)).mp ?_
    rw [couplingNorm_sq, couplingNorm_sq]
    simp only [sq_abs]
  rw [h3] at h1
  exact ((le_abs_self _).trans h1).trans (mul_le_of_le_one_right (couplingNorm_nonneg _ _) h2)

/-- A product with a bounded factor. -/
theorem abs_couplingMean_mul_le_sup (J : Site → Site → ℝ) (hf : IsLocal f) (hg : IsLocal g) {M : ℝ}
    (hM : ∀ σ, |f σ| ≤ M) : |couplingMean J fun σ => f σ * g σ| ≤ M * couplingMean J fun σ => |g σ| := by
  refine (abs_couplingMean_le J _).trans ?_
  rw [← couplingMean_const_mul]
  refine couplingMean_mono J ((hf.mul' hg).comp_real fun y => |y|)
    ((hg.comp_real fun y => |y|).const_mul' M) fun σ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM σ) (abs_nonneg _)

theorem exists_predict_spin_rim (hin : CriticalInputs Δ) (hodds : WeakOdds) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p : Site) (ρ : ℝ) (l : ℕ), 1 ≤ l →
      2 * (l : ℝ) ≤ ρ → ∀ τ, |predict J (eRim p ρ) (fun σ => spin (σ p)) τ|
        ≤ C * √(cubeAverage criticalCorr l) := by
  obtain ⟨C, hC, h⟩ := exists_predict_spin_le hin hodds
  refine ⟨C, hC, fun J hJ p ρ l hl hlρ τ => h J hJ p l hl _ (fun y hy => ?_) τ⟩
  have h1 := (mem_eRim.mp hy).1
  have h2 := norm_scaled_le_two_mul (y - p)
  rw [← dist_eq_norm] at h2
  linarith

/-! ### An odd function near one site and the spin at another site -/

theorem exists_odd_near (hin : CriticalInputs Δ) (hodds : WeakOdds) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p q : Site) (n m : ℕ),
      ‖q - p‖ = n → 1 ≤ m → 64 * K₀ * m ≤ n → ∀ F : (Site → Bool) → ℝ,
        DependsOn F (closedCube p m : Set Site) → (∀ σ, (F fun x => !σ x) = -F σ) →
          |couplingMean J fun σ => F σ * spin (σ q)|
            ≤ C * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr m))
              * couplingMean J fun σ => |F σ| := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨K₀, hK₀, C₄, hC₄, hext⟩ := exists_predict_le_exterior hin hodds
  obtain ⟨C₅, hC₅, hspin⟩ := exists_predict_spin_rim hin hodds
  have hK := hA.one_le
  refine ⟨K₀, hK₀, C₅ * C₄ * (K * 16 ^ 2), by positivity, fun J hJ p q n m hn hm hnm F hF hodd => ?_⟩
  have hFl : IsLocal F := isLocal_of_dependsOn hF
  have hnat : 128 ≤ n := by nlinarith
  have hm64 : 128 * m ≤ n := by nlinarith
  set l := n / 8 with hl
  have hl1 : 16 ≤ l := by omega
  have hln : 8 * l ≤ n := Nat.mul_div_le n 8
  have hnl : n ≤ 16 * l := by omega
  have hKl : K₀ * m < l := by
    have h1 : 8 * (8 * (K₀ * m)) ≤ n := by linarith [hnm, (by ring : 8 * (8 * (K₀ * m)) = 64 * K₀ * m)]
    have h2 : 8 * (K₀ * m) ≤ l := by omega
    have h3 : 1 ≤ K₀ * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hnR : (128 : ℝ) ≤ n := by exact_mod_cast hnat
  have hmR : 128 * (m : ℝ) ≤ n := by exact_mod_cast hm64
  have hlR : 8 * (l : ℝ) ≤ n := by exact_mod_cast hln
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set ρ : ℝ := (n : ℝ) / 4 with hρ
  have hqp : (n : ℝ) ≤ ‖scaled 1 (q - p)‖ := by
    have h1 := dist_le_norm_scaled p q
    rwa [dist_eq_norm, hn] at h1
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg (by omega)
  have hAm : 0 < cubeAverage criticalCorr m := avg_pos criticalCoupling_nonneg hm
  have hAln : cubeAverage criticalCorr l ≤ K * 16 ^ 2 * cubeAverage criticalCorr n :=
    avg_comparable hA (by omega) (by omega) (by norm_num) (by exact_mod_cast hnl)
  set F' := predict J (eRim p ρ) F with hF'
  set s' := predict J (eRim q ρ) (fun σ => spin (σ q)) with hs'
  have hFl' : IsLocal F' := isLocal_predict _ _ _
  have hsl' : IsLocal s' := isLocal_predict _ _ _
  have hFball : DependsOn F ((eBall p ρ ∪ eRim p ρ : Finset Site) : Set Site) := by
    refine dependsOn_mono_set (fun y hy => ?_) hF
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_eBall.mpr ?_))
    have h1 := mem_closedCube.mp (Finset.mem_coe.mp hy)
    have h2 := norm_scaled_le_two_mul (y - p)
    rw [← dist_eq_norm] at h2
    rw [hρ]; linarith
  have h1 : (couplingMean J fun σ => F σ * spin (σ q)) = couplingMean J fun σ => F' σ * spin (σ q) :=
    couplingMean_mul_eq hJ (encloses_eRim p (by positivity)) hFball (isLocal_spin q)
      (dependsOn_spin_off (by rw [hρ]; linarith))
  have h2 : (couplingMean J fun σ => spin (σ q) * F' σ) = couplingMean J fun σ => s' σ * F' σ :=
    couplingMean_mul_eq hJ (encloses_eRim q (by positivity)) (dependsOn_spin_ball q (by positivity) _) hFl'
      (dependsOn_predict_off J F (by rw [norm_scaled_sub_comm q p, hρ]; linarith))
  have h3 : (couplingMean J fun σ => F σ * spin (σ q)) = couplingMean J fun σ => s' σ * F' σ := by
    rw [h1, ← h2]
    exact congrArg _ (funext fun σ => mul_comm _ _)
  have hs : ∀ σ, |s' σ| ≤ C₅ * √(cubeAverage criticalCorr l) := fun σ =>
    hspin J hJ q ρ l (by omega) (by rw [hρ]; linarith) σ
  set I := couplingMean J fun σ => |F σ| with hI
  have hI0 : 0 ≤ I := couplingMean_nonneg J fun _ => abs_nonneg _
  have hF1 : ∀ σ, |F' σ| ≤ C₄ * √(cubeAverage criticalCorr l / cubeAverage criticalCorr m) * I := fun σ =>
    hext J hJ p m l hm hKl F hF (couplingMean_eq_zero_of_odd hJ hFl hodd) _ (fun y hy => by
      have h4 := (mem_eRim.mp hy).1
      have h5 := norm_scaled_le_two_mul (y - p)
      rw [← dist_eq_norm] at h5
      rw [hρ] at h4
      linarith) σ
  have hF2 : (couplingMean J fun σ => |F' σ|)
      ≤ C₄ * √(cubeAverage criticalCorr l / cubeAverage criticalCorr m) * I := by
    have h4 := couplingMean_mono J (hFl'.comp_real fun y => |y|) (isLocal_const _) hF1
    rwa [couplingMean_const] at h4
  rw [h3]
  refine (abs_couplingMean_mul_le_sup J hsl' hFl' hs).trans ?_
  have hsq : √(cubeAverage criticalCorr l) * √(cubeAverage criticalCorr l / cubeAverage criticalCorr m)
      = cubeAverage criticalCorr l / √(cubeAverage criticalCorr m) := by
    rw [Real.sqrt_div hAl.le, ← mul_div_assoc, Real.mul_self_sqrt hAl.le]
  calc C₅ * √(cubeAverage criticalCorr l) * couplingMean J (fun σ => |F' σ|)
      ≤ C₅ * √(cubeAverage criticalCorr l)
        * (C₄ * √(cubeAverage criticalCorr l / cubeAverage criticalCorr m) * I) := by gcongr
    _ = C₅ * C₄ * (√(cubeAverage criticalCorr l)
        * √(cubeAverage criticalCorr l / cubeAverage criticalCorr m)) * I := by ring
    _ = C₅ * C₄ * (cubeAverage criticalCorr l / √(cubeAverage criticalCorr m)) * I := by rw [hsq]
    _ ≤ C₅ * C₄ * (K * 16 ^ 2 * cubeAverage criticalCorr n / √(cubeAverage criticalCorr m)) * I := by
        gcongr
    _ = _ := by ring

/-! ### A bond and a pair of spins -/

theorem ResponseBounds.pair_close (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) {K₀ : ℕ} {C₆ : ℝ} (hC₆ : 0 < C₆)
    (hnear : ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p q : Site) (n m : ℕ),
      ‖q - p‖ = n → 1 ≤ m → 64 * K₀ * m ≤ n → ∀ F : (Site → Bool) → ℝ,
        DependsOn F (closedCube p m : Set Site) → (∀ σ, (F fun x => !σ x) = -F σ) →
          |couplingMean J fun σ => F σ * spin (σ q)|
            ≤ C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr m))
              * couplingMean J fun σ => |F σ|)
    {t : ℝ} {R : ℕ} (ht : Admissible δ₀ t₁ R₁ t R)
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) {p q : Site} {n : ℕ} (hn : ‖q - p‖ = n)
    (hn1 : 64 * K₀ * 65 ≤ n) (hn0 : 1 ≤ n) (hR : C₁ * 64 ≤ R) {w w' : Site} (hw : Adjacent w w')
    (hu : ‖scaled 1 (w - p)‖ < 64) :
    |couplingMean J fun σ => centred J (bondSpin w w') σ * (spin (σ p) * spin (σ q))|
      ≤ C₆ / √(cubeAverage criticalCorr 65) * 2 * (C₁ ^ 2 * 4096) * (cubeAverage criticalCorr n
        * predNorm J w w' (max ‖scaled 1 (w - p)‖ 4)) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  set c := centred J (bondSpin w w') with hc
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hdep : DependsOn (fun σ => c σ * spin (σ p)) (closedCube p 65 : Set Site) := by
    refine dependsOn_mul (dependsOn_mono_set (fun y hy => ?_) (dependsOn_centred_bondSpin J w w'))
      (dependsOn_spin_mem (Finset.mem_coe.mpr (mem_closedCube.mpr (by simp))))
    refine Finset.mem_coe.mpr (mem_closedCube.mpr ((dist_le_norm_scaled p y).trans ?_))
    push_cast
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
    · linarith
    · rw [Finset.mem_singleton.mp hy]
      have h1 := norm_scaled_sub_le p w' w
      rw [norm_scaled_sub_of_adjacent hw] at h1
      linarith
  have hodd : ∀ σ : Site → Bool, (c fun x => !σ x) * spin ((fun x => !σ x) p) = -(c σ * spin (σ p)) :=
    fun σ => by rw [hc, centred_bond_flip, spin_flip]; ring
  have h1 := hnear J hJ0 p q n 65 hn (by norm_num) hn1 _ hdep hodd
  have h2 : (couplingMean J fun σ => |c σ * spin (σ p)|) ≤ 2 := by
    have h3 := couplingMean_mono J (f := fun σ => |c σ * spin (σ p)|) (g := fun _ => 2)
      ((hcl.mul' (isLocal_spin p)).comp_real fun y => |y|) (isLocal_const _) fun σ => by
        rw [abs_mul, abs_spin, mul_one]; exact abs_centred_bond_le J w w' σ
    rwa [couplingMean_const] at h3
  have h4 : 1 ≤ C₁ * (C₁ * 16 ^ 3 * predNorm J w w' (max ‖scaled 1 (w - p)‖ 4)) := by
    have hle : max ‖scaled 1 (w - p)‖ 4 ≤ 64 := max_le hu.le (by norm_num)
    exact (h.base t R ht J hJ w w' hw).trans (mul_le_mul_of_nonneg_left
      (h.predNorm_le hE ht hJ hw le_rfl (le_max_right _ _)
        ((mul_le_mul_of_nonneg_left hle (by linarith)).trans hR) (by norm_num) (by linarith)) (by linarith))
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn0
  have hA65 : 0 < cubeAverage criticalCorr 65 := avg_pos criticalCoupling_nonneg (by norm_num)
  have h5 : (couplingMean J fun σ => c σ * (spin (σ p) * spin (σ q)))
      = couplingMean J fun σ => c σ * spin (σ p) * spin (σ q) :=
    congrArg _ (funext fun σ => by ring)
  rw [h5]
  refine h1.trans ?_
  calc C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr 65))
        * couplingMean J (fun σ => |c σ * spin (σ p)|)
      ≤ C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr 65)) * 2 := by gcongr
    _ = C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr 65)) * 2 * 1 := by ring
    _ ≤ C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr 65)) * 2
        * (C₁ * (C₁ * 16 ^ 3 * predNorm J w w' (max ‖scaled 1 (w - p)‖ 4))) := by gcongr
    _ = _ := by ring

theorem ResponseBounds.pair_middle (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {ε K : ℝ}
    (hA : AvgBounds criticalCoupling ε K) {K₀ : ℕ} {C₅ C₆ : ℝ} (hC₅ : 0 < C₅) (hC₆ : 0 < C₆)
    (hspin : ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p : Site) (ρ : ℝ) (l : ℕ), 1 ≤ l →
      2 * (l : ℝ) ≤ ρ → ∀ τ, |predict J (eRim p ρ) (fun σ => spin (σ p)) τ|
        ≤ C₅ * √(cubeAverage criticalCorr l))
    (hnear : ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p q : Site) (n m : ℕ),
      ‖q - p‖ = n → 1 ≤ m → 64 * K₀ * m ≤ n → ∀ F : (Site → Bool) → ℝ,
        DependsOn F (closedCube p m : Set Site) → (∀ σ, (F fun x => !σ x) = -F σ) →
          |couplingMean J fun σ => F σ * spin (σ q)|
            ≤ C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr m))
              * couplingMean J fun σ => |F σ|)
    {t : ℝ} {R : ℕ} (ht : Admissible δ₀ t₁ R₁ t R)
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) {p q : Site} {n : ℕ} (hn : ‖q - p‖ = n)
    (hn0 : 1 ≤ n) {w w' : Site} (hw : Adjacent w w')
    (hu : 64 ≤ ‖scaled 1 (w - p)‖) (huq : ‖scaled 1 (w - p)‖ ≤ ‖scaled 1 (w - q)‖)
    (hun : 192 * K₀ * ‖scaled 1 (w - p)‖ ≤ n) (hun' : ‖scaled 1 (w - p)‖ ≤ n)
    (hR : C₁ * ‖scaled 1 (w - p)‖ ≤ R) :
    |couplingMean J fun σ => centred J (bondSpin w w') σ * (spin (σ p) * spin (σ q))|
      ≤ C₆ * C₅ * √(K * 48 ^ 2) * (C₁ * 64) * (cubeAverage criticalCorr n
        * predNorm J w w' ‖scaled 1 (w - p)‖) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  have hK := hA.one_le
  set u := ‖scaled 1 (w - p)‖ with hudef
  set c := centred J (bondSpin w w') with hc
  set c' := predict J (eRim w (u / 4)) c with hc'
  set s' := predict J (eRim p (u / 4)) (fun σ => spin (σ p)) with hs'
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hcl' : IsLocal c' := isLocal_predict _ _ _
  have hsl' : IsLocal s' := isLocal_predict _ _ _
  have hqp : (n : ℝ) ≤ ‖scaled 1 (q - p)‖ := by
    have h1 := dist_le_norm_scaled p q
    rwa [dist_eq_norm, hn] at h1
  have hpw : ‖scaled 1 (p - w)‖ = u := norm_scaled_sub_comm _ _
  have hqw : u ≤ ‖scaled 1 (q - w)‖ := by rw [norm_scaled_sub_comm]; exact huq
  have h1 : (couplingMean J fun σ => c σ * (spin (σ p) * spin (σ q)))
      = couplingMean J fun σ => c' σ * (spin (σ p) * spin (σ q)) :=
    couplingMean_mul_eq hJ0 (encloses_eRim w (by linarith)) (dependsOn_bond_ball hw (by linarith) _)
      ((isLocal_spin p).mul' (isLocal_spin q)) (dependsOn_mul (dependsOn_spin_off (by linarith))
        (dependsOn_spin_off (by linarith)))
  have h2 : (couplingMean J fun σ => spin (σ p) * (c' σ * spin (σ q)))
      = couplingMean J fun σ => s' σ * (c' σ * spin (σ q)) :=
    couplingMean_mul_eq hJ0 (encloses_eRim p (by linarith)) (dependsOn_spin_ball p (by linarith) _)
      (hcl'.mul' (isLocal_spin q)) (dependsOn_mul (dependsOn_predict_off J c (by linarith))
        (dependsOn_spin_off (by linarith)))
  have h3 : (couplingMean J fun σ => c σ * (spin (σ p) * spin (σ q)))
      = couplingMean J fun σ => s' σ * c' σ * spin (σ q) := by
    have e1 : (fun σ : Site → Bool => c' σ * (spin (σ p) * spin (σ q)))
        = fun σ => spin (σ p) * (c' σ * spin (σ q)) := funext fun σ => by ring
    have e2 : (fun σ : Site → Bool => s' σ * (c' σ * spin (σ q))) = fun σ => s' σ * c' σ * spin (σ q) :=
      funext fun σ => by ring
    rw [h1, e1, h2, e2]
  set m := ⌈2 * u⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm2 : 2 * u ≤ m := Nat.le_ceil _
  have hm3 : (m : ℝ) ≤ 3 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * u by linarith)
    rw [← hm] at this
    linarith
  have hmn : 64 * K₀ * m ≤ n := by
    have : (64 : ℝ) * K₀ * m ≤ n := by
      calc (64 : ℝ) * K₀ * m ≤ 64 * K₀ * (3 * u) := by gcongr
        _ = 192 * K₀ * u := by ring
        _ ≤ n := hun
    exact_mod_cast this
  have hdep : DependsOn (fun σ => s' σ * c' σ) (closedCube p m : Set Site) := by
    refine dependsOn_mul (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim p (u / 4)) _))
      (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim w (u / 4)) _))
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      exact Finset.mem_coe.mpr (mem_closedCube.mpr ((dist_le_norm_scaled p y).trans (by linarith)))
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      have h5 := norm_scaled_sub_le p y w
      exact Finset.mem_coe.mpr (mem_closedCube.mpr ((dist_le_norm_scaled p y).trans (by linarith)))
  have hodd : ∀ σ : Site → Bool, (s' fun x => !σ x) * (c' fun x => !σ x) = -(s' σ * c' σ) := fun σ => by
    rw [hs', hc', predict_flip hJ0 _ hcl (centred_bond_flip J w w'),
      predict_flip_odd hJ0 _ (isLocal_spin p) (spin_flip p)]
    ring
  have h4 := hnear J hJ0 p q n m hn hm1 hmn _ hdep hodd
  set l := ⌊u / 8⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by push_cast; linarith)
  have hl2 : (l : ℝ) ≤ u / 8 := Nat.floor_le (by linarith)
  have hl3 : u / 16 ≤ l := by
    have := Nat.lt_floor_add_one (u / 8)
    rw [← hl] at this
    linarith
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg hl1
  have hAm : 0 < cubeAverage criticalCorr m := avg_pos criticalCoupling_nonneg hm1
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn0
  have hlm : √(cubeAverage criticalCorr l) ≤ √(K * 48 ^ 2) * √(cubeAverage criticalCorr m) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (avg_comparable hA hl1 hm1 (by norm_num) (by linarith))
  have hsup : ∀ σ, |s' σ| ≤ C₅ * √(cubeAverage criticalCorr l) := fun σ =>
    hspin J hJ0 p (u / 4) l hl1 (by linarith) σ
  have h5 : (couplingMean J fun σ => |s' σ * c' σ|)
      ≤ C₅ * (√(K * 48 ^ 2) * √(cubeAverage criticalCorr m)) * (C₁ * 4 ^ 3 * predNorm J w w' u) := by
    have h6 : (couplingMean J fun σ => |s' σ * c' σ|)
        ≤ C₅ * √(cubeAverage criticalCorr l) * couplingMean J fun σ => |c' σ| := by
      rw [← couplingMean_const_mul]
      refine couplingMean_mono J ((hsl'.mul' hcl').comp_real fun y => |y|)
        ((hcl'.comp_real fun y => |y|).const_mul' _) fun σ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hsup σ) (abs_nonneg _)
    have h7 : (couplingMean J fun σ => |c' σ|) ≤ C₁ * 4 ^ 3 * predNorm J w w' u := by
      refine (couplingMean_abs_le_norm J hcl').trans ?_
      have h8 : couplingNorm J c' = predNorm J w w' (u / 4) := by rw [predNorm, max_eq_left (by linarith)]
      rw [h8]
      exact h.predNorm_le hE ht hJ hw (by linarith) (by linarith) hR (by norm_num) (by linarith)
    refine h6.trans ?_
    have h9 : 0 ≤ couplingMean J fun σ => |c' σ| := couplingMean_nonneg J fun _ => abs_nonneg _
    gcongr
  rw [h3]
  refine h4.trans ?_
  have hsm : 0 < √(cubeAverage criticalCorr m) := Real.sqrt_pos.mpr hAm
  calc C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr m))
        * couplingMean J (fun σ => |s' σ * c' σ|)
      ≤ C₆ * (cubeAverage criticalCorr n / √(cubeAverage criticalCorr m))
        * (C₅ * (√(K * 48 ^ 2) * √(cubeAverage criticalCorr m)) * (C₁ * 4 ^ 3 * predNorm J w w' u)) := by
        gcongr
    _ = _ := by field_simp; ring

theorem ResponseBounds.pair_far (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {ε K : ℝ}
    (hA : AvgBounds criticalCoupling ε K) {C₅ : ℝ} (hC₅ : 0 < C₅)
    (hspin : ∀ J, IsCoupling 0 criticalCoupling J → ∀ (p : Site) (ρ : ℝ) (l : ℕ), 1 ≤ l →
      2 * (l : ℝ) ≤ ρ → ∀ τ, |predict J (eRim p ρ) (fun σ => spin (σ p)) τ|
        ≤ C₅ * √(cubeAverage criticalCorr l))
    {t : ℝ} {R : ℕ} (ht : Admissible δ₀ t₁ R₁ t R)
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) {p q : Site} {n : ℕ} (hn : ‖q - p‖ = n)
    (hn0 : 1 ≤ n) {w w' : Site} (hw : Adjacent w w') {r k : ℝ} (hr : 64 ≤ r) (hrn : r ≤ n)
    (hk : 1 ≤ k) (hnk : (n : ℝ) ≤ k * (r / 32)) (hup : r ≤ ‖scaled 1 (w - p)‖)
    (huq : r ≤ ‖scaled 1 (w - q)‖) (hR : C₁ * r ≤ R) :
    |couplingMean J fun σ => centred J (bondSpin w w') σ * (spin (σ p) * spin (σ q))|
      ≤ C₅ ^ 2 * (K * k ^ 2) * (C₁ * 512) * (cubeAverage criticalCorr n * predNorm J w w' r) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  have hK := hA.one_le
  set c := centred J (bondSpin w w') with hc
  set c' := predict J (eRim w (r / 8)) c with hc'
  set s' := predict J (eRim p (r / 8)) (fun σ => spin (σ p)) with hs'
  set s'' := predict J (eRim q (r / 8)) (fun σ => spin (σ q)) with hs''
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hcl' : IsLocal c' := isLocal_predict _ _ _
  have hsl' : IsLocal s' := isLocal_predict _ _ _
  have hsl'' : IsLocal s'' := isLocal_predict _ _ _
  have hqp : (n : ℝ) ≤ ‖scaled 1 (q - p)‖ := by
    have h1 := dist_le_norm_scaled p q
    rwa [dist_eq_norm, hn] at h1
  have hpq : (n : ℝ) ≤ ‖scaled 1 (p - q)‖ := by rw [norm_scaled_sub_comm]; exact hqp
  have hpw : r ≤ ‖scaled 1 (p - w)‖ := by rw [norm_scaled_sub_comm]; exact hup
  have hqw : r ≤ ‖scaled 1 (q - w)‖ := by rw [norm_scaled_sub_comm]; exact huq
  have h1 : (couplingMean J fun σ => c σ * (spin (σ p) * spin (σ q)))
      = couplingMean J fun σ => c' σ * (spin (σ p) * spin (σ q)) :=
    couplingMean_mul_eq hJ0 (encloses_eRim w (by linarith)) (dependsOn_bond_ball hw (by linarith) _)
      ((isLocal_spin p).mul' (isLocal_spin q)) (dependsOn_mul (dependsOn_spin_off (by linarith))
        (dependsOn_spin_off (by linarith)))
  have h2 : (couplingMean J fun σ => spin (σ p) * (c' σ * spin (σ q)))
      = couplingMean J fun σ => s' σ * (c' σ * spin (σ q)) :=
    couplingMean_mul_eq hJ0 (encloses_eRim p (by linarith)) (dependsOn_spin_ball p (by linarith) _)
      (hcl'.mul' (isLocal_spin q)) (dependsOn_mul (dependsOn_predict_off J c (by linarith))
        (dependsOn_spin_off (by linarith)))
  have h3 : (couplingMean J fun σ => spin (σ q) * (s' σ * c' σ))
      = couplingMean J fun σ => s'' σ * (s' σ * c' σ) :=
    couplingMean_mul_eq hJ0 (encloses_eRim q (by linarith)) (dependsOn_spin_ball q (by linarith) _)
      (hsl'.mul' hcl') (dependsOn_mul (dependsOn_predict_off J _ (by linarith))
        (dependsOn_predict_off J c (by linarith)))
  have h4 : (couplingMean J fun σ => c σ * (spin (σ p) * spin (σ q)))
      = couplingMean J fun σ => (s'' σ * s' σ) * c' σ := by
    have e1 : (fun σ : Site → Bool => c' σ * (spin (σ p) * spin (σ q)))
        = fun σ => spin (σ p) * (c' σ * spin (σ q)) := funext fun σ => by ring
    have e2 : (fun σ : Site → Bool => s' σ * (c' σ * spin (σ q)))
        = fun σ => spin (σ q) * (s' σ * c' σ) := funext fun σ => by ring
    have e3 : (fun σ : Site → Bool => s'' σ * (s' σ * c' σ)) = fun σ => (s'' σ * s' σ) * c' σ :=
      funext fun σ => by ring
    rw [h1, e1, h2, e2, h3, e3]
  set l := ⌊r / 16⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by push_cast; linarith)
  have hl2 : (l : ℝ) ≤ r / 16 := Nat.floor_le (by linarith)
  have hl3 : r / 32 ≤ l := by
    have := Nat.lt_floor_add_one (r / 16)
    rw [← hl] at this
    linarith
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg hl1
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn0
  have hAln : cubeAverage criticalCorr l ≤ K * k ^ 2 * cubeAverage criticalCorr n :=
    avg_comparable hA hl1 hn0 hk (hnk.trans (by gcongr))
  have hsup : ∀ σ, |s'' σ * s' σ| ≤ C₅ ^ 2 * cubeAverage criticalCorr l := fun σ => by
    have h5 := hspin J hJ0 p (r / 8) l hl1 (by linarith) σ
    have h6 := hspin J hJ0 q (r / 8) l hl1 (by linarith) σ
    rw [abs_mul]
    calc |s'' σ| * |s' σ| ≤ (C₅ * √(cubeAverage criticalCorr l)) * (C₅ * √(cubeAverage criticalCorr l)) :=
          mul_le_mul h6 h5 (abs_nonneg _) (by positivity)
      _ = C₅ ^ 2 * (√(cubeAverage criticalCorr l) * √(cubeAverage criticalCorr l)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hAl.le]
  have h7 : (couplingMean J fun σ => |c' σ|) ≤ C₁ * 8 ^ 3 * predNorm J w w' r := by
    refine (couplingMean_abs_le_norm J hcl').trans ?_
    have h8 : couplingNorm J c' = predNorm J w w' (r / 8) := by rw [predNorm, max_eq_left (by linarith)]
    rw [h8]
    exact h.predNorm_le hE ht hJ hw (by linarith) (by linarith) hR (by norm_num) (by linarith)
  have hD := predNorm_nonneg J w w' r
  rw [h4]
  refine (abs_couplingMean_mul_le_sup J (hsl''.mul' hsl') hcl' hsup).trans ?_
  calc C₅ ^ 2 * cubeAverage criticalCorr l * couplingMean J (fun σ => |c' σ|)
      ≤ C₅ ^ 2 * (K * k ^ 2 * cubeAverage criticalCorr n) * (C₁ * 8 ^ 3 * predNorm J w w' r) := by
        have h9 : 0 ≤ couplingMean J fun σ => |c' σ| := couplingMean_nonneg J fun _ => abs_nonneg _
        gcongr
    _ = _ := by ring

/-- The covariance of a bond with the pair `σ_0 σ_z`, `‖z‖ = n`. -/
theorem exists_bond_pair (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ C ϱ : ℝ, 1 ≤ C ∧ 0 < ϱ ∧ C₁ * ϱ ≤ 1 / 4 ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ (z : Site) (n : ℕ), ‖z‖ = n →
        n ≤ R + 1 → C ≤ n → ∀ w w' : Site, Adjacent w w' →
          |couplingMean J fun σ => bondSpin 0 z σ * centred J (bondSpin w w') σ|
            ≤ C * (cubeAverage criticalCorr n
              * predNorm J w w' (min (max (min ‖scaled 1 w‖ ‖scaled 1 (w - z)‖) 4) (ϱ * n))) := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨C₅, hC₅, hspin⟩ := exists_predict_spin_rim hin hodds
  obtain ⟨K₀, hK₀, C₆, hC₆, hnear⟩ := exists_odd_near hin hodds
  have hC := h.one_le
  have hK := hA.one_le
  have hK₀' : (2 : ℝ) ≤ K₀ := by exact_mod_cast hK₀
  have hA65 : 0 < cubeAverage criticalCorr 65 := avg_pos criticalCoupling_nonneg (by norm_num)
  set ϱ : ℝ := 1 / (256 * K₀ * C₁) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ1 : 256 * K₀ * C₁ * ϱ = 1 := by rw [hϱ]; field_simp
  have hK₀C : 2 * 1 ≤ (K₀ : ℝ) * C₁ := mul_le_mul hK₀' hC zero_le_one (by linarith)
  have hϱ2 : ϱ ≤ 1 := by nlinarith
  have hCϱ : C₁ * ϱ ≤ 1 / 4 := by
    have : 256 * (K₀ * (C₁ * ϱ)) = 1 := by linarith [hϱ1, (by ring : 256 * (K₀ * (C₁ * ϱ)) = 256 * K₀ * C₁ * ϱ)]
    nlinarith [mul_pos (by linarith : 0 < C₁) hϱ0]
  set k : ℝ := 32 / ϱ with hk
  have hk1 : 1 ≤ k := by rw [hk, le_div_iff₀ hϱ0]; linarith
  set Q₁ := C₆ / √(cubeAverage criticalCorr 65) * 2 * (C₁ ^ 2 * 4096) with hQ₁
  set Q₂ := C₆ * C₅ * √(K * 48 ^ 2) * (C₁ * 64) with hQ₂
  set Q₃ := C₅ ^ 2 * (K * k ^ 2) * (C₁ * 512) with hQ₃
  have hQ1 : 0 ≤ Q₁ := by positivity
  have hQ2 : 0 ≤ Q₂ := by positivity
  have hQ3 : 0 ≤ Q₃ := by positivity
  set C := Q₁ + Q₂ + Q₃ + 16384 * (K₀ * C₁) with hCdef
  -- the case in which the bond is closer to the first site
  have main : ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ (p q : Site) (n : ℕ), ‖q - p‖ = n →
        n ≤ R + 1 → C ≤ n → ∀ w w' : Site, Adjacent w w' → ‖scaled 1 (w - p)‖ ≤ ‖scaled 1 (w - q)‖ →
          |couplingMean J fun σ => centred J (bondSpin w w') σ * (spin (σ p) * spin (σ q))|
            ≤ C * (cubeAverage criticalCorr n
              * predNorm J w w' (min (max ‖scaled 1 (w - p)‖ 4) (ϱ * n))) := by
    intro t R ht J hJ p q n hn hnR hCn w w' hw hpq
    have hnbig : 16384 * (K₀ * C₁) ≤ n := by linarith
    have hn0 : (1 : ℝ) ≤ n := by linarith
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn1
    have hnR' : (n : ℝ) ≤ R + 1 := by exact_mod_cast hnR
    have hr64 : 64 ≤ ϱ * n := by
      have h1 : ϱ * (16384 * (K₀ * C₁)) = 64 := by
        calc ϱ * (16384 * (K₀ * C₁)) = 64 * (256 * K₀ * C₁ * ϱ) := by ring
          _ = 64 := by rw [hϱ1, mul_one]
      rw [← h1]
      gcongr
    have hR : C₁ * (ϱ * n) ≤ R := by
      calc C₁ * (ϱ * n) = C₁ * ϱ * n := by ring
        _ ≤ 1 / 4 * n := by gcongr
        _ ≤ R := by linarith
    have hP := predNorm_nonneg J w w' (min (max ‖scaled 1 (w - p)‖ 4) (ϱ * n))
    have hP0 := mul_nonneg hAn.le hP
    set u := ‖scaled 1 (w - p)‖ with hu
    rcases lt_or_ge u 64 with h64 | h64
    · have hmin : min (max u 4) (ϱ * n) = max u 4 := min_eq_left (max_le (by linarith) (by linarith))
      rw [hmin] at hP0 ⊢
      refine (h.pair_close hE hC₆ hnear ht hJ hn ?_ hn1
        ((mul_le_mul_of_nonneg_left hr64 (by linarith)).trans hR) hw h64).trans ?_
      · have : (64 : ℝ) * K₀ * 65 ≤ n := by nlinarith
        exact_mod_cast this
      · exact mul_le_mul_of_nonneg_right (by linarith) hP0
    rcases le_total u (ϱ * n) with hur | hur
    · have hmin : min (max u 4) (ϱ * n) = u := by
        rw [max_eq_left (by linarith), min_eq_left hur]
      rw [hmin] at hP0 ⊢
      refine (h.pair_middle hE hA hC₅ hC₆ hspin hnear ht hJ hn hn1 hw h64 hpq ?_ ?_
        ((mul_le_mul_of_nonneg_left hur (by linarith)).trans hR)).trans ?_
      · calc 192 * K₀ * ‖scaled 1 (w - p)‖ ≤ 192 * K₀ * (ϱ * n) := by gcongr
          _ ≤ 256 * K₀ * C₁ * ϱ * n := by
              have : 0 ≤ (K₀ : ℝ) * ϱ * n := by positivity
              nlinarith
          _ = n := by rw [hϱ1, one_mul]
      · exact hur.trans (mul_le_of_le_one_left (by linarith) hϱ2)
      · exact mul_le_mul_of_nonneg_right (by linarith) hP0
    · have hmin : min (max u 4) (ϱ * n) = ϱ * n := by
        rw [max_eq_left (by linarith), min_eq_right hur]
      rw [hmin] at hP0 ⊢
      refine (h.pair_far hE hA hC₅ hspin ht hJ hn hn1 hw hr64 (mul_le_of_le_one_left (by linarith) hϱ2)
        hk1 ?_ hur (hur.trans hpq) hR).trans ?_
      · refine le_of_eq ?_
        rw [hk]; field_simp
      · exact mul_le_mul_of_nonneg_right (by linarith) hP0
  refine ⟨C, ϱ, by linarith, hϱ0, hCϱ, fun t R ht J hJ z n hz hnR hCn w w' hw => ?_⟩
  have h0 : w = w - 0 := (sub_zero w).symm
  rcases le_total ‖scaled 1 w‖ ‖scaled 1 (w - z)‖ with h1 | h1
  · rw [min_eq_left h1]
    have h2 := main t R ht J hJ 0 z n (by rw [sub_zero]; exact hz) hnR hCn w w' hw (by rwa [sub_zero])
    rw [sub_zero] at h2
    refine le_trans (le_of_eq ?_) h2
    exact congrArg _ (congrArg _ (funext fun σ => mul_comm _ _))
  · rw [min_eq_right h1]
    have h2 := main t R ht J hJ z 0 n (by rw [zero_sub, norm_neg]; exact hz) hnR hCn w w' hw
      (by rwa [sub_zero])
    refine le_trans (le_of_eq ?_) h2
    exact congrArg _ (congrArg _ (funext fun σ => by rw [bondSpin]; ring))

end IsingMag
