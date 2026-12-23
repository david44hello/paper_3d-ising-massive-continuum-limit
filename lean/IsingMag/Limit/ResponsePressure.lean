-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CumulantSummable
public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.DingSongSun
public import IsingMag.Lattice.Pressure
public import IsingMag.Lattice.Objects

/-!
# The derivatives of the pressure when the pair function decays exponentially

The coupling is such that the zero-field pair function decays exponentially.  In every field the covariance
of two spins is at most the zero-field pair function, so all bounds are uniform in the field.

* `resp_hasDerivAt_stateExpect`: the derivative of a local mean in the constant field `h` is the sum of the
  covariances with all spins, for every real `h`.
* `resp_exists_cumulant_uniform`: the cumulants of the spins decay exponentially, uniformly in the field.
* `resp_iteratedDeriv_pressure`: the derivative of order `n + 1` of the pressure at `h` is the sum over
  `z 1, …, z n` of the cumulants of the spins at `0, z 1, …, z n`, and the pressure is smooth.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-! ### The derivative of a local mean -/

/-- One summable function dominates the covariances of a local function with the single spins, for all
fields. -/
theorem resp_exists_covar_majorant (hG : Summable fun x : Site => stateCorr β 2 ![0, x])
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) : ∃ b : Site → ℝ, Summable b ∧ ∀ (g : Site → ℝ) (y : Site),
      |covar β g F fun σ => spin (σ y)| ≤ b y := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  refine ⟨fun y => M * ∑ x ∈ cube m, stateCorr β 2 ![x, y], ?_, fun g y => ?_⟩
  · refine (summable_sum fun x _ => ?_).mul_left M
    simp only [pair_eq_sub hβ x]
    exact (Equiv.subRight x).summable_iff.mpr hG
  · refine (abs_covar_spin_le_sum hβ hplus g hm hM y).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    exact Finset.sum_le_sum fun x _ => covar_spin_le hβ hplus g x y

/-- **The derivative in the field**, for every real `h`. -/
theorem resp_hasDerivAt_stateExpect (hG : Summable fun x : Site => stateCorr β 2 ![0, x])
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (h : ℝ) :
    HasDerivAt (fun h => stateExpect β (constField h) F)
      (∑' y, covar β (constField h) F fun σ => spin (σ y)) h := by
  classical
  -- the field `s` on a cube and zero outside
  let G : ℕ → ℝ → Site → ℝ := fun N s => raise (constField 0) (cube N) s
  have hGin : ∀ N s, ∀ y ∈ cube N, G N s y = constField s y := fun N s y hy => by
    simp only [G, raise_apply, hy, ite_true, mul_one, constField, zero_add]
  obtain ⟨b, hb, hle⟩ := resp_exists_covar_majorant hβ hplus hG hF
  -- the derivatives on finite cubes as sums over all sites
  let u : ℕ → ℝ → Site → ℝ := fun N s y =>
    if y ∈ cube N then covar β (G N s) F (fun σ => spin (σ y)) else 0
  have hu : ∀ N s, covar β (G N s) F (linearSum (cube N) fun _ => 1) = ∑' y, u N s y := by
    intro N s
    rw [covar_linearSum_right hβ hplus _ hF.continuous, tsum_eq_sum (s := cube N)
      fun y hy => by simp only [u, hy, ite_false]]
    exact Finset.sum_congr rfl fun y hy => by simp only [u, hy, ite_true, one_mul]
  have hub : ∀ N s y, |u N s y| ≤ b y := fun N s y => by
    by_cases hy : y ∈ cube N
    · simp only [u, hy, ite_true]
      exact hle _ y
    · simp only [u, hy, ite_false, abs_zero]
      exact (abs_nonneg _).trans (hle (constField 0) y)
  -- every single term converges, uniformly in the field
  have hterm : ∀ y, Tendsto (fun q : ℕ × ℝ => covar β (constField q.2) F (fun σ => spin (σ y))
      - u q.1 q.2 y) (atTop ×ˢ 𝓝 h) (𝓝 0) := fun y => by
    obtain ⟨ε, hε, hclose⟩ := exists_covar_close hβ hplus hF (isLocal_spin y)
    obtain ⟨N, hN⟩ := exists_cube_superset {y}
    refine squeeze_zero_norm' ?_ (hε.comp tendsto_fst)
    refine ((hclose.and (eventually_ge_atTop N)).prod_inl _).mono fun q hq => ?_
    have hy : y ∈ cube q.1 := hN q.1 hq.2 (Finset.mem_singleton_self y)
    simp only [u, hy, ite_true, Function.comp_apply]
    exact hq.1 _ _ fun z hz => (hGin q.1 q.2 z hz).symm
  have hsum : Tendsto (fun q : ℕ × ℝ => ∑' y, (covar β (constField q.2) F (fun σ => spin (σ y))
      - u q.1 q.2 y)) (atTop ×ˢ 𝓝 h) (𝓝 0) := by
    have h1 := tendsto_tsum_of_dominated_convergence (bound := fun y => b y + b y) (hb.add hb) hterm
      (Eventually.of_forall fun q y => (abs_sub _ _).trans (add_le_add (hle _ y) (hub q.1 q.2 y)))
    simpa using h1
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
    (f := fun N s => stateExpect β (G N s) F)
    (f' := fun N s => covar β (G N s) F (linearSum (cube N) fun _ => 1))
    (g' := fun s => ∑' y, covar β (constField s) F fun σ => spin (σ y)) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hsum δ hδ] with q hq1
    have hs1 : Summable fun y => covar β (constField q.2) F fun σ => spin (σ y) :=
      Summable.of_norm_bounded hb fun y => hle _ y
    have hs2 : Summable (u q.1 q.2) := Summable.of_norm_bounded hb (hub q.1 q.2)
    rw [hs1.tsum_sub hs2, dist_zero_right] at hq1
    rw [hu, Real.dist_eq]
    exact hq1
  · exact Eventually.of_forall fun q =>
      hasDerivAt_stateExpect_raise hβ hplus hF (constField 0) (cube q.1) q.2
  · refine Eventually.of_forall fun s => tendsto_stateExpect hβ hplus _ (fun m => ?_) hF
    exact (eventually_ge_atTop m).mono fun N hN y hy => hGin N s y (cube_mono hN hy)

/-- The derivative of a cumulant in the field, for every real `h`. -/
theorem resp_hasDerivAt_spinCumulant (hG : Summable fun x : Site => stateCorr β 2 ![0, x]) {n : ℕ}
    (z : Fin (n + 1) → Site) (h : ℝ) :
    HasDerivAt (fun h => spinCumulant β h z)
      (∑' y, spinCumulant β h (Fin.snoc z y : Fin (n + 2) → Site)) h := by
  let m : ℝ → Finset (Fin (n + 1)) → ℝ := fun h B =>
    stateExpect β (constField h) fun σ => ∏ i ∈ B, spin (σ (z i))
  let M : Site → Finset (Fin (n + 2)) → ℝ := fun y C =>
    stateExpect β (constField h) fun σ => ∏ i ∈ C, spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i))
  have hlast : ∀ i : Fin (n + 1), Fin.castSuccEmb i ≠ Fin.last (n + 1) := fun i =>
    (Fin.castSucc_lt_last i).ne
  have hnot : ∀ B : Finset (Fin (n + 1)), Fin.last (n + 1) ∉ B.map Fin.castSuccEmb := fun B hB => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hB
    exact hlast i hi
  have hM : ∀ y B, M y (B.map Fin.castSuccEmb) = m h B := fun y B => by
    simp only [M, m, Finset.prod_map, Fin.coe_castSuccEmb, Fin.snoc_castSucc]
  have hcov : ∀ B y, M y (insert (Fin.last (n + 1)) (B.map Fin.castSuccEmb))
      - m h B * M y {Fin.last (n + 1)}
      = covar β (constField h) (fun σ => ∏ i ∈ B, spin (σ (z i))) fun σ => spin (σ y) := fun B y => by
    have h1 : (fun σ : Site → Bool => ∏ i ∈ insert (Fin.last (n + 1)) (B.map Fin.castSuccEmb),
        spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i)))
        = fun σ => (∏ i ∈ B, spin (σ (z i))) * spin (σ y) := by
      funext σ
      rw [Finset.prod_insert (hnot B), Finset.prod_map, mul_comm]
      simp only [Fin.coe_castSuccEmb, Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : (fun σ : Site → Bool => ∏ i ∈ {Fin.last (n + 1)},
        spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i))) = fun σ => spin (σ y) := by
      funext σ
      rw [Finset.prod_singleton, Fin.snoc_last]
    rw [covar_eq _ _ (isLocal_prod_spin B z).continuous (continuous_spin_apply y)]
    simp only [M, m, h1, h2]
  have key := hasDerivAt_cumulantOf (e := Fin.castSuccEmb) (a := Fin.last (n + 1)) hlast
    (s := Finset.univ) Finset.univ_nonempty (m := m) (t := h) (M := M) hM
    (fun B => by
      simp only [hcov]
      obtain ⟨b, hb, hle⟩ := resp_exists_covar_majorant hβ hplus hG (isLocal_prod_spin B z)
      exact Summable.of_norm_bounded hb fun y => hle _ y)
    fun B => by
      simp only [hcov]
      exact resp_hasDerivAt_stateExpect hβ hplus hG (isLocal_prod_spin B z) h
  have huniv : insert (Fin.last (n + 1)) ((Finset.univ : Finset (Fin (n + 1))).map Fin.castSuccEmb)
      = Finset.univ := by
    rw [Fin.univ_castSuccEmb (n + 1), Finset.cons_eq_insert]
  rw [huniv] at key
  exact key.2

/-! ### Bounds for the cumulants -/

/-- **Uniform decay of the cumulants** of `n` spins, for all constant fields. -/
theorem resp_exists_cumulant_uniform {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (n : ℕ) :
    ∃ a' A' : ℝ, 0 < a' ∧ 0 < A' ∧ ∀ (h : ℝ) (y : Fin n → Site) (i j : Fin n),
      |spinCumulant β h y| ≤ A' * Real.exp (-(a' * ‖y i - y j‖)) := by
  set c₀ := cumulantConst (Finset.univ : Finset (Fin n)) with hc₀
  have hc₀0 : 0 ≤ c₀ := cumulantConst_nonneg _
  refine ⟨a / (n + 1), (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1) * Real.exp a), by positivity, by positivity,
    fun h y i j => ?_⟩
  set m : Finset (Fin n) → ℝ := fun B => stateExpect β (constField h) (spinBlock y B) with hm
  have hcum : spinCumulant β h y = cumulantOf m Finset.univ := rfl
  rw [hcum]
  have hm1 : ∀ B, |m B| ≤ 1 := fun B => by
    have h3 := norm_integral_le_of_norm_le_const (μ := (fieldState β (constField h) : Measure (Site → Bool)))
      (f := spinBlock y B) (C := 1)
      (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_spinBlock])
    rw [probReal_univ, mul_one] at h3
    exact h3
  obtain ⟨k, s, D, p, q, hD, hgap, hp, hq⟩ := exists_gap y i j
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the exponent
  have hexp : Real.exp (-(a * D)) ≤ Real.exp a * Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : ‖y i - y j‖ ≤ (n + 1) * ((D : ℝ) + 1) :=
      hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h4 : a / (n + 1) * ‖y i - y j‖ ≤ a / (n + 1) * ((n + 1) * ((D : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : a / (n + 1) * ((n + 1) * ((D : ℝ) + 1)) = a * (D + 1) := by field_simp
    linarith
  have hx0 : 0 < Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := Real.exp_pos _
  have hone : ∀ π : Finpartition (Finset.univ : Finset (Fin n)), ∏ _B ∈ π.parts, (1 : ℝ) ≤ 1 :=
    fun π => by rw [Finset.prod_const_one]
  have hfinal : ∀ ε : ℝ, ε ≤ ((n : ℝ) ^ 2 * A + 1) * Real.exp (-(a * D)) →
      0 ≤ ε → c₀ * ε ≤ (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1) * Real.exp a)
        * Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := fun ε hε hε0 => by
    calc c₀ * ε ≤ (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1)
          * (Real.exp a * Real.exp (-(a / (n + 1) * ‖y i - y j‖)))) := by
          refine mul_le_mul (by linarith) (hε.trans ?_) hε0 (by linarith)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · -- no gap: the cumulant is bounded
    have h3 := abs_cumulantOf_le (w := fun _ => 1) (P := 1) (fun B (_ : B ⊆ Finset.univ) => hm1 B)
      zero_le_one hone
    refine h3.trans (hfinal 1 ?_ zero_le_one)
    rw [hD0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ (n : ℝ) ^ 2 * A := by positivity
    linarith
  · -- the two sides of the gap
    set I : Finset (Fin n) := Finset.univ.filter fun l => y l k ≤ s with hI
    set J : Finset (Fin n) := Finset.univ.filter fun l => ¬ y l k ≤ s with hJ
    have hIJ : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
    have hunion : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hIne : I.Nonempty := ⟨p, by simp [hI, hp]⟩
    have hJne : J.Nonempty := ⟨q, by simp only [hJ, mem_filter, mem_univ, true_and]; omega⟩
    set ε := (n : ℝ) ^ 2 * A * Real.exp (-(a * D)) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hdiff : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |m B - m (B ∩ I) * m (B ∩ J)| ≤ ε * 1 := fun B _ => by
      have hB : B = B ∩ I ∪ B ∩ J := by rw [← inter_union_distrib_left, hunion, inter_univ]
      have hBd : Disjoint (B ∩ I) (B ∩ J) := hIJ.mono inter_subset_right inter_subset_right
      have h3 : m B - m (B ∩ I) * m (B ∩ J)
          = covar β (constField h) (spinBlock y (B ∩ I)) (spinBlock y (B ∩ J)) := by
        rw [covar_eq _ _ (continuous_spinBlock y _) (continuous_spinBlock y _)]
        congr 1
        change stateExpect _ _ (spinBlock y B) = _
        congr 1
        funext σ
        conv_lhs => rw [hB]
        exact Finset.prod_union hBd
      rw [h3, mul_one]
      refine abs_covar_spinBlock_le hβ hplus ha.le hA.le
        (fun x => (pairCov_le hβ hplus h x).trans (hG x)) y _ _ fun i' hi' j' hj' => ?_
      have h4 : y i' k ≤ s := (mem_filter.mp (mem_inter.mp hi').2).2
      have h5 : ¬ y j' k ≤ s := (mem_filter.mp (mem_inter.mp hj').2).2
      have h6 : s + D ≤ y j' k := (hgap j').resolve_left h5
      refine le_trans ?_ (norm_le_pi_norm (y j' - y i') k)
      rw [Int.norm_eq_abs, Pi.sub_apply]
      refine le_trans ?_ (le_abs_self _)
      exact_mod_cast (by omega : (D : ℤ) ≤ y j' k - y i' k)
    have h3 := abs_cumulantOf_le_of_split (m := m) (w := fun _ => 1) (P := 1) hIJ hIne hJne hunion
      (by simp only [hm, stateExpect]; simp [spinBlock]) hε0 (fun B _ => hm1 B)
      (fun B _ => by
        rw [abs_mul]
        exact mul_le_one₀ (hm1 _) (abs_nonneg _) (hm1 _)) hdiff zero_le_one hone
    rw [mul_one] at h3
    refine h3.trans (hfinal ε ?_ hε0)
    rw [hε]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The cumulants with one spin at the origin have one summable majorant for all constant fields. -/
theorem resp_exists_cumulant_majorant {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (j : ℕ) :
    ∃ b : (Fin j → Site) → ℝ, Summable b ∧ ∀ (h : ℝ) (z : Fin j → Site),
      |spinCumulant β h (Fin.cons 0 z : Fin (j + 1) → Site)| ≤ b z := by
  obtain ⟨a', A', ha', hA', hcum⟩ := resp_exists_cumulant_uniform hβ hplus ha hA hG (j + 1)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨fun _ => A', Summable.of_finite, fun h z => ?_⟩
    refine (hcum h _ 0 0).trans (le_of_eq ?_)
    rw [sub_self, norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  let f : Site → ℝ := fun x => Real.exp (-(a' / j * ‖x‖))
  have hf : Summable f := summable_exp_norm (div_pos ha' hj0)
  refine ⟨fun z => A' * ∏ i, |f (z i)|, (summable_prod_abs fun _ => hf).mul_left A', fun h z => ?_⟩
  -- the farthest site
  have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin j)) (fun i => ‖z i‖)
    Finset.univ_nonempty
  have h1 := hcum h (Fin.cons 0 z) l.succ 0
  rw [Fin.cons_succ, Fin.cons_zero, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA'.le)
  have h2 : ∀ i, |f (z i)| = Real.exp (-(a' / j * ‖z i‖)) := fun i => abs_of_pos (Real.exp_pos _)
  simp only [h2]
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff]
  calc ∑ i, a' / j * ‖z i‖ ≤ ∑ _i : Fin j, a' / j * ‖z l‖ :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hl i (Finset.mem_univ i)) (by positivity)
    _ = a' * ‖z l‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ### All derivatives of the magnetization -/

/-- The sum of the cumulants of the spins at `0, z 1, …, z n` over all `z`. -/
theorem resp_hasDerivAt_tsum_cumulant {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (n : ℕ) (h : ℝ) :
    HasDerivAt (fun h => ∑' z : Fin n → Site, spinCumulant β h (Fin.cons 0 z : Fin (n + 1) → Site))
      (∑' w : Fin (n + 1) → Site, spinCumulant β h (Fin.cons 0 w : Fin (n + 2) → Site)) h := by
  have hsum : Summable fun x : Site => stateCorr β 2 ![0, x] :=
    ((summable_exp_norm ha).mul_left A).of_nonneg_of_le (fun x => stateCorr_nonneg hβ _) hG
  obtain ⟨b, hb, hle⟩ := resp_exists_cumulant_majorant hβ hplus ha hA hG (n + 1)
  obtain ⟨c, hc, hlec⟩ := resp_exists_cumulant_majorant hβ hplus ha hA hG n
  have hcons : ∀ (z : Fin n → Site) (y : Site),
      (Fin.snoc (Fin.cons 0 z : Fin (n + 1) → Site) y : Fin (n + 2) → Site)
        = Fin.cons 0 (Fin.snoc z y : Fin (n + 1) → Site) := fun z y =>
    (Fin.cons_snoc_eq_snoc_cons (0 : Site) z y).symm
  have hb' := summable_snoc hb
  have hd := hasDerivAt_tsum (y₀ := h)
    (g := fun (z : Fin n → Site) s => spinCumulant β s (Fin.cons 0 z : Fin (n + 1) → Site))
    (g' := fun z s => ∑' y, spinCumulant β s
      (Fin.snoc (Fin.cons 0 z : Fin (n + 1) → Site) y : Fin (n + 2) → Site))
    hb'.prod (fun z s => resp_hasDerivAt_spinCumulant hβ hplus hsum _ s)
    (fun z s => tsum_of_norm_bounded (hb'.prod_factor z).hasSum fun y => by
      rw [hcons, Real.norm_eq_abs]
      exact hle s _)
    (Summable.of_norm_bounded hc (hlec h)) h
  have hs : Summable fun w : Fin (n + 1) → Site =>
      spinCumulant β h (Fin.cons 0 w : Fin (n + 2) → Site) := Summable.of_norm_bounded hb (hle h)
  refine hd.congr_deriv ?_
  rw [← tsum_snoc hs]
  simp only [hcons]

/-- The derivatives of the magnetization, for every real `h`. -/
theorem resp_iteratedDeriv_magnetization {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (n : ℕ) :
    iteratedDeriv n (thermalMagnetization β)
      = fun h => ∑' z : Fin n → Site, spinCumulant β h (Fin.cons 0 z : Fin (n + 1) → Site) := by
  induction n with
  | zero =>
    funext h
    rw [iteratedDeriv_zero, tsum_fintype, Fintype.sum_unique, spinCumulant_one]
    rfl
  | succ n ih =>
    funext h
    rw [iteratedDeriv_succ, ih]
    exact (resp_hasDerivAt_tsum_cumulant hβ hplus ha hA hG n h).deriv

/-! ### The pressure -/

theorem resp_magnetization_eq : thermalMagnetization β = magnetization β :=
  funext fun h => stateExpect_spin hβ hplus h 0

/-- The pressure is the integral of the magnetization. -/
theorem resp_pressure_eq (h : ℝ) :
    pressure β h = pressure β 0 + ∫ u in (0 : ℝ)..h, thermalMagnetization β u := by
  obtain ⟨P, hP⟩ := exists_pressure hβ hplus
  have h1 : ∀ h, pressure β h = P h := fun h => (hP h).limUnder_eq
  rw [h1, h1, resp_magnetization_eq hβ hplus]
  have h2 := tendsto_pressure_increment hβ hplus h
  simp only [← pressureBox_sub_eq] at h2
  have h3 := tendsto_nhds_unique ((hP h).sub (hP 0)) h2
  linarith

theorem resp_continuous_magnetization : Continuous (thermalMagnetization β) := by
  rw [resp_magnetization_eq hβ hplus]
  exact continuous_magnetization dingSongSunComparison hβ hplus

/-- The derivative of the pressure is the magnetization. -/
theorem resp_hasDerivAt_pressure (h : ℝ) : HasDerivAt (pressure β) (thermalMagnetization β h) h := by
  have hc := resp_continuous_magnetization hβ hplus
  have h1 : pressure β = fun h => pressure β 0 + ∫ u in (0 : ℝ)..h, thermalMagnetization β u :=
    funext (resp_pressure_eq hβ hplus)
  rw [h1]
  exact ((hc.integral_hasStrictDerivAt 0 h).hasDerivAt).const_add _

/-- **The derivatives of the pressure** are sums of cumulants. -/
theorem resp_iteratedDeriv_pressure {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (n : ℕ) (h : ℝ) :
    iteratedDeriv (n + 1) (pressure β) h
      = ∑' z : Fin n → Site, spinCumulant β h (Fin.cons 0 z : Fin (n + 1) → Site) := by
  have h1 : deriv (pressure β) = thermalMagnetization β :=
    funext fun h => (resp_hasDerivAt_pressure hβ hplus h).deriv
  rw [iteratedDeriv_succ', h1, resp_iteratedDeriv_magnetization hβ hplus ha hA hG]

/-- The pressure is smooth. -/
theorem resp_contDiff_pressure {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(a * ‖x‖))) (n : ℕ) :
    ContDiff ℝ n (pressure β) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := (n : ℕ∞)) fun m _ => ?_
  rcases m with _ | m
  · rw [iteratedDeriv_zero]
    exact fun h => (resp_hasDerivAt_pressure hβ hplus h).differentiableAt
  · rw [show iteratedDeriv (m + 1) (pressure β) = fun h => ∑' z : Fin m → Site,
      spinCumulant β h (Fin.cons 0 z : Fin (m + 1) → Site) from
      funext (resp_iteratedDeriv_pressure hβ hplus ha hA hG m)]
    exact fun h => (resp_hasDerivAt_tsum_cumulant hβ hplus ha hA hG m h).differentiableAt

end State

end IsingMag
