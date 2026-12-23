import OMAStatements.S_mo_107534
import Mathlib
import Proof -- `Proof.lean` in this folder, compiled unchanged

/-!
# Strict log-convexity of ratios of power sums, and two monotonicity corollaries

`powerSum n x = 1^x + 2^x + ... + n^x` (from the statement file of mo-107534) and
`F n x = log (powerSum (n + 1) x / powerSum n x)`.

Everything here is deduced from the convexity of `F n` on `ℝ`, which is the finished theorem
mo-107534 (`OMA.solution` in `Proof.lean`) and enters as the explicit hypothesis `hconv`:

* `strictConvexOn_F`: `F n` is strictly convex on `ℝ`;
* `slope_F_lt`, `meanRatio_lt` (Alzer-Jagers): `(F n x - F n 0) / x` and
  `((powerSum (n + 1) x / (n + 1)) / (powerSum n x / n)) ^ (1 / x)` are strictly increasing
  in `x ≠ 0`;
* `gaoP_lt`, `gaoP_strictAntiOn` (Gao's form of Bennett's question): the reciprocal `gaoP n r` is
  strictly decreasing.

Idea of the strictness: a convex real-analytic function on `ℝ` that is not strictly convex is
affine, but `F n` is positive and tends to `0` at `-∞`, so it is not affine.
-/

namespace PowerSumRatio

open Set Filter Topology OMA.S_mo_107534

/-! ### A convex real-analytic function is strictly convex or affine -/

/-- A convex function that meets its chord over `[x, y]` at one interior point `z` agrees with the
chord on all of `(x, y)`. -/
lemma eq_chord_of_touch {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {x z y : ℝ} (hxz : x < z)
    (hzy : z < y) (h : (y - x) * f z = (y - z) * f x + (z - x) * f y) {w : ℝ} (hxw : x < w)
    (hwy : w < y) : (y - x) * f w = (y - w) * f x + (w - x) * f y := by
  refine le_antisymm (hf.secant_mono_aux1 (mem_univ x) (mem_univ y) hxw hwy) ?_
  have hyx : 0 ≤ y - x := by linarith
  rcases lt_trichotomy w z with hwz | rfl | hzw
  · have h1 := mul_le_mul_of_nonneg_left
      (hf.secant_mono_aux1 (mem_univ w) (mem_univ y) hwz hzy) hyx
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hzy)
    linear_combination h1 - (y - w) * h
  · exact h.ge
  · have h1 := mul_le_mul_of_nonneg_left
      (hf.secant_mono_aux1 (mem_univ x) (mem_univ w) hxz hzw) hyx
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hxz)
    linear_combination h1 - (w - x) * h

/-- A convex real-analytic function on `ℝ` that is not affine is strictly convex. -/
theorem strictConvexOn_of_analytic {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (ha : AnalyticOnNhd ℝ f univ) (hna : ¬ ∃ c m : ℝ, ∀ x, f x = c + m * x) :
    StrictConvexOn ℝ univ f := by
  refine LinearOrder.strictConvexOn_of_lt convex_univ fun x _ y _ hxy a b ha0 hb0 hab => ?_
  refine lt_of_le_of_ne (hf.2 (mem_univ x) (mem_univ y) ha0.le hb0.le hab) fun heq => hna ?_
  simp only [smul_eq_mul] at heq
  obtain rfl : b = 1 - a := by linarith
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hxz : x < a * x + (1 - a) * y := by nlinarith [mul_pos hb0 hyx]
  have hzy : a * x + (1 - a) * y < y := by nlinarith [mul_pos ha0 hyx]
  have hz : (y - x) * f (a * x + (1 - a) * y)
      = (y - (a * x + (1 - a) * y)) * f x + ((a * x + (1 - a) * y) - x) * f y := by
    rw [heq]; ring
  have hev : f =ᶠ[𝓝 (a * x + (1 - a) * y)]
      fun w => (f x - (f y - f x) / (y - x) * x) + (f y - f x) / (y - x) * w := by
    filter_upwards [Ioo_mem_nhds hxz hzy] with w hw
    have h1 := eq_chord_of_touch hf hxz hzy hz hw.1 hw.2
    field_simp
    linear_combination h1
  have hL : AnalyticOnNhd ℝ
      (fun w : ℝ => (f x - (f y - f x) / (y - x) * x) + (f y - f x) / (y - x) * w) univ :=
    fun w _ => by fun_prop
  exact ⟨_, _, fun w => congrFun (ha.eq_of_eventuallyEq hL hev) w⟩

/-! ### The function `F n` -/

/-- `F n x = log (σ_{n+1}(x) / σ_n(x))`. -/
noncomputable def F (n : ℕ) (x : ℝ) : ℝ := Real.log (powerSum (n + 1) x / powerSum n x)

lemma powerSum_succ (n : ℕ) (x : ℝ) :
    powerSum (n + 1) x = powerSum n x + ((n : ℝ) + 1) ^ x := by
  unfold powerSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma one_le_powerSum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 1 ≤ powerSum n x := by
  have h := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ x) (s := Finset.Icc 1 n)
    (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) x) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  simpa [powerSum] using h

lemma powerSum_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < powerSum n x :=
  lt_of_lt_of_le one_pos (one_le_powerSum hn x)

lemma powerSum_zero (n : ℕ) : powerSum n 0 = n := by
  simp [powerSum]

lemma ratio_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < powerSum (n + 1) x / powerSum n x :=
  div_pos (powerSum_pos (by omega) x) (powerSum_pos hn x)

lemma analyticAt_powerSum (n : ℕ) (x : ℝ) : AnalyticAt ℝ (powerSum n) x := by
  have h : powerSum n = fun y => ∑ k ∈ Finset.Icc 1 n, Real.exp (Real.log (k : ℝ) * y) := by
    funext y
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    exact Real.rpow_def_of_pos hk0 y
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_const.mul analyticAt_id).rexp'

lemma analyticOnNhd_F {n : ℕ} (hn : 1 ≤ n) : AnalyticOnNhd ℝ (F n) univ := fun x _ =>
  AnalyticAt.log ((analyticAt_powerSum (n + 1) x).fun_div (analyticAt_powerSum n x)
    (powerSum_pos hn x).ne') (ratio_pos hn x)

lemma F_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < F n x := by
  refine Real.log_pos ((one_lt_div (powerSum_pos hn x)).2 ?_)
  rw [powerSum_succ]
  have : (0 : ℝ) < ((n : ℝ) + 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
  linarith

lemma F_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : F n x ≤ ((n : ℝ) + 1) ^ x := by
  have hs := powerSum_pos hn x
  have ht : (0 : ℝ) < ((n : ℝ) + 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
  calc F n x ≤ powerSum (n + 1) x / powerSum n x - 1 :=
        Real.log_le_sub_one_of_pos (ratio_pos hn x)
    _ = ((n : ℝ) + 1) ^ x / powerSum n x := by
        rw [powerSum_succ]; field_simp; ring
    _ ≤ ((n : ℝ) + 1) ^ x := div_le_self ht.le (one_le_powerSum hn x)

/-- `F n` is positive and tends to `0` at `-∞`, so it is not affine. -/
lemma F_not_affine {n : ℕ} (hn : 1 ≤ n) : ¬ ∃ c m : ℝ, ∀ x, F n x = c + m * x := by
  rintro ⟨c, m, h⟩
  have hc : 0 < c := by simpa [h] using F_pos hn 0
  rcases lt_or_ge 0 m with hm | hm
  · have h1 := F_pos hn (-(c / m))
    rw [h] at h1
    have h2 : m * -(c / m) = -c := by field_simp
    linarith
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := F_le hn (-(k : ℝ))
    rw [h, Real.rpow_neg (by positivity), Real.rpow_natCast] at h1
    have h2 : (((n : ℝ) + 1) ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith) k)
    have h3 : 0 ≤ m * -(k : ℝ) :=
      mul_nonneg_of_nonpos_of_nonpos hm (neg_nonpos.2 (Nat.cast_nonneg k))
    linarith

/-! ### Strict convexity -/

theorem strictConvexOn_F {n : ℕ} (hn : 1 ≤ n) (hconv : ConvexOn ℝ univ (F n)) :
    StrictConvexOn ℝ univ (F n) :=
  strictConvexOn_of_analytic hconv (analyticOnNhd_F hn) (F_not_affine hn)

/-! ### Alzer-Jagers -/

theorem slope_F_lt {n : ℕ} (hn : 1 ≤ n) (hconv : ConvexOn ℝ univ (F n)) {x y : ℝ}
    (hxy : x < y) (hx : x ≠ 0) (hy : y ≠ 0) :
    (F n x - F n 0) / x < (F n y - F n 0) / y := by
  simpa using (strictConvexOn_F hn hconv).secant_strict_mono (mem_univ 0) (mem_univ x)
    (mem_univ y) hx hy hxy

/-- The `1/x`-th power of the ratio of the mean of `1^x, ..., (n+1)^x` to the mean of
`1^x, ..., n^x`. -/
noncomputable def meanRatio (n : ℕ) (x : ℝ) : ℝ :=
  ((powerSum (n + 1) x / ((n : ℝ) + 1)) / (powerSum n x / n)) ^ (1 / x)

lemma meanRatio_eq_exp {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    meanRatio n x = Real.exp ((F n x - F n 0) / x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := powerSum_pos hn x
  have h2 := powerSum_pos (n := n + 1) (by omega) x
  have hb : (powerSum (n + 1) x / ((n : ℝ) + 1)) / (powerSum n x / n)
      = (powerSum (n + 1) x / powerSum n x) / (((n : ℝ) + 1) / n) := by
    field_simp
  have h0 : F n 0 = Real.log (((n : ℝ) + 1) / n) := by
    simp [F, powerSum_zero]
  rw [meanRatio, hb, Real.rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by positivity), h0, F, mul_one_div]

theorem meanRatio_lt {n : ℕ} (hn : 1 ≤ n) (hconv : ConvexOn ℝ univ (F n)) {x y : ℝ}
    (hxy : x < y) (hx : x ≠ 0) (hy : y ≠ 0) : meanRatio n x < meanRatio n y := by
  rw [meanRatio_eq_exp hn, meanRatio_eq_exp hn]
  exact Real.exp_lt_exp.2 (slope_F_lt hn hconv hxy hx hy)

/-! ### Gao's form of Bennett's question -/

/-- Gao's `P_n(r)`: the `1/r`-th power of the ratio of the mean of `1^r, ..., n^r` to the mean of
`1^r, ..., (n+1)^r`. -/
noncomputable def gaoP (n : ℕ) (r : ℝ) : ℝ :=
  ((1 / (n : ℝ) * powerSum n r) / (1 / ((n : ℝ) + 1) * powerSum (n + 1) r)) ^ (1 / r)

lemma gaoP_eq_inv {n : ℕ} (hn : 1 ≤ n) (r : ℝ) : gaoP n r = (meanRatio n r)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := powerSum_pos hn r
  have h2 := powerSum_pos (n := n + 1) (by omega) r
  rw [gaoP, meanRatio, ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp

theorem gaoP_lt {n : ℕ} (hn : 1 ≤ n) (hconv : ConvexOn ℝ univ (F n)) {r s : ℝ}
    (hrs : r < s) (hr : r ≠ 0) (hs : s ≠ 0) : gaoP n s < gaoP n r := by
  rw [gaoP_eq_inv hn, gaoP_eq_inv hn]
  have h : 0 < meanRatio n r := by rw [meanRatio_eq_exp hn]; exact Real.exp_pos _
  exact inv_strictAnti₀ h (meanRatio_lt hn hconv hrs hr hs)

theorem gaoP_strictAntiOn {n : ℕ} (hn : 1 ≤ n) (hconv : ConvexOn ℝ univ (F n)) :
    StrictAntiOn (gaoP n) (Ioi 1) := fun r hr s hs hrs =>
  gaoP_lt hn hconv hrs (by rintro rfl; norm_num at hr) (by rintro rfl; norm_num at hs)

/-! ### The case `n = 1`, which mo-107534 does not contain -/

/-- `F 1 x = log (1 + 2 ^ x)` is convex, by the weighted inequality of the means. -/
theorem convexOn_F_one : ConvexOn ℝ univ (F 1) := by
  have hF : ∀ x, F 1 x = Real.log (1 + (2 : ℝ) ^ x) := fun x => by
    have h1 : powerSum 1 x = 1 := by simp [powerSum]
    rw [F, powerSum_succ, h1]
    norm_num
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, hF]
  have hu : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos two_pos x
  have hv : (0 : ℝ) < 2 ^ y := Real.rpow_pos_of_pos two_pos y
  set u : ℝ := 2 ^ x with hudef
  set v : ℝ := 2 ^ y with hvdef
  have hpow : (2 : ℝ) ^ (a * x + b * y) = u ^ a * v ^ b := by
    rw [Real.rpow_add two_pos, mul_comm a x, mul_comm b y, Real.rpow_mul two_pos.le,
      Real.rpow_mul two_pos.le]
  have hU : (0 : ℝ) < 1 + u := by linarith
  have hV : (0 : ℝ) < 1 + v := by linarith
  have hD : (0 : ℝ) < (1 + u) ^ a * (1 + v) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hU a) (Real.rpow_pos_of_pos hV b)
  have e1 := Real.geom_mean_le_arith_mean2_weighted ha hb (one_div_pos.2 hU).le
    (one_div_pos.2 hV).le hab
  have e2 := Real.geom_mean_le_arith_mean2_weighted ha hb (div_pos hu hU).le
    (div_pos hv hV).le hab
  rw [Real.div_rpow zero_le_one hU.le, Real.div_rpow zero_le_one hV.le, Real.one_rpow,
    Real.one_rpow] at e1
  rw [Real.div_rpow hu.le hU.le, Real.div_rpow hv.le hV.le] at e2
  have hsum : a * (1 / (1 + u)) + b * (1 / (1 + v))
      + (a * (u / (1 + u)) + b * (v / (1 + v))) = 1 := by
    field_simp
    linear_combination (1 + u) * (1 + v) * hab
  have key : (1 + u ^ a * v ^ b) / ((1 + u) ^ a * (1 + v) ^ b) ≤ 1 := by
    calc (1 + u ^ a * v ^ b) / ((1 + u) ^ a * (1 + v) ^ b)
        = 1 / (1 + u) ^ a * (1 / (1 + v) ^ b)
          + u ^ a / (1 + u) ^ a * (v ^ b / (1 + v) ^ b) := by
          field_simp
      _ ≤ 1 := by linarith
  rw [hpow, ← Real.log_rpow hU, ← Real.log_rpow hV, ← Real.log_mul
    (Real.rpow_pos_of_pos hU a).ne' (Real.rpow_pos_of_pos hV b).ne']
  refine Real.log_le_log ?_ ((div_le_one hD).1 key)
  have := mul_pos (Real.rpow_pos_of_pos hu a) (Real.rpow_pos_of_pos hv b)
  linarith

end PowerSumRatio

/-! ### The results, with the hypothesis discharged by the finished theorem mo-107534 -/

namespace PowerSumRatio

open Set OMA.S_mo_107534

/-- `F n` is convex for every `n ≥ 1`: `n = 1` by hand, `n ≥ 2` is the finished theorem. -/
theorem convexOn_F {n : ℕ} (hn : 1 ≤ n) : ConvexOn ℝ univ (F n) := by
  rcases hn.eq_or_lt with rfl | h
  · exact convexOn_F_one
  · exact OMA.solution n h

/-- **Strict log-convexity.** For every `n ≥ 2`, `x ↦ log (σ_{n+1}(x) / σ_n(x))` is strictly convex on `ℝ`. -/
theorem strict_log_convexity : ∀ n : ℕ, 2 ≤ n →
    StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x)) :=
  fun n hn => strictConvexOn_F (by omega) (OMA.solution n hn)

/-- **Alzer-Jagers**, slope form. -/
theorem alzer_jagers_slope : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℝ, x < y → x ≠ 0 → y ≠ 0 →
    (Real.log (powerSum (n + 1) x / powerSum n x)
        - Real.log (powerSum (n + 1) 0 / powerSum n 0)) / x
      < (Real.log (powerSum (n + 1) y / powerSum n y)
        - Real.log (powerSum (n + 1) 0 / powerSum n 0)) / y :=
  fun n hn _ _ hxy hx hy => slope_F_lt (by omega) (OMA.solution n hn) hxy hx hy

/-- **Alzer-Jagers**, power form. -/
theorem alzer_jagers : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℝ, x < y → x ≠ 0 → y ≠ 0 →
    ((powerSum (n + 1) x / ((n : ℝ) + 1)) / (powerSum n x / n)) ^ (1 / x)
      < ((powerSum (n + 1) y / ((n : ℝ) + 1)) / (powerSum n y / n)) ^ (1 / y) :=
  fun n hn _ _ hxy hx hy => meanRatio_lt (by omega) (OMA.solution n hn) hxy hx hy

/-- **Gao's form of Bennett's question**: `P_n(r)` is strictly decreasing for `r > 1`. -/
theorem gao_bennett : ∀ n : ℕ, 2 ≤ n →
    StrictAntiOn (fun r : ℝ =>
      ((1 / (n : ℝ) * powerSum n r) / (1 / ((n : ℝ) + 1) * powerSum (n + 1) r)) ^ (1 / r))
      (Set.Ioi 1) :=
  fun n hn => gaoP_strictAntiOn (by omega) (OMA.solution n hn)

/-- **The three results for every `n ≥ 1`**, the case `n = 1` included. -/
theorem all_lengths (n : ℕ) (hn : 1 ≤ n) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x)) ∧
    (∀ x y : ℝ, x < y → x ≠ 0 → y ≠ 0 →
      ((powerSum (n + 1) x / ((n : ℝ) + 1)) / (powerSum n x / n)) ^ (1 / x)
        < ((powerSum (n + 1) y / ((n : ℝ) + 1)) / (powerSum n y / n)) ^ (1 / y)) ∧
    StrictAntiOn (fun r : ℝ =>
      ((1 / (n : ℝ) * powerSum n r) / (1 / ((n : ℝ) + 1) * powerSum (n + 1) r)) ^ (1 / r))
      (Set.Ioi 1) :=
  ⟨strictConvexOn_F hn (convexOn_F hn),
    fun _ _ hxy hx hy => meanRatio_lt hn (convexOn_F hn) hxy hx hy,
    gaoP_strictAntiOn hn (convexOn_F hn)⟩

end PowerSumRatio

#check @OMA.solution
#print axioms OMA.solution
#print axioms PowerSumRatio.strict_log_convexity
#print axioms PowerSumRatio.alzer_jagers_slope
#print axioms PowerSumRatio.alzer_jagers
#print axioms PowerSumRatio.gao_bennett
#print axioms PowerSumRatio.all_lengths
