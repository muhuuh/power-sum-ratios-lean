import Strict -- `Strict.lean` in this folder

/-!
# The second conjecture of van de Lune and te Riele (2005) fails for every `n ≥ 1`

CWI report PNA-R0502, Part II, conjectures that for fixed `n` the function `σ_{n+1}(s)^2 / (σ_n(s) σ_{n+2}(s))` is
log-convex in `s` on `ℝ`. Its logarithm is `s * L + g s` with `g → 0` at `+∞`. If it were convex, `g` would be
convex with limit `0`, hence nonnegative. But `g s < 0` for large `s`, because the largest base in the tails is
`(n+1)/(n+2)`, and it comes from `σ_{n+2}` in the denominator.
-/

namespace PowerSumRatio

open Real Filter Topology Finset OMA.S_mo_107534

namespace Second

/-- A convex function that approaches a line at `+∞` stays above that line. -/
theorem nonneg_of_convex_of_tendsto {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (h0 : Tendsto g atTop (𝓝 0)) (s : ℝ) :
    0 ≤ g s := by
  by_contra! hs
  obtain ⟨t, ht, hst⟩ := ((h0.eventually (lt_mem_nhds hs)).and (eventually_gt_atTop s)).exists
  have hd : 0 < (g t - g s) / (t - s) := div_pos (sub_pos.2 ht) (sub_pos.2 hst)
  obtain ⟨u, hu1, hu2, hu3⟩ := ((h0.eventually (gt_mem_nhds one_pos)).and
    ((eventually_gt_atTop t).and (eventually_gt_atTop (t + (1 - g t) / ((g t - g s) / (t - s)))))).exists
  have h := hg.slope_mono_adjacent (Set.mem_univ s) (Set.mem_univ u) hst hu2
  rw [le_div_iff₀ (sub_pos.2 hu2)] at h
  have h2 : (1 - g t) / ((g t - g s) / (t - s)) < u - t := by linarith
  rw [div_lt_iff₀ hd] at h2
  nlinarith

/-- The terms of `σ_{m+1}(s) / (m+1)^s` below the last one. -/
noncomputable def tail (m : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) / (m + 1)) ^ s

theorem tail_nonneg (m : ℕ) (s : ℝ) : 0 ≤ tail m s := sum_nonneg fun _ _ => by positivity

theorem log_powerSum (m : ℕ) (s : ℝ) : log (powerSum (m + 1) s) = s * log (m + 1) + log (1 + tail m s) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h : powerSum (m + 1) s = ((m : ℝ) + 1) ^ s * (1 + tail m s) := by
    rw [powerSum, sum_Icc_succ_top (by omega), tail, mul_add, mul_sum, mul_one, add_comm]
    push_cast
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [div_rpow (by positivity) hm.le, mul_div_cancel₀ _ (rpow_pos_of_pos hm s).ne']
  rw [h, log_mul (rpow_pos_of_pos hm s).ne' (by linarith [tail_nonneg m s]), log_rpow hm]

theorem tendsto_tail (m : ℕ) : Tendsto (tail m) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) / (m + 1)) ^ s) atTop
      (𝓝 (∑ _k ∈ Finset.Icc 1 m, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk1 : (k : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hk).2
    refine tendsto_rpow_atTop_of_base_lt_one _ ?_ ?_
    · have : (0 : ℝ) ≤ (k : ℝ) / (m + 1) := by positivity
      linarith
    · rw [div_lt_one (by positivity)]; linarith
  rw [sum_const_zero] at h
  exact h

theorem tail_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : tail m s ≤ m * ((m : ℝ) / (m + 1)) ^ s := by
  have h : ∀ k ∈ Finset.Icc 1 m, ((k : ℝ) / (m + 1)) ^ s ≤ ((m : ℝ) / (m + 1)) ^ s := fun k hk => by
    have hk1 : (k : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hk).2
    gcongr
  simpa [tail] using sum_le_sum h

theorem le_tail (m : ℕ) (hm : 1 ≤ m) (s : ℝ) : ((m : ℝ) / (m + 1)) ^ s ≤ tail m s :=
  single_le_sum (f := fun k : ℕ => ((k : ℝ) / (m + 1)) ^ s) (fun _ _ => by positivity) (mem_Icc.2 ⟨hm, le_rfl⟩)

end Second

open Second in
/-- **The second conjecture fails for every `n ≥ 1`**, even without strictness. -/
theorem second_conjecture_false : ∀ n : ℕ, 1 ≤ n →
    ¬ ConvexOn ℝ Set.univ
      (fun s : ℝ => Real.log (powerSum (n + 1) s ^ 2 / (powerSum n s * powerSum (n + 2) s))) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro hc
  set g : ℝ → ℝ := fun s => 2 * log (1 + tail (m + 1) s) - log (1 + tail m s) - log (1 + tail (m + 2) s) with hg
  set L : ℝ := 2 * log (m + 2) - log (m + 1) - log (m + 3) with hL
  have hpos : ∀ (j : ℕ) (s : ℝ), 0 < powerSum (j + 1) s := fun j s =>
    sum_pos (fun k hk => rpow_pos_of_pos (by exact_mod_cast (mem_Icc.1 hk).1) s) ⟨1, by simp⟩
  have hf : ∀ s : ℝ, log (powerSum (m + 1 + 1) s ^ 2 / (powerSum (m + 1) s * powerSum (m + 1 + 2) s)) = s * L + g s := by
    intro s
    rw [log_div (pow_pos (hpos _ s) 2).ne' (mul_pos (hpos _ s) (hpos _ s)).ne', log_pow,
      log_mul (hpos _ s).ne' (hpos _ s).ne', log_powerSum (m + 1), log_powerSum m, log_powerSum (m + 2)]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 2 + 1 = m + 3 by ring]
    simp only [hg, hL]
    ring
  have hgc : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [hf, smul_eq_mul] at h ⊢
    nlinarith
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h : ∀ j, Tendsto (fun s => log (1 + tail j s)) atTop (𝓝 0) := fun j => by
      have h1 := ((tendsto_tail j).const_add 1).log (by norm_num)
      simpa using h1
    simpa [hg] using (((h (m + 1)).const_mul 2).sub (h m)).sub (h (m + 2))
  -- for large `s` the last tail wins
  set a : ℝ := ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) with ha
  set c : ℝ := ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) + 1) with hc'
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  have hac : 1 < c / a := by
    rw [one_lt_div ha0, ha, hc', div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  obtain ⟨s, hs, hs0⟩ := (((tendsto_rpow_atTop_of_base_gt_one _ hac).eventually_gt_atTop (4 * ((m + 1 : ℕ) : ℝ))).and
    (eventually_ge_atTop 0)).exists
  rw [div_rpow hc0.le ha0.le, lt_div_iff₀ (rpow_pos_of_pos ha0 s)] at hs
  have h1 := tail_le (m + 1) hs0
  have h2 := le_tail (m + 2) (by omega) s
  have hc1 : c ^ s ≤ 1 := rpow_le_one hc0.le (by rw [hc', div_le_one (by positivity)]; linarith) hs0
  have hcs := rpow_pos_of_pos hc0 s
  have h3 : log (1 + tail (m + 1) s) ≤ tail (m + 1) s := by
    have := log_le_sub_one_of_pos (show 0 < 1 + tail (m + 1) s by linarith [tail_nonneg (m + 1) s]); linarith
  have h4 : 0 ≤ log (1 + tail m s) := log_nonneg (by linarith [tail_nonneg m s])
  have h5 : c ^ s / 2 ≤ log (1 + tail (m + 2) s) := by
    refine le_trans ?_ (log_le_log (by linarith) (show 1 + c ^ s ≤ 1 + tail (m + 2) s by linarith))
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + c ^ s by linarith)
    refine le_trans ?_ this
    rw [show 1 - (1 + c ^ s)⁻¹ = c ^ s / (1 + c ^ s) by field_simp; ring]
    gcongr
    linarith
  have h6 := nonneg_of_convex_of_tendsto hgc hg0 s
  simp only [hg] at h6
  linarith

end PowerSumRatio

#check @PowerSumRatio.second_conjecture_false
#print axioms PowerSumRatio.second_conjecture_false
