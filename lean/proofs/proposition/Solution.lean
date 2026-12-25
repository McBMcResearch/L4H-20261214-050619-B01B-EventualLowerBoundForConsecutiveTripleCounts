import Target

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n => n + 1, 1, 2, Nat.zero_lt_one, fun _ _ h => Nat.succ_lt_succ h,
    by norm_num, by norm_num, ?_⟩
  intro X hX
  have h1 : ∀ i : ℕ, ((Finset.range 3).lcm (fun m => ((i + m + 1 : ℕ) : ℝ))) = 1 := by
    intro i
    rw [← Finset.normalize_lcm, normalize_eq_one]
    exact isUnit_of_dvd_one (Finset.lcm_dvd fun m _ =>
      isUnit_iff_dvd_one.mp (IsUnit.mk0 _ (by positivity)))
  have hset :
      {i : ℕ | ((Finset.range 3).lcm (fun m => ((i + m + 1 : ℕ) : ℝ))) < X} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [h1 i]
    linarith
  change (1 * X ^ (1 / 3 : ℝ) * Real.log X).toEReal <
    ({i : ℕ | ((Finset.range 3).lcm (fun m => ((i + m + 1 : ℕ) : ℝ))) < X}.encard : EReal)
  rw [hset, Set.encard_univ, ENat.card_eq_top_of_infinite]
  exact EReal.coe_lt_top _
