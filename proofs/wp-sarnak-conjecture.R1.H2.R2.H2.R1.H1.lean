import OMAReductions.R_wp_sarnak_conjecture_R1_H2_R2_H2_R1

-- Step wp-sarnak-conjecture.R1.H2.R2.H2.R1.H1
-- Credit: @Norm90732

open Filter Topology

lemma orbit_cover (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (ht : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg : Continuous g) (ε d : ℝ) (he : 0 < ε) (hd : 0 < d) :
    ∀ᶠ H : ℕ in Filter.atTop, ∃ C : Finset X, (C.card : ℝ) ≤ Real.exp (d * H) ∧
      ∀ y : X, ∃ z ∈ C, ∀ i < H, |g (T^[i] y) - g (T^[i] z)| ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε he
  let U := {p : X × X | dist p.1 p.2 < δ}
  have hU : U ∈ uniformity X := Metric.uniformity_basis_dist.mem_of_mem hδ
  have hsmall : ExpGrowth.expGrowthSup
      (fun H ↦ (Dynamics.coverMincard T Set.univ U H).toENNReal) < (d : EReal) :=
    (Dynamics.coverEntropyEntourage_le_coverEntropy T Set.univ hU).trans_lt
      (ht.trans_lt (EReal.coe_pos.mpr hd))
  filter_upwards [ExpGrowth.eventually_le_exp hsmall] with H hH
  obtain ⟨C, hC, hcard⟩ := (Dynamics.coverMincard_finite_iff T Set.univ U H).mp
    (Dynamics.coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hT) hU H)
  refine ⟨C, ?_, ?_⟩
  · change (Dynamics.coverMincard T Set.univ U H).toENNReal ≤ EReal.exp (d * (H : EReal)) at hH
    rw [← hcard, ENat.toENNReal_coe, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hH
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  · intro y
    obtain ⟨z, hz, hyz⟩ := hC (Set.mem_univ y)
    refine ⟨z, hz, fun i hi ↦ ?_⟩
    have hd' : dist (T^[i] y) (T^[i] z) < δ := Dynamics.mem_dynEntourage.mp hyz i hi
    simpa only [Real.dist_eq] using (hclose hd').le

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R1.H1 := orbit_cover
