module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Lemma1_5

/-!
# Proof of Corollary 1.6

Helper declarations for the proof of Corollary 1.6. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.corollary_1_6`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Corollary1_6

noncomputable section

private noncomputable def a : ℝ := 2 - Real.sqrt 2
private noncomputable def c : ℝ := 1 - (Real.sqrt 2)⁻¹
private noncomputable def R : ℝ := 3 + 2 * Real.sqrt 2
private noncomputable def A : ℝ := 1 / (2 * Real.sqrt (Real.pi * Real.sqrt 2))

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]
private theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

private theorem a_pos : 0 < a := by dsimp [a]; linarith [sqrt_two_lt_two]
private theorem c_pos : 0 < c := by
  have hinv : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one₀ sqrt_two_pos]
    exact one_lt_sqrt_two
  dsimp [c]
  linarith
private theorem hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ) := by
  simpa only [c, geometricTailCriticalParam] using geometricTailCriticalParam_mem

private theorem geometric_zero_toReal : (geometricTailOffspring hc 0).toReal = a := by
  have hc2 : c < 1 / 2 := hc.2
  have hnonneg : 0 ≤ (1 - 2 * c) / (1 - c) := by
    apply div_nonneg
    · dsimp [c] at hc2 ⊢
      linarith
    · dsimp [c] at hc2 ⊢
      linarith
  rw [geometricTailOffspring_zero, ENNReal.toReal_ofReal hnonneg]
  dsimp [a, c]
  have hs := sqrt_two_pos.ne'
  field_simp
  ring

private theorem card_mul_weight (n : ℕ) (hn : 2 ≤ n) :
    (Fintype.card (PolygonDissection n) : ℝ) * a ^ n * c ^ (n - 1) = leafProb mu n := by
  have hmu : mu = geometricTailOffspring hc := by
    unfold mu geometricTailCriticalOffspring
    congr

  rw [hmu, leafProb, Measure.real]
  change _ = ((LocallyFinite.bienaymeLaw (geometricTailOffspring hc).toMeasure)
    (LocallyFinite.leafCountEvent n)).toReal
  rw [LocallyFinite.bienaymeLaw_leafCountEvent _ (geometricTailOffspring_one hc) n,
    leafOnlyNormalizer_eq _ hn]
  rw [dissectionNormalizer]
  simp_rw [dissectionWeight_geometricTailOffspring hc hn]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal c_pos.le, geometric_zero_toReal]
  ring

private theorem leafProb_eq_card (n : ℕ) (hn : 2 ≤ n) :
    leafProb mu n = (Fintype.card (PolygonDissection n) : ℝ) * (a ^ n * c ^ (n - 1)) := by
  rw [← card_mul_weight n hn]
  ring

private theorem R_eq_inv : R = (c * a)⁻¹ := by
  dsimp [R, c, a]
  have hs := sqrt_two_pos.ne'
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [sqrt_two_sq]
  rw [hinv]
  have hne : (1 - Real.sqrt 2 / 2) * (2 - Real.sqrt 2) ≠ 0 := by
    apply mul_ne_zero <;> linarith [sqrt_two_lt_two]
  have hane : 2 - Real.sqrt 2 ≠ 0 := by linarith [sqrt_two_lt_two]
  field_simp [hne, hane]
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [sqrt_two_sq]
  ring_nf
  nlinarith [sqrt_two_sq, hs3]

private theorem weight_inverse (k : ℕ) :
    (a ^ (k + 1) * c ^ k)⁻¹ = c ^ 2 * a * R ^ (k + 2) := by
  rw [R_eq_inv]
  simp only [mul_inv_rev, mul_pow, inv_pow]
  have ha := a_pos.ne'
  have hc' := c_pos.ne'
  field_simp
  ring

private theorem c_eq_a_half : c = a / 2 := by
  dsimp [c, a]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hs := sqrt_two_pos.ne'
    field_simp
    nlinarith [sqrt_two_sq]
  rw [hinv]
  ring

private theorem final_constant :
    A * c ^ 2 * a = 1 / 4 * Real.sqrt ((99 * Real.sqrt 2 - 140) / Real.pi) := by
  have hsub : 10 - 7 * Real.sqrt 2 > 0 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hX : 0 < 99 * Real.sqrt 2 - 140 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hsqroot : ((10 - 7 * Real.sqrt 2) / Real.sqrt (Real.sqrt 2)) ^ 2 =
      99 * Real.sqrt 2 - 140 := by
    rw [div_pow, Real.sq_sqrt sqrt_two_pos.le]
    have hs := (Real.sqrt_pos.2 sqrt_two_pos).ne'
    field_simp
    nlinarith [sqrt_two_sq]
  have hsqrt : Real.sqrt (99 * Real.sqrt 2 - 140) =
      (10 - 7 * Real.sqrt 2) / Real.sqrt (Real.sqrt 2) :=
    (Real.sqrt_eq_iff_eq_sq hX.le (div_nonneg hsub.le (Real.sqrt_nonneg _))).2 hsqroot.symm
  have ha3 : a ^ 3 = 2 * (10 - 7 * Real.sqrt 2) := by
    dsimp [a]
    have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc
        Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [sqrt_two_sq]
    ring_nf
    nlinarith [sqrt_two_sq, hs3]
  rw [c_eq_a_half, Real.sqrt_div hX.le, hsqrt]
  dsimp [A]
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs := (Real.sqrt_pos.2 sqrt_two_pos).ne'
  have ha := a_pos.ne'
  conv_lhs => rw [mul_assoc, show (a / 2) ^ 2 * a = a ^ 3 / 4 by ring]
  field_simp
  rw [ha3]

private theorem equivalent_rpow_neg_sub_one :
    (fun n : ℕ => ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hbase0 := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_sub_atTop_nat 1)
  have hbase : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) + 1) /
      ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hi := hbase0.inv₀ one_ne_zero
    simpa only [Function.comp_apply, one_div, div_eq_mul_inv, mul_inv_rev, inv_inv,
      mul_comm, inv_one] using hi
  have hpow := hbase.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hpow
  apply isEquivalent_of_tendsto_one
  apply hpow.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hn).symm
  change ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
    ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) / (n : ℝ) ^ (-(3 / 2 : ℝ))
  rw [hcast]
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1)
    (Nat.cast_nonneg _)]
  simp only [Real.rpow_neg (Nat.cast_nonneg _)]
  by_cases hm : n - 1 = 0
  · have hn1 : n = 1 := by omega
    subst n
    norm_num
  · have hmpos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hp : ((n - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hmpos _).ne'
    have hp' : (((n - 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hp, hp']
    have hxpos : 0 < (((n - 1 : ℕ) : ℝ) + 1) := by linarith
    rw [← Real.rpow_add hxpos]
    norm_num

/-- Corollary 1.6. -/
theorem main :
    (fun n : ℕ => (Fintype.card (PolygonDissection (n - 1)) : ℝ)) ~[atTop]
      fun n : ℕ => 1 / 4 * Real.sqrt ((99 * Real.sqrt 2 - 140) / Real.pi) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (3 + 2 * Real.sqrt 2) ^ n := by
  have hP := NoncrossingConfigurations.Proofs.Numbered.Lemma1_5.main
  change (fun n : ℕ => leafProb mu n) ~[atTop]
    (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (Real.pi * Real.sqrt 2))) at hP
  have hP' : (fun n : ℕ => leafProb mu n) ~[atTop]
      (fun n : ℕ => A * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    apply hP.congr_right
    filter_upwards with n
    dsimp [A]
    ring
  have hQ : (fun n : ℕ => leafProb mu n / (a ^ n * c ^ (n - 1))) ~[atTop]
      (fun n : ℕ => (A * (n : ℝ) ^ (-(3 / 2 : ℝ))) / (a ^ n * c ^ (n - 1))) := by
    have h := hP'.mul (IsEquivalent.refl (u := fun n : ℕ => (a ^ n * c ^ (n - 1))⁻¹))
    exact h
  have hQsub := hQ.comp_tendsto (tendsto_sub_atTop_nat 1)
  have hCard : (fun n : ℕ => (Fintype.card (PolygonDissection (n - 1)) : ℝ)) ~[atTop]
      (fun n : ℕ => (A * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
        (a ^ (n - 1) * c ^ ((n - 1) - 1))) := by
    apply hQsub.congr_left
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp only [Function.comp_apply]
    rw [leafProb_eq_card (n - 1) (by omega)]
    have ha := a_pos.ne'
    have hc' := c_pos.ne'
    field_simp
  have hreplace : (fun n : ℕ => (A * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
      (a ^ (n - 1) * c ^ ((n - 1) - 1))) ~[atTop]
      (fun n : ℕ => (A * (n : ℝ) ^ (-(3 / 2 : ℝ))) /
        (a ^ (n - 1) * c ^ ((n - 1) - 1))) := by
    have h := ((IsEquivalent.refl (u := fun _ : ℕ => A)).mul equivalent_rpow_neg_sub_one).mul
      (IsEquivalent.refl (u := fun n : ℕ => (a ^ (n - 1) * c ^ ((n - 1) - 1))⁻¹))
    exact h
  refine (hCard.trans hreplace).congr_right ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega]
  change (A * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) / (a ^ (k + 1) * c ^ k) = _
  rw [div_eq_mul_inv, weight_inverse]
  rw [show (3 + 2 * Real.sqrt 2) = R by rfl]
  rw [← final_constant]
  ring

end

end NoncrossingConfigurations.Proofs.Numbered.Corollary1_6
