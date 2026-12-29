import FiniteHermiteGabor.PatchData

/-!
# The kernel evaluation of the patch gain

One closed comparison of natural numbers, evaluated by the Lean kernel (`decide +kernel`; no
compiled evaluation is trusted), gives `patchGain 192 v ≥ 0.06291980672475` for the patch `v` of
`PatchData.lean`.
-/

namespace FHG

open Finset

set_option maxRecDepth 100000 in
theorem patch_numbers :
    Nat.ble (62919806724750 * scl + 16000000000000000 * sumN (uppRow 192 tab) 192)
      (16000000000000000 * sumN (lowRow 192 tab) 192) = true := by
  decide +kernel

/-- The patch on the box `1 - 192 ≤ a, b ≤ 192`. -/
noncomputable def patch (a b : ℤ) : ℂ := patchV 192 tab a b

theorem norm_patch (a b : ℤ) : ‖patch a b‖ = 1 := (patchV_sym 192 tab).unit a b

theorem patchGain_patch_eq :
    patchGain 192 patch = 16 * ∑ i ∈ range 192, rowGain latV (patchV 192 tab) i := by
  have e : ext 192 patch = patchV 192 tab := by
    funext a b
    unfold ext patch
    split
    · rfl
    · exact (patchV_out 192 tab a b ‹_›).symm
  unfold patchGain
  rw [e]
  exact sum_edge_eq_octant (patchV_sym 192 tab) latV_sym (patchV_out 192 tab)

/-- **The patch gains more than `0.06291980672475`.** -/
theorem patchGain_patch : 0.06291980672475 ≤ patchGain 192 patch := by
  rw [patchGain_patch_eq]
  have h := Nat.le_of_ble_eq_true patch_numbers
  have h1 : ((62919806724750 : ℕ) : ℝ) * scl +
      ((16000000000000000 : ℕ) : ℝ) * ((sumN (uppRow 192 tab) 192 : ℕ) : ℝ) ≤
      ((16000000000000000 : ℕ) : ℝ) * ((sumN (lowRow 192 tab) 192 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
    exact Nat.cast_le.mpr h
  rw [sumN_cast, sumN_cast, Nat.cast_ofNat, Nat.cast_ofNat] at h1
  have h2 : ∑ i ∈ range 192, (lowRow 192 tab i : ℝ) - ∑ i ∈ range 192, (uppRow 192 tab i : ℝ) ≤
      scl * ∑ i ∈ range 192, rowGain latV (patchV 192 tab) i := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun i _ => rowGain_ge 192 tab i
  have hs : (0 : ℝ) < scl := Nat.cast_pos.mpr (by unfold scl; norm_num)
  have h3 : (62919806724750 : ℝ) * scl ≤
      (16000000000000000 * ∑ i ∈ range 192, rowGain latV (patchV 192 tab) i) * scl := by linarith
  have h4 := le_of_mul_le_mul_right h3 hs
  norm_num
  linarith

end FHG
