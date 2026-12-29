import FiniteHermiteGabor.Noncritical
import FiniteHermiteGabor.PatchCheck

/-!
# The finite Hermite window is not a minimiser for large odd `d`

Notation of the paper arXiv:2612.12331, as formalised in the library `BLTAudit`:
`N = d^2`, `energy f` is the difference energy `E_N(f)`, `scaledEnergy f = d^2 E_N(f)` is `A_d(f)`,
`Admissible f` says that the `d^2` time-frequency shifts of `f` by multiples of `d` are orthonormal,
`groundC d` is the finite Hermite function `g_{0,d}` (the positive unit ground state of `G_N`),
`hermiteCand d` is the window `f_d` whose finite Zak transform has the phases of that of
`g_{0,d}`, and `aMin d` is the infimum `a_d` of `A_d` over admissible windows.

Conjecture V.2 of Lammers and Stampe, in the form quoted in arXiv:2612.12331, p. 2, has two clauses
for odd `d`: the finite Zak transform of `g_{0,d}` has no zero, and `f_d` minimises `E_N` among
admissible windows.

* `hermiteCand_not_critical` (in `Noncritical`): for all sufficiently large odd `d`, `f_d` is not
  a critical point of the energy.
* `gap_eventually`: for all sufficiently large odd `d`, `a_d + 0.0629198067247 ≤ A_d(f_d)`.
* `liminf_gap`: the same statement as a lower limit.
* `minimality_clause_false`: the second clause, for all odd `d`, is false.
* `minimality_clause_one`: it is true for `d = 1`.
* `nonvanishing_clause_eventually`: the first clause holds for all sufficiently large odd `d`; this
  is a theorem of the library `BLTAudit`, restated here for comparison.
-/

noncomputable section

namespace FHG

open BLT Filter

/-- **The gap.**  For all sufficiently large odd `d` the energy of the finite Hermite window
exceeds the minimum by at least `0.0629198067247`. -/
theorem gap_eventually : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    aMin d + 0.0629198067247 ≤ scaledEnergy (hermiteCand d) := by
  obtain ⟨C, hC, D, h⟩ := gap_ge_patchGain 192 patch fun a b _ => norm_patch a b
  obtain ⟨M, hM⟩ := exists_nat_ge (C * 100000000000000)
  refine ⟨max (max D M) 1, fun d _ hd hodd => ?_⟩
  have hdD : D ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hdM : M ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd))
  have hsmall : C / d ≤ 1 / 100000000000000 := by
    rw [div_le_iff₀ hdpos]
    have : (M : ℝ) ≤ d := Nat.cast_le.mpr hdM
    linarith
  have h1 := h d hdD hodd
  have h2 := patchGain_patch
  norm_num at h2 hsmall ⊢
  linarith

/-- The gap as a lower limit along the odd integers, in the extended real line. -/
theorem liminf_gap : ((0.0629198067247 : ℝ) : EReal) ≤
    liminf (fun k : ℕ => ((scaledEnergy (hermiteCand (2 * k + 1)) - aMin (2 * k + 1) : ℝ) : EReal))
      atTop := by
  obtain ⟨D, h⟩ := gap_eventually
  refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨D, fun k hk => ?_⟩)
  have := h (2 * k + 1) (by omega) ⟨k, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- For all sufficiently large odd `d` some admissible window has smaller energy `E_N` than the
finite Hermite window. -/
theorem exists_better_window : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    ∃ f : ZMod (d * d) → ℂ, Admissible f ∧ energy f < energy (hermiteCand d) := by
  obtain ⟨D, h⟩ := hermiteCand_not_isLocalMinOn
  refine ⟨max D 1, fun d _ hd hodd => ?_⟩
  by_contra hcon
  push Not at hcon
  refine h d ((le_max_left _ _).trans hd) hodd (Filter.eventually_inf_principal.mpr
    (Filter.Eventually.of_forall fun f hf => ?_))
  unfold scaledEnergy
  exact mul_le_mul_of_nonneg_left (hcon f hf) (by positivity)

/-- **The minimality clause of the finite Balian-Low conjecture of Lammers and Stampe is false**
in the form quoted in arXiv:2612.12331, p. 2: it is not true that for every odd `d` the window
`f_d` minimises `E_N` among admissible windows. -/
theorem minimality_clause_false : ¬ ∀ (d : ℕ) [NeZero d], Odd d →
    ∀ f : ZMod (d * d) → ℂ, Admissible f → energy (hermiteCand d) ≤ energy f := by
  intro hall
  obtain ⟨D, h⟩ := exists_better_window
  obtain ⟨f, hf, hlt⟩ := h (2 * D + 1) (by omega) ⟨D, rfl⟩
  exact absurd (hall (2 * D + 1) ⟨D, rfl⟩ f hf) (not_le.mpr hlt)

/-- For `d = 1` every window has energy `0`, so `f_1` is a minimiser. -/
theorem minimality_clause_one (f : ZMod (1 * 1) → ℂ) :
    energy (hermiteCand 1) ≤ energy f := by
  have h : ∀ g : ZMod (1 * 1) → ℂ, energy g = 0 := by
    intro g
    have h1 : ∀ (u : ZMod (1 * 1) → ℂ) (j : ZMod (1 * 1)), diffOp u j = 0 := by
      intro u j
      unfold diffOp
      rw [show j + 1 = j from @Subsingleton.elim (ZMod 1) _ _ _, sub_self]
    unfold energy
    simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
  rw [h, h]

/-- The nonvanishing clause holds for all sufficiently large odd `d` (theorem of `BLTAudit`). -/
theorem nonvanishing_clause_eventually : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    ∀ q r : ZMod d, zak (groundC d) q r ≠ 0 := nonvanish_uncond

end FHG
