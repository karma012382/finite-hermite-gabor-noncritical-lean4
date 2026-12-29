import BLTAudit.DischargeHA
import BLTAudit.GaussPhaseNearZero
import BLTAudit.VortexLatticeSum

/-!
# The phase of the finite Hermite window at fixed lattice offsets

All definitions (`groundC`, `zak`, `ph`, `gaussPhase`, `hermiteCand`, ...) are those of the CC0
library `BLTAudit` of J. Park (repository `balian-low-palomar`).  For odd `d = 2k+1` the Zak site

  `q = k + 1 - b`,  `r = k + a`   (mod `d`)

lies at lattice offset `(a - 1/2, b - 1/2)` from the zero of the Gaussian Zak transform.
`core_limit` combines Park's pointwise phase transfer (`pointwisePhaseHyp_uncond`) with the
expansion of the Gaussian phase at its zero (`gaussPhase_near_zero_neg_I`): at each fixed offset
the phase of `Z g_d` is `u * latV (a, b)` up to `C / d`, where `latV` is the lattice vortex
`z / |z|` and `u` is one unimodular constant for the whole array.
-/

noncomputable section

open Complex

namespace FHG

open BLT

/-- The lattice vortex `z / |z|` at `z = (a - 1/2) + i (b - 1/2)`, written with the odd integers
`2a - 1`, `2b - 1`. -/
def latV (a b : ℤ) : ℂ := ph (((2 * a - 1 : ℤ) : ℂ) + ((2 * b - 1 : ℤ) : ℂ) * I)

/-- First Zak coordinate of the offset `(a, b)`. -/
def siteQ (d : ℕ) (b : ℤ) : ℤ := ((d / 2 : ℕ) : ℤ) + 1 - b

/-- Second Zak coordinate of the offset `(a, b)`. -/
def siteR (d : ℕ) (a : ℤ) : ℤ := ((d / 2 : ℕ) : ℤ) + a

/-- The unit phase array of the finite Hermite window. -/
def hermW (d : ℕ) [NeZero d] (q r : ZMod d) : ℂ := ph (zak (groundC d) q r)

theorem odd_ne_zero (a b : ℤ) : (((2 * a - 1 : ℤ) : ℂ) + ((2 * b - 1 : ℤ) : ℂ) * I) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [add_re, mul_re, I_re, I_im, intCast_re, intCast_im, zero_re, mul_zero,
    sub_zero, add_zero, mul_one] at h1
  have h2 : (2 * a - 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

theorem norm_latV (a b : ℤ) : ‖latV a b‖ = 1 := norm_ph (odd_ne_zero a b)

theorem ph_pos_mul {t : ℝ} (ht : 0 < t) (w : ℂ) : ph ((t : ℂ) * w) = ph w := by
  rw [ph_mul, ph_ofReal_of_pos ht, one_mul]

theorem ph_neg (w : ℂ) : ph (-w) = -ph w := by
  unfold ph
  rw [norm_neg, neg_div]

/-- Residues of the offset coordinates. -/
theorem siteR_val {d : ℕ} [NeZero d] {a : ℤ} (h0 : 0 ≤ siteR d a) (h1 : siteR d a < d) :
    (((siteR d a : ℤ) : ZMod d).val : ℤ) = siteR d a := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 h1

theorem neg_siteQ_val {d : ℕ} [NeZero d] (hodd : Odd d) {b : ℤ} (h0 : 0 ≤ siteR d b)
    (h1 : siteR d b < d) : ((-((siteQ d b : ℤ) : ZMod d)).val : ℤ) = siteR d b := by
  have e : -((siteQ d b : ℤ) : ZMod d) = ((siteR d b : ℤ) : ZMod d) := by
    have h2 : siteR d b = -siteQ d b + (d : ℤ) := by
      obtain ⟨k, hk⟩ := hodd
      unfold siteR siteQ
      omega
    rw [h2]
    push_cast
    rw [ZMod.natCast_self, add_zero]
  rw [e]
  exact siteR_val h0 h1

/-- The grid point of an offset, relative to the zero `z₀`. -/
theorem gridPt_offset {d : ℕ} [NeZero d] (hodd : Odd d) {a b : ℤ} (ha0 : 0 ≤ siteR d a)
    (ha1 : siteR d a < d) (hb0 : 0 ≤ siteR d b) (hb1 : siteR d b < d) :
    gridPt ((siteQ d b : ℤ) : ZMod d) ((siteR d a : ℤ) : ZMod d) - zakZeroPt =
      ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) *
        (((2 * b - 1 : ℤ) : ℂ) - ((2 * a - 1 : ℤ) : ℂ) * I) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hq : ((-((siteQ d b : ℤ) : ZMod d)).val : ℂ) = ((siteR d b : ℤ) : ℂ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) (neg_siteQ_val hodd hb0 hb1)
  have hr : ((((siteR d a : ℤ) : ZMod d)).val : ℂ) = ((siteR d a : ℤ) : ℂ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) (siteR_val ha0 ha1)
  obtain ⟨k, hk⟩ := hodd
  have hk2 : d / 2 = k := by omega
  have hdk : (d : ℂ) = 2 * (k : ℂ) + 1 := by rw [hk]; push_cast; ring
  unfold gridPt zakZeroPt
  push_cast
  rw [hq, hr]
  unfold siteR
  rw [hk2]
  push_cast
  field_simp
  rw [hdk]
  ring

/-- **The core limit.**  At every fixed lattice offset the phase of the Zak transform of the
finite ground vector is the lattice vortex, up to one common unimodular factor and `C / d`. -/
theorem core_limit (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ q r : ZMod d, zak (groundC d) q r ≠ 0) ∧
      ∀ a b : ℤ, |a| ≤ n → |b| ≤ n →
        ‖hermW d ((siteQ d b : ℤ) : ZMod d) ((siteR d a : ℤ) : ZMod d) - u * latV a b‖ ≤
          C / d := by
  obtain ⟨K, D₁, hK⟩ := pointwisePhaseHyp_uncond
  obtain ⟨ρ, hρ, K₂, hK₂, hg⟩ := gaussPhase_near_zero_neg_I
  obtain ⟨Dn, hDn⟩ := nonvanish_uncond
  obtain ⟨D₃, hD₃⟩ := exists_nat_gt ((2 * n + 1) / ρ)
  refine ⟨2 * |K| + K₂ * (2 * n + 1), by positivity, max (max D₁ Dn) (max D₃ (2 * n + 3)),
    fun d _ hd hodd => ?_⟩
  have hd1 : D₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : Dn ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd3 : D₃ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd4 : 2 * n + 3 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  obtain ⟨u₀, hu₀, hW⟩ := hK d hd1 hodd
  refine ⟨-u₀, by rw [norm_neg, hu₀], hDn d hd2 hodd, fun a b ha hb => ?_⟩
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hrange : ∀ c : ℤ, |c| ≤ n → 0 ≤ siteR d c ∧ siteR d c < d := by
    intro c hc
    rw [abs_le] at hc
    unfold siteR
    omega
  obtain ⟨ha0, ha1⟩ := hrange a ha
  obtain ⟨hb0, hb1⟩ := hrange b hb
  set q : ZMod d := ((siteQ d b : ℤ) : ZMod d) with hqdef
  set r : ZMod d := ((siteR d a : ℤ) : ZMod d) with hrdef
  have hpt := gridPt_offset hodd ha0 ha1 hb0 hb1
  rw [← hqdef, ← hrdef] at hpt
  have hlow : 1 / (2 * (d : ℝ)) ≤ ‖gridPt q r - zakZeroPt‖ := one_div_two_mul_le_norm_gridPt hodd q r
  have hpos : 0 < ‖gridPt q r - zakZeroPt‖ := lt_of_lt_of_le (by positivity) hlow
  -- upper bound of the distance to the zero
  have hup : ‖gridPt q r - zakZeroPt‖ ≤ (2 * n + 1) / d := by
    rw [hpt, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have h1 : ‖((2 * b - 1 : ℤ) : ℂ)‖ ≤ 2 * n + 1 := by
      rw [Complex.norm_intCast]
      have : |2 * b - 1| ≤ 2 * n + 1 := by rw [abs_le] at hb ⊢; omega
      exact_mod_cast this
    have h2 : ‖((2 * a - 1 : ℤ) : ℂ) * I‖ ≤ 2 * n + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
      have : |2 * a - 1| ≤ 2 * n + 1 := by rw [abs_le] at ha ⊢; omega
      exact_mod_cast this
    have h3 := norm_sub_le (((2 * b - 1 : ℤ) : ℂ)) (((2 * a - 1 : ℤ) : ℂ) * I)
    calc 1 / (2 * (d : ℝ)) * ‖((2 * b - 1 : ℤ) : ℂ) - ((2 * a - 1 : ℤ) : ℂ) * I‖
        ≤ 1 / (2 * (d : ℝ)) * (2 * (2 * n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (2 * n + 1) / d := by field_simp
  have hlt : ‖gridPt q r - zakZeroPt‖ < ρ := by
    refine lt_of_le_of_lt hup ?_
    rw [div_lt_iff₀ hdpos]
    have h5 : (D₃ : ℝ) ≤ d := by exact_mod_cast hd3
    have h6 : (2 * (n : ℝ) + 1) / ρ < d := lt_of_lt_of_le hD₃ h5
    rw [div_lt_iff₀ hρ] at h6
    linarith
  -- the Gaussian phase at the grid point
  have hG : ‖gaussPhase d q r - -I * ph (gridPt q r - zakZeroPt)‖ ≤
      K₂ * ‖gridPt q r - zakZeroPt‖ := by
    have h := hg ((r.val : ℝ) / d) (((-q).val : ℝ) / d) hpos hlt
    exact h
  have hphase : -I * ph (gridPt q r - zakZeroPt) = -latV a b := by
    rw [hpt, ph_pos_mul (by positivity)]
    unfold latV
    rw [← ph_neg]
    nth_rewrite 1 [← ph_neg_I]
    rw [← ph_mul]
    congr 1
    linear_combination (((2 * a - 1 : ℤ) : ℂ)) * I_mul_I
  rw [hphase] at hG
  have hW' : ‖hermW d q r - u₀ * gaussPhase d q r‖ ≤ 2 * |K| / d := by
    refine (hW q r).trans ?_
    calc K * (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖
        ≤ |K| * (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * (1 / (d : ℝ)) ^ 2 / (1 / (2 * (d : ℝ))) := by
          gcongr
      _ = 2 * |K| / d := by field_simp
  have key : hermW d q r - -u₀ * latV a b =
      (hermW d q r - u₀ * gaussPhase d q r) + u₀ * (gaussPhase d q r - -latV a b) := by ring
  rw [key]
  calc ‖(hermW d q r - u₀ * gaussPhase d q r) + u₀ * (gaussPhase d q r - -latV a b)‖
      ≤ ‖hermW d q r - u₀ * gaussPhase d q r‖ + ‖u₀ * (gaussPhase d q r - -latV a b)‖ :=
        norm_add_le _ _
    _ ≤ 2 * |K| / d + K₂ * ((2 * n + 1) / d) := by
        rw [norm_mul, hu₀, one_mul]
        exact add_le_add hW' (hG.trans (mul_le_mul_of_nonneg_left hup hK₂))
    _ = (2 * |K| + K₂ * (2 * n + 1)) / d := by ring

end FHG
