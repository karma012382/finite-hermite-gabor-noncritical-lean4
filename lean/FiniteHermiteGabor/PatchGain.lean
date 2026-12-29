import FiniteHermiteGabor.Window
import BLTAudit.SitePerturbation

/-!
# A finite patch gains a fixed amount of energy

Let `v` be any array of unit complex numbers on the finite box `1 - n ≤ a, b ≤ n` of lattice
offsets.  Replacing the phase of the finite Hermite window by `u * v` on that box gives an
admissible window whose energy `A_d = d^2 E_N` is lower by at least `patchGain n v - C / d`, where

  `patchGain n v = ∑ (|V_j - V_i|² - |v_j - v_i|²)`

is a sum over finitely many lattice edges, `V` is the lattice vortex `latV`, and `v` is continued
by `V` outside the box (`patch_gain`).  Consequently `A_d(f_d) - a_d ≥ patchGain n v - C / d`
(`gap_ge_patchGain`).
-/

noncomputable section

open Complex Finset

namespace FHG

open BLT

/-- The box `1 - n ≤ a, b ≤ n`: the offsets with `|2a - 1|, |2b - 1| ≤ 2n - 1`. -/
def InBox (n : ℕ) (a b : ℤ) : Prop := 1 - (n : ℤ) ≤ a ∧ a ≤ n ∧ 1 - (n : ℤ) ≤ b ∧ b ≤ n

instance (n : ℕ) (a b : ℤ) : Decidable (InBox n a b) := by unfold InBox; infer_instance

/-- `v` on the box, the lattice vortex outside. -/
def ext (n : ℕ) (v : ℤ → ℤ → ℂ) (a b : ℤ) : ℂ := if InBox n a b then v a b else latV a b

/-- The energy gained on the lattice edges that touch the box. -/
def patchGain (n : ℕ) (v : ℤ → ℤ → ℂ) : ℝ :=
  ∑ p ∈ win (n + 1), (edgeTerm latV p.1 p.2 - edgeTerm (ext n v) p.1 p.2)

theorem norm_ext {n : ℕ} {v : ℤ → ℤ → ℂ} (hv : ∀ a b, InBox n a b → ‖v a b‖ = 1) (a b : ℤ) :
    ‖ext n v a b‖ = 1 := by
  unfold ext
  split
  · exact hv a b ‹_›
  · exact norm_latV a b

/-- The array `W` with its entries on the box replaced by `u * v`. -/
def patched (d n : ℕ) (u : ℂ) (v : ℤ → ℤ → ℂ) (W : ZMod d → ZMod d → ℂ) (q r : ZMod d) : ℂ :=
  if InBox n ((r.val : ℤ) - ((d / 2 : ℕ) : ℤ)) (((d / 2 : ℕ) : ℤ) + 1 - (q.val : ℤ)) then
    u * v ((r.val : ℤ) - ((d / 2 : ℕ) : ℤ)) (((d / 2 : ℕ) : ℤ) + 1 - (q.val : ℤ))
  else W q r

theorem norm_patched {d n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {v : ℤ → ℤ → ℂ}
    (hv : ∀ a b, InBox n a b → ‖v a b‖ = 1) {W : ZMod d → ZMod d → ℂ} (hW : ∀ q r, ‖W q r‖ = 1)
    (q r : ZMod d) : ‖patched d n u v W q r‖ = 1 := by
  unfold patched
  split
  · rw [norm_mul, hu, one_mul]
    exact hv _ _ ‹_›
  · exact hW q r

theorem siteQ_val {d : ℕ} [NeZero d] {b : ℤ} (h0 : 0 ≤ siteQ d b) (h1 : siteQ d b < d) :
    (((siteQ d b : ℤ) : ZMod d).val : ℤ) = siteQ d b := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 h1

/-- The patched array at an offset of the window. -/
theorem atOff_patched {d N n : ℕ} [NeZero d] (hd : 2 * N + 3 ≤ d) (u : ℂ) (v : ℤ → ℤ → ℂ)
    (W : ZMod d → ZMod d → ℂ) {a b : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N) :
    atOff (patched d n u v W) a b = if InBox n a b then u * v a b else atOff W a b := by
  have h1 := (site_range hd ha).1
  have h2 := (site_range hd hb).2
  have e1 : ((((siteR d a : ℤ) : ZMod d)).val : ℤ) - ((d / 2 : ℕ) : ℤ) = a := by
    rw [siteR_val h1.1 h1.2]; unfold siteR; ring
  have e2 : ((d / 2 : ℕ) : ℤ) + 1 - ((((siteQ d b : ℤ) : ZMod d)).val : ℤ) = b := by
    rw [siteQ_val h2.1 h2.2]; unfold siteQ; ring
  unfold atOff patched
  rw [e1, e2]

/-- Off the window the site terms of the patched array and of the array agree. -/
theorem siteTerm_patched_eq {d n : ℕ} [NeZero d] (hd : 2 * n + 7 ≤ d) (u : ℂ) (v : ℤ → ℤ → ℂ)
    (W : ZMod d → ZMod d → ℂ) {q r : ℕ} (hq : q < d) (hr : r < d)
    (hoff : ∀ p ∈ win (n + 1), ¬((q : ℤ) = siteQ d p.2 ∧ (r : ℤ) = siteR d p.1)) :
    siteTerm d (zakExt d (patched d n u v W)) q r = siteTerm d (zakExt d W) q r := by
  have key : ∀ q' r' : ℤ, (q' = q ∨ q' = q + 1) → (r' = r ∨ r' = r + 1) →
      zakExt d (patched d n u v W) (q', r') = zakExt d W (q', r') := by
    intro q' r' hq' hr'
    refine zakExt_eq_of_eq q' r' ?_
    unfold patched
    rw [ite_eq_right]
    rw [ZMod.val_intCast, ZMod.val_intCast]
    intro hbox
    have hqm : q' % (d : ℤ) = q' ∨ (q' = d ∧ q' % (d : ℤ) = 0) := by
      rcases lt_or_ge q' (d : ℤ) with h | h
      · left; exact Int.emod_eq_of_lt (by omega) h
      · right
        have : q' = d := by omega
        exact ⟨this, by rw [this]; exact Int.emod_self⟩
    have hrm : r' % (d : ℤ) = r' ∨ (r' = d ∧ r' % (d : ℤ) = 0) := by
      rcases lt_or_ge r' (d : ℤ) with h | h
      · left; exact Int.emod_eq_of_lt (by omega) h
      · right
        have : r' = d := by omega
        exact ⟨this, by rw [this]; exact Int.emod_self⟩
    unfold InBox at hbox
    refine hoff ((r : ℤ) - ((d / 2 : ℕ) : ℤ), ((d / 2 : ℕ) : ℤ) + 1 - (q : ℤ)) ?_ ?_
    · rw [mem_win, abs_le, abs_le]
      push_cast
      omega
    · unfold siteQ siteR
      constructor <;> simp only <;> ring
  unfold siteTerm
  rw [key _ _ (Or.inl rfl) (Or.inr rfl), key _ _ (Or.inl rfl) (Or.inl rfl),
    key _ _ (Or.inr rfl) (Or.inl rfl)]

/-- The phase array of the finite Hermite window has unit modulus once `Z g_d` has no zero. -/
theorem norm_hermW {d : ℕ} [NeZero d] (h : ∀ q r : ZMod d, zak (groundC d) q r ≠ 0) (q r : ZMod d) :
    ‖hermW d q r‖ = 1 := norm_ph (h q r)

/-- **The patch theorem.**  Every finite unit patch `v` lowers the energy `A_d` of the finite
Hermite window by at least `patchGain n v - C / d`, for all large odd `d`. -/
theorem patch_gain (n : ℕ) (v : ℤ → ℤ → ℂ) (hv : ∀ a b, InBox n a b → ‖v a b‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      Admissible (hermiteCand d) ∧ ∃ f : ZMod (d * d) → ℂ, Admissible f ∧
        patchGain n v - C / d ≤ scaledEnergy (hermiteCand d) - scaledEnergy f := by
  obtain ⟨C, hC, D, h⟩ := core_limit (n + 2)
  refine ⟨((win (n + 1)).card : ℝ) * (2 * (16 * C + 8 * Real.pi)), by positivity,
    max D (2 * n + 7), fun d _ hd hodd => ?_⟩
  have hd1 : D ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : 2 * n + 7 ≤ d := le_trans (le_max_right _ _) hd
  obtain ⟨u, hu, hne, hW⟩ := h d hd1 hodd
  refine ⟨hermiteCand_admissible hne,
    zakInv (fun q r => (d : ℂ)⁻¹ * patched d n u v (hermW d) q r),
    zakInv_admissible _ (norm_patched hu hv (norm_hermW hne)), ?_⟩
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [scaledEnergy_zakInv, hermiteCand_scaledEnergy_eq]
  change _ ≤ zakEnergy d (zakExt d (hermW d)) - _
  rw [zakEnergy_eq_siteTerm, zakEnergy_eq_siteTerm, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [window_sum (N := n + 1) (by omega) (fun q r : ℤ => siteTerm d (zakExt d (hermW d)) q r -
    siteTerm d (zakExt d (patched d n u v (hermW d))) q r)
    (fun q r hq hr hoff => by rw [siteTerm_patched_eq hd2 u v _ hq hr hoff, sub_self])]
  have hW1 : ∀ a b : ℤ, |a| ≤ ((n + 1 + 1 : ℕ) : ℤ) → |b| ≤ ((n + 1 + 1 : ℕ) : ℤ) →
      ‖atOff (hermW d) a b - u * latV a b‖ ≤ C / d := fun a b ha hb => hW a b ha hb
  have hW2 : ∀ a b : ℤ, |a| ≤ ((n + 1 + 1 : ℕ) : ℤ) → |b| ≤ ((n + 1 + 1 : ℕ) : ℤ) →
      ‖atOff (patched d n u v (hermW d)) a b - u * ext n v a b‖ ≤ C / d := by
    intro a b ha hb
    rw [atOff_patched (N := n + 1 + 1) (by omega) u v _ ha hb]
    unfold ext
    split
    · rw [sub_self, norm_zero]
      positivity
    · exact hW1 a b ha hb
  have hterm : ∀ p ∈ win (n + 1),
      edgeTerm latV p.1 p.2 - edgeTerm (ext n v) p.1 p.2 - 2 * (16 * C + 8 * Real.pi) / d ≤
        siteTerm d (zakExt d (hermW d)) (siteQ d p.2) (siteR d p.1) -
          siteTerm d (zakExt d (patched d n u v (hermW d))) (siteQ d p.2) (siteR d p.1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_win.mp hp
    have c1 := site_term_close (N := n + 1) (by omega) (norm_hermW hne) norm_latV hu hW1 h1 h2
    have c2 := site_term_close (N := n + 1) (by omega) (norm_patched hu hv (norm_hermW hne))
      (norm_ext hv) hu hW2 h1 h2
    rw [abs_le] at c1 c2
    have e : 2 * (16 * C + 8 * Real.pi) / d =
        (16 * C + 8 * Real.pi) / d + (16 * C + 8 * Real.pi) / d := by ring
    rw [e]
    linarith [c1.1, c2.2]
  refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold patchGain
  ring

/-- **The gap.**  `A_d(f_d) - a_d ≥ patchGain n v - C / d` for all large odd `d`. -/
theorem gap_ge_patchGain (n : ℕ) (v : ℤ → ℤ → ℂ) (hv : ∀ a b, InBox n a b → ‖v a b‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      patchGain n v - C / d ≤ scaledEnergy (hermiteCand d) - aMin d := by
  obtain ⟨C, hC, D, h⟩ := patch_gain n v hv
  refine ⟨C, hC, D, fun d _ hd hodd => ?_⟩
  obtain ⟨-, f, hf, hfe⟩ := h d hd hodd
  linarith [aMin_le d f hf]

end FHG
