import FiniteHermiteGabor.PatchGain

/-!
# The first variation at the finite Hermite window does not vanish

For large odd `d` we rotate the phase of one Zak entry, the one at lattice offset
`(3/2, 1/2)` from the centre.  The resulting curve `turn d t` of windows consists of admissible
windows, starts at `f_d`, and its energy `A_d = d^2 E_N` has derivative at most `-1/3` at `t = 0`
(`exists_descent_curve`).  The limit of the derivative is `-2 τ`, with
`τ = 2/√5 - 1/√65 - 3/5 > 1/6`.  In particular `f_d` is not a local minimum of `E_N` on the set of
admissible windows (`hermiteCand_not_isLocalMinOn`).
-/

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace FHG

open BLT

/-- The indicator of the lattice offset `(a, b) = (2, 1)`, that is of the point `(3/2, 1/2)`. -/
def spot (a b : ℤ) : ℝ := if a = 2 ∧ b = 1 then 1 else 0

/-- The same indicator on the Zak square. -/
def spotZ (d : ℕ) (q r : ZMod d) : ℝ :=
  spot ((r.val : ℤ) - ((d / 2 : ℕ) : ℤ)) (((d / 2 : ℕ) : ℤ) + 1 - (q.val : ℤ))

/-- The phase array of `f_d` with the entry at offset `(3/2, 1/2)` turned by the angle `t`. -/
def turnW (d : ℕ) [NeZero d] (t : ℝ) (q r : ZMod d) : ℂ :=
  exp (((t * spotZ d q r : ℝ) : ℂ) * I) * hermW d q r

/-- The curve of windows with these phase arrays. -/
def turn (d : ℕ) [NeZero d] (t : ℝ) : ZMod (d * d) → ℂ :=
  zakInv fun q r => (d : ℂ)⁻¹ * turnW d t q r

theorem turn_zero (d : ℕ) [NeZero d] : turn d 0 = hermiteCand d := by
  unfold turn turnW hermiteCand
  congr 1
  funext q r
  rw [zero_mul, ofReal_zero, zero_mul, exp_zero, one_mul]
  rfl

theorem turn_admissible {d : ℕ} [NeZero d] (h : ∀ q r : ZMod d, zak (groundC d) q r ≠ 0) (t : ℝ) :
    Admissible (turn d t) :=
  zakInv_admissible (turnW d t) fun q r => by
    unfold turnW
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_hermW h]

theorem contDiff_turn (d : ℕ) [NeZero d] : ContDiff ℝ ⊤ (turn d) := by
  refine contDiff_pi.mpr fun j => ?_
  unfold turn zakInv turnW
  refine contDiff_const.mul (ContDiff.sum fun x _ => contDiff_const.mul
    (contDiff_const.mul (ContDiff.mul ?_ contDiff_const)))
  exact ((ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const).cexp

theorem hasDerivAt_sq_dist (x y : ℂ) (α β : ℝ) :
    HasDerivAt (fun t : ℝ => ‖exp (((t * α : ℝ) : ℂ) * I) * x - exp (((t * β : ℝ) : ℂ) * I) * y‖ ^ 2)
      (2 * (α - β) * (x * conj y).im) 0 := by
  have e : (fun t : ℝ => ‖exp (((t * α : ℝ) : ℂ) * I) * x - exp (((t * β : ℝ) : ℂ) * I) * y‖ ^ 2) =
      fun t : ℝ => ‖x‖ ^ 2 + ‖y‖ ^ 2 -
        2 * (Real.cos (t * (α - β)) * (x * conj y).re -
          Real.sin (t * (α - β)) * (x * conj y).im) := by
    funext t
    have h1 : exp (((t * α : ℝ) : ℂ) * I) * x - exp (((t * β : ℝ) : ℂ) * I) * y =
        exp (((t * β : ℝ) : ℂ) * I) * (exp (((t * (α - β) : ℝ) : ℂ) * I) * x - y) := by
      rw [mul_sub, ← mul_assoc, ← exp_add]
      congr 3
      push_cast
      ring
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
      I_re, I_im, conj_re, conj_im]
    have h2 := Real.sin_sq_add_cos_sq (t * (α - β))
    linear_combination (x.re ^ 2 + x.im ^ 2) * h2
  rw [e]
  have h3 : HasDerivAt (fun t : ℝ => t * (α - β)) (α - β) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (α - β)
  have hc := (Real.hasDerivAt_cos ((0 : ℝ) * (α - β))).comp (0 : ℝ) h3
  have hs := (Real.hasDerivAt_sin ((0 : ℝ) * (α - β))).comp (0 : ℝ) h3
  have h4 := (((hc.mul_const (x * conj y).re).sub (hs.mul_const (x * conj y).im)).const_mul
    (2 : ℝ)).const_sub (‖x‖ ^ 2 + ‖y‖ ^ 2)
  refine h4.congr_deriv ?_
  simp only [zero_mul, Real.sin_zero, Real.cos_zero]
  ring

/-- Derivative of the two edge terms at a site along the turned arrays. -/
def siteDeriv (d : ℕ) (ζ : ℤ × ℤ → ℂ) (χ : ℤ × ℤ → ℝ) (q r : ℤ) : ℝ :=
  2 * (χ (q, r + 1) - χ (q, r)) * (ζ (q, r + 1) * conj (ζ (q, r))).im +
    2 * (χ (q + 1, r) - χ (q, r)) * (mag d r * ζ (q + 1, r) * conj (ζ (q, r))).im

theorem zakExt_turnW (d : ℕ) [NeZero d] (t : ℝ) (p : ℤ × ℤ) :
    zakExt d (turnW d t) p =
      exp (((t * spotZ d (p.1 : ZMod d) (p.2 : ZMod d) : ℝ) : ℂ) * I) * zakExt d (hermW d) p := by
  unfold zakExt turnW
  ring

/-- The energy along the curve is differentiable at `0`. -/
theorem hasDerivAt_energy_turn (d : ℕ) [NeZero d] :
    HasDerivAt (fun t : ℝ => scaledEnergy (turn d t))
      (∑ q ∈ range d, ∑ r ∈ range d, siteDeriv d (zakExt d (hermW d))
        (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d)) q r) 0 := by
  have e : (fun t : ℝ => scaledEnergy (turn d t)) =
      fun t : ℝ => ∑ q ∈ range d, ∑ r ∈ range d, siteTerm d (zakExt d (turnW d t)) q r := by
    funext t
    unfold turn
    rw [scaledEnergy_zakInv, zakEnergy_eq_siteTerm]
  rw [e]
  refine HasDerivAt.fun_sum fun q _ => HasDerivAt.fun_sum fun r _ => ?_
  unfold siteTerm siteDeriv
  simp only [zakExt_turnW]
  refine HasDerivAt.add (hasDerivAt_sq_dist _ _ _ _) ?_
  have h := hasDerivAt_sq_dist (mag d r * zakExt d (hermW d) (q + 1, r)) (zakExt d (hermW d) (q, r))
    (spotZ d ((q + 1 : ℤ) : ZMod d) ((r : ℤ) : ZMod d))
    (spotZ d ((q : ℤ) : ZMod d) ((r : ℤ) : ZMod d))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg (fun z : ℂ => ‖z - exp (((t * spotZ d ((q : ℤ) : ZMod d) ((r : ℤ) : ZMod d) : ℝ) : ℂ) * I) *
    zakExt d (hermW d) (q, r)‖ ^ 2) (mul_left_comm _ _ _)

/-! ### The limit of the derivative -/

/-- The derivative terms at a lattice offset in the limit `d → ∞`. -/
def limDeriv (a b : ℤ) : ℝ :=
  2 * (spot (a + 1) b - spot a b) * (latV (a + 1) b * conj (latV a b)).im +
    2 * (spot a (b - 1) - spot a b) * (latV a (b - 1) * conj (latV a b)).im

theorem im_close {x y X Y u : ℂ} {δ ε : ℝ} (hx : ‖x‖ = 1) (hY : ‖Y‖ = 1) (hu : ‖u‖ = 1)
    (h1 : ‖x - u * X‖ ≤ δ) (h2 : ‖y - u * Y‖ ≤ ε) :
    |(x * conj y).im - (X * conj Y).im| ≤ δ + ε := by
  have huu : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; norm_num
  have e : (x * conj y).im - (X * conj Y).im =
      ((x - u * X) * conj (u * Y) + x * conj (y - u * Y)).im := by
    rw [← sub_im]
    congr 1
    simp only [map_sub, map_mul]
    linear_combination (X * conj Y) * huu
  rw [e]
  refine (abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, norm_conj, norm_conj, norm_mul, hu, hY, hx, one_mul, mul_one, one_mul]
  exact add_le_add h1 h2

theorem spot_sub_le (a b a' b' : ℤ) : |2 * (spot a b - spot a' b')| ≤ 2 := by
  unfold spot
  split <;> split <;> norm_num

theorem spotZ_off {d N : ℕ} [NeZero d] (hd : 2 * N + 3 ≤ d) {a b : ℤ} (ha : |a| ≤ N)
    (hb : |b| ≤ N) :
    spotZ d ((siteQ d b : ℤ) : ZMod d) ((siteR d a : ℤ) : ZMod d) = spot a b := by
  have h1 := (site_range hd ha).1
  have h2 := (site_range hd hb).2
  unfold spotZ
  rw [siteR_val h1.1 h1.2, siteQ_val h2.1 h2.2]
  congr 1
  · unfold siteR; ring
  · unfold siteQ; ring

/-- Off the window all derivative terms vanish. -/
theorem siteDeriv_off {d : ℕ} [NeZero d] (hd : 11 ≤ d) (ζ : ℤ × ℤ → ℂ) {q r : ℕ} (hq : q < d)
    (hr : r < d) (hoff : ∀ p ∈ win 3, ¬((q : ℤ) = siteQ d p.2 ∧ (r : ℤ) = siteR d p.1)) :
    siteDeriv d ζ (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d)) q r = 0 := by
  have key : ∀ q' r' : ℤ, (q' = q ∨ q' = q + 1) → (r' = r ∨ r' = r + 1) →
      spotZ d (q' : ZMod d) (r' : ZMod d) = 0 := by
    intro q' r' hq' hr'
    unfold spotZ spot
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
    refine hoff ((r : ℤ) - ((d / 2 : ℕ) : ℤ), ((d / 2 : ℕ) : ℤ) + 1 - (q : ℤ)) ?_ ?_
    · rw [mem_win, abs_le, abs_le]
      push_cast
      omega
    · unfold siteQ siteR
      constructor <;> simp only <;> ring
  unfold siteDeriv
  simp only
  rw [key _ _ (Or.inl rfl) (Or.inr rfl), key _ _ (Or.inl rfl) (Or.inl rfl),
    key _ _ (Or.inr rfl) (Or.inl rfl)]
  ring

/-- At a window offset the derivative term is close to its limit. -/
theorem siteDeriv_close {d : ℕ} [NeZero d] (hd : 11 ≤ d) (hne : ∀ q r, ‖hermW d q r‖ = 1)
    {u : ℂ} (hu : ‖u‖ = 1) {C : ℝ}
    (h : ∀ a b : ℤ, |a| ≤ ((4 : ℕ) : ℤ) → |b| ≤ ((4 : ℕ) : ℤ) →
      ‖atOff (hermW d) a b - u * latV a b‖ ≤ C / d) {a b : ℤ} (ha : |a| ≤ (3 : ℕ))
    (hb : |b| ≤ (3 : ℕ)) :
    |siteDeriv d (zakExt d (hermW d)) (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d))
        (siteQ d b) (siteR d a) - limDeriv a b| ≤ (8 * C + 4 * Real.pi) / d := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have ha' : |a + 1| ≤ ((4 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast at *; omega
  have ha0 : |a| ≤ ((4 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast at *; omega
  have hb' : |b - 1| ≤ ((4 : ℕ) : ℤ) := by rw [abs_le] at hb ⊢; push_cast at *; omega
  have hb0 : |b| ≤ ((4 : ℕ) : ℤ) := by rw [abs_le] at hb ⊢; push_cast at *; omega
  have hr := (site_range (N := 4) (by omega) ha0).1
  have hr' := (site_range (N := 4) (by omega) ha').1
  have hm : ‖mag d (siteR d a) - 1‖ ≤ 2 * Real.pi / d := by
    have h1 : (siteR d a).toNat < d := by omega
    have h2 := norm_mag_sub_one_le (d := d) h1
    rw [Int.toNat_of_nonneg hr.1] at h2
    calc _ ≤ 2 * Real.pi * (1 / (d : ℝ)) := h2
      _ = 2 * Real.pi / d := by ring
  have hmn : ‖mag d (siteR d a)‖ = 1 := norm_mag d _
  have hXn : ∀ a b, ‖atOff (hermW d) a b‖ = 1 := fun a b => hne _ _
  have e1 := im_close (hXn (a + 1) b) (norm_latV a b) hu (h _ _ ha' hb0) (h _ _ ha0 hb0)
  have h3 : ‖mag d (siteR d a) * atOff (hermW d) a (b - 1) - u * latV a (b - 1)‖ ≤
      C / d + 2 * Real.pi / d := by
    have e : mag d (siteR d a) * atOff (hermW d) a (b - 1) - u * latV a (b - 1) =
        (atOff (hermW d) a (b - 1) - u * latV a (b - 1)) +
          (mag d (siteR d a) - 1) * atOff (hermW d) a (b - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (h _ _ ha0 hb') ?_)
    rw [norm_mul, hXn, mul_one]
    exact hm
  have e2 := im_close (x := mag d (siteR d a) * atOff (hermW d) a (b - 1))
    (by rw [norm_mul, hmn, hXn, one_mul]) (norm_latV a b) hu h3 (h _ _ ha0 hb0)
  have s1 := spot_sub_le (a + 1) b a b
  have s2 := spot_sub_le a (b - 1) a b
  have hval : siteDeriv d (zakExt d (hermW d)) (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d))
      (siteQ d b) (siteR d a) =
      2 * (spot (a + 1) b - spot a b) *
          (atOff (hermW d) (a + 1) b * conj (atOff (hermW d) a b)).im +
        2 * (spot a (b - 1) - spot a b) *
          (mag d (siteR d a) * atOff (hermW d) a (b - 1) * conj (atOff (hermW d) a b)).im := by
    unfold siteDeriv
    simp only
    rw [← siteR_succ, ← siteQ_pred, zakExt_int _ _ hr.1 hr.2, zakExt_int _ _ hr'.1 hr'.2,
      zakExt_int _ _ hr.1 hr.2, spotZ_off (N := 4) (by omega) ha0 hb0,
      spotZ_off (N := 4) (by omega) ha' hb0, spotZ_off (N := 4) (by omega) ha0 hb']
    rfl
  rw [hval]
  unfold limDeriv
  have split2 : ∀ (s t i j i' j' : ℝ), s * i + t * j - (s * i' + t * j') =
      s * (i - i') + t * (j - j') := by intros; ring
  rw [split2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * (spot (a + 1) b - spot a b)), abs_mul (2 * (spot a (b - 1) - spot a b))]
  have p1 := mul_le_mul s1 e1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have p2 := mul_le_mul s2 e2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  refine (add_le_add p1 p2).trans (le_of_eq ?_)
  ring

theorem im_latV (a b a' b' : ℤ) :
    (latV a b * conj (latV a' b')).im =
      ((2 * b - 1) * (2 * a' - 1) - (2 * a - 1) * (2 * b' - 1)) /
        (Real.sqrt ((2 * a - 1) ^ 2 + (2 * b - 1) ^ 2) *
          Real.sqrt ((2 * a' - 1) ^ 2 + (2 * b' - 1) ^ 2)) := by
  have hn : ∀ a b : ℤ, ‖((2 * a - 1 : ℤ) : ℂ) + ((2 * b - 1 : ℤ) : ℂ) * I‖ =
      Real.sqrt ((2 * a - 1) ^ 2 + (2 * b - 1) ^ 2) := by
    intro a b
    have := norm_add_mul_I (2 * a - 1 : ℝ) (2 * b - 1 : ℝ)
    push_cast at this ⊢
    exact this
  have hp : ∀ a b : ℤ, latV a b =
      (((Real.sqrt ((2 * a - 1) ^ 2 + (2 * b - 1) ^ 2))⁻¹ : ℝ) : ℂ) *
        (((2 * a - 1 : ℝ) : ℂ) + ((2 * b - 1 : ℝ) : ℂ) * I) := by
    intro a b
    unfold latV ph
    rw [hn, div_eq_inv_mul]
    push_cast
    rfl
  rw [hp, hp]
  simp only [map_mul, map_add, conj_ofReal, conj_I, mul_im, mul_re, add_im, add_re, ofReal_re,
    ofReal_im, I_re, I_im, neg_re, neg_im]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem limDeriv_sum : ∑ p ∈ win 3, limDeriv p.1 p.2 =
    -2 * (2 / Real.sqrt 5 - 1 / Real.sqrt 65 - 3 / 5) := by
  have hsub : ({(1, 1), (2, 1), (2, 2)} : Finset (ℤ × ℤ)) ⊆ win 3 := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rw [mem_win]
    rcases hp with rfl | rfl | rfl <;> norm_num
  rw [← sum_subset hsub]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    unfold limDeriv
    simp only [im_latV]
    unfold spot
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h65p : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
    have e1 : Real.sqrt 10 * Real.sqrt 2 = 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (10 * 2 : ℝ) = 2 ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have e2 : Real.sqrt 26 * Real.sqrt 10 = 2 * Real.sqrt 65 := by
      rw [← Real.sqrt_mul (by norm_num), show (26 * 10 : ℝ) = 2 ^ 2 * 65 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have e4 : Real.sqrt 10 * Real.sqrt 18 = 6 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (10 * 18 : ℝ) = 6 ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
    rw [e1, e2, e4]
    field_simp
    ring
  · intro p _ hp
    simp only [mem_insert, mem_singleton, not_or] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    unfold limDeriv spot
    rw [ite_eq_right (t := (1 : ℝ)) (c := p.1 + 1 = 2 ∧ p.2 = 1), ite_eq_right (t := (1 : ℝ)) (c := p.1 = 2 ∧ p.2 = 1),
      ite_eq_right (t := (1 : ℝ)) (c := p.1 = 2 ∧ p.2 - 1 = 1)]
    · ring
    · rintro ⟨h, h'⟩; exact h3 (Prod.ext h (by change p.2 = 2; omega))
    · rintro ⟨h, h'⟩; exact h2 (Prod.ext h h')
    · rintro ⟨h, h'⟩; exact h1 (Prod.ext (by change p.1 = 1; omega) h')

theorem limDeriv_sum_lt : ∑ p ∈ win 3, limDeriv p.1 p.2 < -(17 / 50) := by
  rw [limDeriv_sum]
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h65p : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : Real.sqrt 5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h65 : 8.0622 < Real.sqrt 65 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have a1 : (2 : ℝ) / 2.2361 < 2 / Real.sqrt 5 := div_lt_div_of_pos_left (by norm_num) h5p h5
  have a2 : 1 / Real.sqrt 65 < (1 : ℝ) / 8.0622 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h65
  norm_num at a1 a2 ⊢
  linarith

/-- For large odd `d` there is a smooth curve of admissible windows through the finite Hermite
window `f_d` along which `A_d` has derivative at most `-1/3` at `f_d`. -/
theorem exists_descent_curve : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    ∃ γ : ℝ → ZMod (d * d) → ℂ, ContDiff ℝ ⊤ γ ∧ (∀ t, Admissible (γ t)) ∧ γ 0 = hermiteCand d ∧
      ∃ c : ℝ, c ≤ -(1 / 3) ∧ HasDerivAt (fun t => scaledEnergy (γ t)) c 0 := by
  obtain ⟨C, hC, D, h⟩ := core_limit 4
  obtain ⟨M, hM⟩ := exists_nat_ge ((win 3).card * (8 * C + 4 * Real.pi) * 150)
  refine ⟨max (max D M) 11, fun d _ hd hodd => ?_⟩
  have hd11 : 11 ≤ d := (le_max_right _ _).trans hd
  have hdD : D ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hdM : M ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨u, hu, hne, hcl⟩ := h d hdD hodd
  refine ⟨turn d, contDiff_turn d, turn_admissible hne, turn_zero d, _, ?_, hasDerivAt_energy_turn d⟩
  rw [window_sum (N := 3) (by omega) (siteDeriv d (zakExt d (hermW d))
    (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d)))
    (fun q r hq hr hoff => siteDeriv_off hd11 _ hq hr hoff)]
  have hs : |∑ p ∈ win 3, siteDeriv d (zakExt d (hermW d))
      (fun p => spotZ d (p.1 : ZMod d) (p.2 : ZMod d)) (siteQ d p.2) (siteR d p.1) -
        ∑ p ∈ win 3, limDeriv p.1 p.2| ≤ (win 3).card * ((8 * C + 4 * Real.pi) / d) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    exact siteDeriv_close hd11 (norm_hermW hne) hu hcl (mem_win.mp hp).1 (mem_win.mp hp).2
  have hsmall : (win 3).card * ((8 * C + 4 * Real.pi) / d) ≤ 1 / 150 := by
    rw [← mul_div_assoc, div_le_iff₀ hdpos]
    have : (M : ℝ) ≤ d := Nat.cast_le.mpr hdM
    linarith
  have hl := limDeriv_sum_lt
  have := (abs_le.mp (hs.trans hsmall)).2
  linarith

/-- `f` is a critical point of `A_d` on the admissible windows: along every smooth curve of
admissible windows through `f` the derivative of `A_d` at `f` is zero whenever it exists. -/
def IsCriticalWindow {d : ℕ} [NeZero d] (f : ZMod (d * d) → ℂ) : Prop :=
  ∀ γ : ℝ → ZMod (d * d) → ℂ, ContDiff ℝ ⊤ γ → (∀ t, Admissible (γ t)) → γ 0 = f →
    ∀ c : ℝ, HasDerivAt (fun t => scaledEnergy (γ t)) c 0 → c = 0

/-- **For all sufficiently large odd `d` the finite Hermite window `f_d` is not a critical point
of the difference energy.** -/
theorem hermiteCand_not_critical :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ¬ IsCriticalWindow (hermiteCand d) := by
  obtain ⟨D, h⟩ := exists_descent_curve
  refine ⟨D, fun d _ hd hodd hcrit => ?_⟩
  obtain ⟨γ, h1, h2, h3, c, hc, h4⟩ := h d hd hodd
  have := hcrit γ h1 h2 h3 c h4
  linarith

/-- For all sufficiently large odd `d` the finite Hermite window is not even a local minimum of
`A_d` on the admissible windows. -/
theorem hermiteCand_not_isLocalMinOn :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      ¬ IsLocalMinOn (scaledEnergy (d := d)) {f | Admissible f} (hermiteCand d) := by
  obtain ⟨D, h⟩ := exists_descent_curve
  refine ⟨D, fun d _ hd hodd hmin => ?_⟩
  obtain ⟨γ, h1, h2, h3, c, hc, h4⟩ := h d hd hodd
  have hγ : Filter.Tendsto γ (nhds 0) (nhdsWithin (hermiteCand d) {f | Admissible f}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall h2⟩
    rw [← h3]
    exact h1.continuous.tendsto 0
  have hloc : IsLocalMin (fun t => scaledEnergy (γ t)) 0 := by
    have := hγ.eventually hmin
    refine this.mono fun t ht => ?_
    simp only [h3]
    exact ht
  have := hloc.hasDerivAt_eq_zero h4
  linarith

end FHG
