import FiniteHermiteGabor.CoreLimit
import BLTAudit.EnergyFromTransfer

/-!
# Sums of edge terms near the centre of the Zak square

`zakEnergy d ζ` is a sum over the `d × d` square.  A summand that vanishes away from the fixed
window `win N` of lattice offsets can be summed over that window (`window_sum`), and on the
window each pair of edge terms of an array that is close to `u * F` is close to the pair of edge
terms of `F` (`site_term_close`).
-/

noncomputable section

open Complex Finset

namespace FHG

open BLT

/-- The lattice window `|a|, |b| ≤ N`. -/
def win (N : ℕ) : Finset (ℤ × ℤ) := Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N

theorem mem_win {N : ℕ} {p : ℤ × ℤ} : p ∈ win N ↔ |p.1| ≤ N ∧ |p.2| ≤ N := by
  unfold win
  rw [mem_product, mem_Icc, mem_Icc, abs_le, abs_le]

theorem site_range {d N : ℕ} (hd : 2 * N + 3 ≤ d) {c : ℤ} (hc : |c| ≤ N) :
    (0 ≤ siteR d c ∧ siteR d c < d) ∧ (0 ≤ siteQ d c ∧ siteQ d c < d) := by
  rw [abs_le] at hc
  unfold siteR siteQ
  omega

/-- A sum over the `d × d` square whose summand vanishes off the window is a sum over the window. -/
theorem window_sum {d N : ℕ} (hd : 2 * N + 3 ≤ d) (g : ℤ → ℤ → ℝ)
    (hg : ∀ q r : ℕ, q < d → r < d →
      (∀ p ∈ win N, ¬((q : ℤ) = siteQ d p.2 ∧ (r : ℤ) = siteR d p.1)) → g q r = 0) :
    ∑ q ∈ range d, ∑ r ∈ range d, g q r = ∑ p ∈ win N, g (siteQ d p.2) (siteR d p.1) := by
  rw [← sum_product' (range d) (range d) (fun q r => g (q : ℤ) (r : ℤ))]
  symm
  refine sum_of_injOn (fun p : ℤ × ℤ => ((siteQ d p.2).toNat, (siteR d p.1).toNat)) ?_ ?_ ?_ ?_
  · intro p hp p' hp' h
    obtain ⟨h1, h2⟩ := mem_win.mp hp
    obtain ⟨h1', h2'⟩ := mem_win.mp hp'
    have e1 := (site_range hd h1).1
    have e2 := (site_range hd h2).2
    have e1' := (site_range hd h1').1
    have e2' := (site_range hd h2').2
    simp only [Prod.mk.injEq] at h
    unfold siteQ siteR at *
    ext <;> omega
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_win.mp hp
    have e1 := (site_range hd h1).1
    have e2 := (site_range hd h2).2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · rintro ⟨q, r⟩ hqr hnot
    simp only [mem_product, mem_range] at hqr
    refine hg q r hqr.1 hqr.2 fun p hp hpq => hnot ⟨p, hp, ?_⟩
    simp only [Prod.mk.injEq]
    omega
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_win.mp hp
    have e1 := (site_range hd h1).1
    have e2 := (site_range hd h2).2
    simp only
    rw [Int.toNat_of_nonneg e2.1, Int.toNat_of_nonneg e1.1]

/-- Inside the square the twisted continuation is the array itself. -/
theorem zakExt_int {d : ℕ} [NeZero d] (X : ZMod d → ZMod d → ℂ) (q : ℤ) {r : ℤ} (h0 : 0 ≤ r)
    (h1 : r < d) : zakExt d X (q, r) = X (q : ZMod d) (r : ZMod d) := by
  have hdiv : r / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt h0 h1
  have h2 : twistFactor d q 0 = 1 := by unfold twistFactor; simp
  simp only [zakExt]
  rw [hdiv, h2, one_mul]

/-- The two edge terms of `zakEnergy d ζ` based at the site `(q, r)`. -/
def siteTerm (d : ℕ) (ζ : ℤ × ℤ → ℂ) (q r : ℤ) : ℝ :=
  ‖ζ (q, r + 1) - ζ (q, r)‖ ^ 2 + ‖mag d r * ζ (q + 1, r) - ζ (q, r)‖ ^ 2

theorem zakEnergy_eq_siteTerm (d : ℕ) (ζ : ℤ × ℤ → ℂ) :
    zakEnergy d ζ = ∑ q ∈ range d, ∑ r ∈ range d, siteTerm d ζ q r := rfl

/-- The two lattice edge terms with base `(a, b)`: to `(a + 1, b)` and to `(a, b - 1)`. -/
def edgeTerm (F : ℤ → ℤ → ℂ) (a b : ℤ) : ℝ :=
  ‖F (a + 1) b - F a b‖ ^ 2 + ‖F a (b - 1) - F a b‖ ^ 2

theorem siteR_succ (d : ℕ) (a : ℤ) : siteR d (a + 1) = siteR d a + 1 := by
  unfold siteR; ring

theorem siteQ_pred (d : ℕ) (b : ℤ) : siteQ d (b - 1) = siteQ d b + 1 := by
  unfold siteQ; ring

/-- Squared distances of unit vectors are Lipschitz. -/
theorem sq_dist_close {x y X Y u : ℂ} {δ ε : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hX : ‖X‖ = 1)
    (hY : ‖Y‖ = 1) (hu : ‖u‖ = 1) (h1 : ‖x - u * X‖ ≤ δ) (h2 : ‖y - u * Y‖ ≤ ε) :
    |‖x - y‖ ^ 2 - ‖X - Y‖ ^ 2| ≤ 4 * (δ + ε) := by
  have e : ‖X - Y‖ = ‖u * X - u * Y‖ := by rw [← mul_sub, norm_mul, hu, one_mul]
  have h3 : |‖x - y‖ - ‖u * X - u * Y‖| ≤ δ + ε := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e2 : x - y - (u * X - u * Y) = (x - u * X) - (y - u * Y) := by ring
    rw [e2]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h4 : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hx, hy]; norm_num)
  have h5 : ‖X - Y‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hX, hY]; norm_num)
  have e3 : ‖x - y‖ ^ 2 - ‖X - Y‖ ^ 2 = (‖x - y‖ - ‖X - Y‖) * (‖x - y‖ + ‖X - Y‖) := by ring
  rw [← e] at h3
  rw [e3, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (x - y)) (norm_nonneg (X - Y)))]
  have h6 := norm_nonneg (x - y)
  have h7 := norm_nonneg (X - Y)
  have h8 := abs_nonneg (‖x - y‖ - ‖X - Y‖)
  nlinarith

/-- The value of an array at a lattice offset. -/
def atOff {d : ℕ} (X : ZMod d → ZMod d → ℂ) (a b : ℤ) : ℂ :=
  X ((siteQ d b : ℤ) : ZMod d) ((siteR d a : ℤ) : ZMod d)

/-- The four values read by the site term at an offset of the window. -/
theorem siteTerm_off {d N : ℕ} [NeZero d] (hd : 2 * N + 5 ≤ d) (X : ZMod d → ZMod d → ℂ)
    {a b : ℤ} (ha : |a| ≤ N) :
    siteTerm d (zakExt d X) (siteQ d b) (siteR d a) =
      ‖atOff X (a + 1) b - atOff X a b‖ ^ 2 +
        ‖mag d (siteR d a) * atOff X a (b - 1) - atOff X a b‖ ^ 2 := by
  have ha' : |a + 1| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast; omega
  have ha0 : |a| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast; omega
  have h1 := (site_range (N := N + 1) (by omega) ha0).1
  have h2 := (site_range (N := N + 1) (by omega) ha').1
  unfold siteTerm atOff
  rw [← siteR_succ, ← siteQ_pred, zakExt_int X _ h1.1 h1.2, zakExt_int X _ h2.1 h2.2,
    zakExt_int X _ h1.1 h1.2]

/-- The site term of an array close to `u * F` is close to the edge terms of `F`. -/
theorem site_term_close {d N : ℕ} [NeZero d] (hd : 2 * N + 5 ≤ d) {X : ZMod d → ZMod d → ℂ}
    (hX : ∀ q r, ‖X q r‖ = 1) {F : ℤ → ℤ → ℂ} (hF : ∀ a b, ‖F a b‖ = 1) {u : ℂ} (hu : ‖u‖ = 1)
    {C : ℝ} (h : ∀ a b : ℤ, |a| ≤ ((N + 1 : ℕ) : ℤ) → |b| ≤ ((N + 1 : ℕ) : ℤ) →
      ‖atOff X a b - u * F a b‖ ≤ C / d) {a b : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N) :
    |siteTerm d (zakExt d X) (siteQ d b) (siteR d a) - edgeTerm F a b| ≤
      (16 * C + 8 * Real.pi) / d := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have ha' : |a + 1| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast; omega
  have ha0 : |a| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at ha ⊢; push_cast; omega
  have hb' : |b - 1| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at hb ⊢; push_cast; omega
  have hb0 : |b| ≤ ((N + 1 : ℕ) : ℤ) := by rw [abs_le] at hb ⊢; push_cast; omega
  have hr := (site_range (N := N + 1) (by omega) ha0).1
  have hm : ‖mag d (siteR d a) - 1‖ ≤ 2 * Real.pi / d := by
    have h1 : (siteR d a).toNat < d := by omega
    have h2 := norm_mag_sub_one_le (d := d) h1
    rw [Int.toNat_of_nonneg hr.1] at h2
    calc _ ≤ 2 * Real.pi * (1 / (d : ℝ)) := h2
      _ = 2 * Real.pi / d := by ring
  have hmn : ‖mag d (siteR d a)‖ = 1 := norm_mag d _
  have hXn : ∀ a b, ‖atOff X a b‖ = 1 := fun a b => hX _ _
  have e1 := sq_dist_close (hXn (a + 1) b) (hXn a b) (hF (a + 1) b) (hF a b) hu
    (h _ _ ha' hb0) (h _ _ ha0 hb0)
  have h3 : ‖mag d (siteR d a) * atOff X a (b - 1) - u * F a (b - 1)‖ ≤
      C / d + 2 * Real.pi / d := by
    have e : mag d (siteR d a) * atOff X a (b - 1) - u * F a (b - 1) =
        (atOff X a (b - 1) - u * F a (b - 1)) +
          (mag d (siteR d a) - 1) * atOff X a (b - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (h _ _ ha0 hb') ?_)
    rw [norm_mul, hXn, mul_one]
    exact hm
  have e2 := sq_dist_close (x := mag d (siteR d a) * atOff X a (b - 1))
    (by rw [norm_mul, hmn, hXn, one_mul]) (hXn a b) (hF a (b - 1)) (hF a b) hu h3
    (h _ _ ha0 hb0)
  rw [siteTerm_off hd X ha]
  unfold edgeTerm
  rw [abs_le] at e1 e2 ⊢
  have e3 : (16 * C + 8 * Real.pi) / d =
      4 * (C / d + C / d) + 4 * (C / d + 2 * Real.pi / d + C / d) := by ring
  rw [e3]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end FHG
