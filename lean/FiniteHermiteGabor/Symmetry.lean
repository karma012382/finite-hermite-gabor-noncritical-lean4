import FiniteHermiteGabor.PatchGain

/-!
# Folding the patch gain to one octant

The lattice vortex and the patch used later share the symmetries of the square.  For two such
arrays that agree outside the box, the gain is `16` times a sum over the octant `k ≤ i`
(`sum_edge_eq_octant`).
-/

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace FHG

/-- Unit arrays on the offsets with the symmetries of the lattice vortex `z / |z|` at the points
`(2a - 1) + (2b - 1) i`: two reflections and the reflection in the diagonal. -/
structure SquareSym (F : ℤ → ℤ → ℂ) : Prop where
  unit : ∀ a b, ‖F a b‖ = 1
  reflA : ∀ a b, F (1 - a) b = -conj (F a b)
  reflB : ∀ a b, F a (1 - b) = conj (F a b)
  swap : ∀ a b, F b a = I * conj (F a b)

/-- Difference of the squared lengths of the edge from `(a, b)` to `(a + 1, b)`. -/
def dh (G F : ℤ → ℤ → ℂ) (a b : ℤ) : ℝ :=
  ‖G (a + 1) b - G a b‖ ^ 2 - ‖F (a + 1) b - F a b‖ ^ 2

theorem norm_conj_sub (x y : ℂ) : ‖conj x - conj y‖ = ‖x - y‖ := by
  rw [← map_sub, norm_conj]

section
variable {F : ℤ → ℤ → ℂ}

theorem SquareSym.edge_even (h : SquareSym F) (a b : ℤ) :
    ‖F (-a + 1) b - F (-a) b‖ = ‖F (a + 1) b - F a b‖ := by
  have e1 : F (-a + 1) b = -conj (F a b) := by rw [← h.reflA]; congr 1; ring
  have e2 : F (-a) b = -conj (F (a + 1) b) := by rw [← h.reflA]; congr 1; ring
  rw [e1, e2, neg_sub_neg, norm_conj_sub]

theorem SquareSym.edge_reflB (h : SquareSym F) (a b : ℤ) :
    ‖F (a + 1) (1 - b) - F a (1 - b)‖ = ‖F (a + 1) b - F a b‖ := by
  rw [h.reflB, h.reflB, norm_conj_sub]

theorem SquareSym.edge_swap (h : SquareSym F) (a b : ℤ) :
    ‖F a (b - 1) - F a b‖ = ‖F (b - 1 + 1) a - F (b - 1) a‖ := by
  rw [h.swap (b - 1) a, h.swap b a, ← mul_sub, norm_mul, norm_I, one_mul, norm_conj_sub,
    sub_add_cancel, norm_sub_rev]

/-- Squared distance of two unit numbers. -/
theorem sq_dist_unit {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * (x * conj y).re := by
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, hx, hy]
  norm_num

theorem SquareSym.edge_zero (h : SquareSym F) (b : ℤ) :
    ‖F (0 + 1) b - F 0 b‖ ^ 2 = 4 * (F b 1).im ^ 2 := by
  have e : F 0 b = -conj (F 1 b) := by rw [← h.reflA]; norm_num
  rw [zero_add, e, sub_neg_eq_add, add_conj, norm_real, Real.norm_eq_abs, sq_abs, h.swap b 1]
  simp only [mul_re, I_re, I_im, conj_re, conj_im]
  ring

end

theorem sum_Icc_succ (g : ℤ → ℝ) (N : ℕ) :
    ∑ a ∈ Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), g a =
      ∑ a ∈ Icc (-(N : ℤ)) N, g a + g (N + 1) + g (-N - 1) := by
  have h : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-(N : ℤ) - 1) (insert ((N : ℤ) + 1) (Icc (-(N : ℤ)) N)) := by
    ext x
    simp only [mem_insert, mem_Icc]
    push_cast
    omega
  rw [h, sum_insert, sum_insert]
  · ring
  · rw [mem_Icc]; omega
  · rw [mem_insert, mem_Icc]; omega

theorem sum_Icc_even {g : ℤ → ℝ} (h : ∀ a, g (-a) = g a) (N : ℕ) :
    ∑ a ∈ Icc (-(N : ℤ)) N, g a = g 0 + 2 * ∑ i ∈ range N, g ((i : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ, ih, sum_range_succ, show (-(N : ℤ) - 1) = -((N : ℤ) + 1) by ring, h]
    ring

theorem sum_Icc_half {g : ℤ → ℝ} (h : ∀ b, g (1 - b) = g b) (N : ℕ) :
    ∑ b ∈ Icc (-(N : ℤ)) N, g b = 2 * ∑ j ∈ range N, g ((j : ℤ) + 1) + g ((N : ℤ) + 1) := by
  induction N with
  | zero =>
    have := h 1
    simp only [sub_self] at this
    simp [this]
  | succ N ih =>
    rw [sum_Icc_succ, ih, sum_range_succ, show (-(N : ℤ) - 1) = 1 - ((N : ℤ) + 1 + 1) by ring, h]
    push_cast
    ring

theorem sum_Icc_shift (g : ℤ → ℝ) (N : ℕ) :
    ∑ b ∈ Icc (-(N : ℤ)) N, g (b - 1) = ∑ b ∈ Icc (-(N : ℤ)) N, g b + g (-N - 1) - g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ, sum_Icc_succ g, ih]
    have e1 : ((N : ℤ) + 1 - 1) = N := by ring
    have e2 : (-(((N + 1 : ℕ) : ℤ)) - 1) = -(N : ℤ) - 1 - 1 := by push_cast; ring
    rw [e1, e2]
    push_cast
    ring

/-- Splitting a square sum into the part `k ≤ i` and the transposed part `k < i`. -/
theorem sum_square_tri (R : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, R i j =
      ∑ i ∈ range n, (∑ k ∈ range (i + 1), R i k + ∑ k ∈ range i, R k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => ∑ k ∈ range (i + 1), R i k + ∑ k ∈ range i, R k i), ← ih,
      sum_range_succ]
    simp only [sum_range_succ (fun j => R _ j) n, sum_add_distrib]
    ring

/-- Radial edge of the octant, from `(i, k)` to `(i + 1, k)`: the cosine of its angle. -/
def rad (F : ℤ → ℤ → ℂ) (i k : ℕ) : ℝ :=
  (F ((i : ℤ) + 1 + 1) ((k : ℤ) + 1) * conj (F ((i : ℤ) + 1) ((k : ℤ) + 1))).re

/-- Tangential edge of the octant, from `(i, k)` to `(i, k + 1)`: the cosine of its angle. -/
def tan (F : ℤ → ℤ → ℂ) (i k : ℕ) : ℝ :=
  (F ((i : ℤ) + 1) ((k : ℤ) + 1 + 1) * conj (F ((i : ℤ) + 1) ((k : ℤ) + 1))).re

/-- The contribution of row `i` of the octant. -/
def rowGain (G F : ℤ → ℤ → ℂ) (i : ℕ) : ℝ :=
  ∑ k ∈ range (i + 1), (rad F i k - rad G i k) + ∑ k ∈ range i, (tan F i k - tan G i k) +
    ((G ((i : ℤ) + 1) 1).im ^ 2 - (F ((i : ℤ) + 1) 1).im ^ 2)

theorem SquareSym.rad_swap {F : ℤ → ℤ → ℂ} (h : SquareSym F) (i k : ℕ) :
    rad F k i = tan F i k := by
  unfold rad tan
  rw [h.swap ((i : ℤ) + 1) ((k : ℤ) + 1 + 1), h.swap ((i : ℤ) + 1) ((k : ℤ) + 1)]
  simp only [map_mul, conj_I, conj_conj, mul_re, mul_im, I_re, I_im, neg_re, neg_im, conj_re,
    conj_im]
  ring

/-- **Folding.** -/
theorem sum_edge_eq_octant {n : ℕ} {F G : ℤ → ℤ → ℂ} (hF : SquareSym F) (hG : SquareSym G)
    (hFG : ∀ a b, ¬InBox n a b → F a b = G a b) :
    ∑ p ∈ win (n + 1), (edgeTerm G p.1 p.2 - edgeTerm F p.1 p.2) =
      16 * ∑ i ∈ range n, rowGain G F i := by
  have heven : ∀ a b, dh G F (-a) b = dh G F a b := fun a b => by
    unfold dh; rw [hF.edge_even, hG.edge_even]
  have hrefl : ∀ a b, dh G F a (1 - b) = dh G F a b := fun a b => by
    unfold dh; rw [hF.edge_reflB, hG.edge_reflB]
  have ha0 : ∀ a b : ℤ, (n : ℤ) + 1 ≤ a → dh G F a b = 0 := fun a b hab => by
    unfold dh
    rw [hFG a b (by unfold InBox; omega), hFG (a + 1) b (by unfold InBox; omega), sub_self]
  have hb0 : ∀ a b : ℤ, (n : ℤ) + 1 ≤ b → dh G F a b = 0 := fun a b hab => by
    unfold dh
    rw [hFG a b (by unfold InBox; omega), hFG (a + 1) b (by unfold InBox; omega), sub_self]
  have hterm : ∀ a b, edgeTerm G a b - edgeTerm F a b = dh G F a b + dh G F (b - 1) a := by
    intro a b
    unfold edgeTerm dh
    rw [hF.edge_swap, hG.edge_swap]
    ring
  simp only [hterm]
  unfold win
  rw [sum_product, sum_congr rfl fun a _ => sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun a b => dh G F (b - 1) a),
    sum_Icc_shift (fun x => ∑ y ∈ Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), dh G F x y)]
  have z1 : ∑ y ∈ Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
      dh G F (-((n + 1 : ℕ) : ℤ) - 1) y = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rw [show -((n + 1 : ℕ) : ℤ) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) by ring, heven]
    exact ha0 _ _ (by push_cast; omega)
  have z2 : ∑ y ∈ Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), dh G F ((n + 1 : ℕ) : ℤ) y = 0 :=
    sum_eq_zero fun y _ => ha0 _ _ (by push_cast; omega)
  rw [z1, z2]
  have hinner : ∀ a : ℤ, ∑ b ∈ Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), dh G F a b =
      2 * ∑ j ∈ range n, dh G F a ((j : ℤ) + 1) := by
    intro a
    rw [sum_Icc_half (hrefl a), sum_range_succ, hb0 a _ le_rfl,
      hb0 a _ (by push_cast; omega)]
    ring
  simp only [hinner]
  rw [sum_Icc_even (g := fun a => 2 * ∑ j ∈ range n, dh G F a ((j : ℤ) + 1))
    (fun a => by simp only [heven]), sum_range_succ]
  have z3 : ∑ j ∈ range n, dh G F ((n : ℤ) + 1) ((j : ℤ) + 1) = 0 :=
    sum_eq_zero fun j _ => ha0 _ _ le_rfl
  rw [z3]
  have h0 : ∀ j : ℕ, dh G F 0 ((j : ℤ) + 1) =
      4 * ((G ((j : ℤ) + 1) 1).im ^ 2 - (F ((j : ℤ) + 1) 1).im ^ 2) := by
    intro j
    unfold dh
    rw [hG.edge_zero, hF.edge_zero]
    ring
  have h1 : ∀ i j : ℕ, dh G F ((i : ℤ) + 1) ((j : ℤ) + 1) = 2 * (rad F i j - rad G i j) := by
    intro i j
    unfold dh rad
    rw [sq_dist_unit (hG.unit _ _) (hG.unit _ _), sq_dist_unit (hF.unit _ _) (hF.unit _ _)]
    ring
  simp only [h0, h1, ← mul_sum]
  rw [sum_square_tri (fun i j => rad F i j - rad G i j)]
  unfold rowGain
  simp only [hF.rad_swap, hG.rad_swap, sum_add_distrib]
  ring

/-! ### Phases with the symmetries of the square -/

theorem ph_conj (w : ℂ) : BLT.ph (conj w) = conj (BLT.ph w) := by
  unfold BLT.ph
  rw [norm_conj, map_div₀, conj_ofReal]

theorem ph_I_mul (w : ℂ) : BLT.ph (I * w) = I * BLT.ph w := by
  rw [BLT.ph_mul, BLT.ph_of_norm_eq_one norm_I]

theorem latV_sym : SquareSym latV where
  unit := norm_latV
  reflA a b := by
    unfold latV
    rw [← ph_conj, ← ph_neg]
    congr 1
    simp only [map_add, map_mul, conj_I, map_intCast]
    push_cast
    ring
  reflB a b := by
    unfold latV
    rw [← ph_conj]
    congr 1
    simp only [map_add, map_mul, conj_I, map_intCast]
    push_cast
    ring
  swap a b := by
    unfold latV
    rw [← ph_conj, ← ph_I_mul]
    congr 1
    simp only [map_add, map_mul, conj_I, map_intCast]
    linear_combination ((2 * b - 1 : ℤ) : ℂ) * I_mul_I

end FHG
