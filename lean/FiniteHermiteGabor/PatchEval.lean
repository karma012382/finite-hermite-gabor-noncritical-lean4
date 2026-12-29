import FiniteHermiteGabor.Symmetry

/-!
# Exact evaluation of the patch gain with natural numbers

The patch is given on the octant `k < i < n` by natural numbers `e < 2 ^ 31`; the entry is the unit
number `(h + e i)² / (h² + e²)` with `h = 2 ^ 32`.  On the diagonal and outside the box it is the
lattice vortex, and the other octants follow by symmetry.  Every cosine on an edge is bounded with
natural numbers only (`lowN`, `uppN`), at scale `2 ^ 80`, and the bounds are proved in
`rowGain_ge`.
-/

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace FHG

open BLT

/-! ### The evaluator -/

/-- Entry `k` of a row packed in base `2 ^ 31`. -/
def ent (tab : ℕ → ℕ) (i k : ℕ) : ℕ := Nat.mod (Nat.div (tab i) (Nat.pow 2 (Nat.mul 31 k))) 2147483648

/-- Newton steps for a square root; only positivity matters for correctness. -/
def newton (K : ℕ) (y : ℕ) : ℕ → ℕ
  | 0 => y
  | t + 1 => Nat.succ (Nat.div (Nat.add (newton K y t) (Nat.div K (newton K y t))) 2)

/-- Is `(i, k)` an entry of the table? -/
def inTab (n i k : ℕ) : Bool := and (Nat.blt k i) (Nat.blt i n)

/-- First coordinate of a direction of the patch at `(i, k)`, `k ≤ i`. -/
def px (n : ℕ) (tab : ℕ → ℕ) (i k : ℕ) : ℕ :=
  bif inTab n i k then
    Nat.sub 18446744073709551616 (Nat.mul (ent tab i k) (ent tab i k))
  else Nat.mul (Nat.succ (Nat.mul 2 i)) 4294967296

/-- Second coordinate. -/
def py (n : ℕ) (tab : ℕ → ℕ) (i k : ℕ) : ℕ :=
  bif inTab n i k then Nat.mul 8589934592 (ent tab i k)
  else Nat.mul (Nat.succ (Nat.mul 2 k)) 4294967296

/-- An approximate length of that direction. -/
def ps (n : ℕ) (tab : ℕ → ℕ) (i k : ℕ) : ℕ :=
  bif inTab n i k then
    Nat.add 18446744073709551616 (Nat.mul (ent tab i k) (ent tab i k))
  else newton (Nat.add (Nat.mul (px n tab i k) (px n tab i k)) (Nat.mul (py n tab i k) (py n tab i k)))
    (Nat.add (px n tab i k) (Nat.div (py n tab i k) 2)) 4

/-- `2 ^ 80`. -/
def scl : ℕ := 1208925819614629174706176

/-- `p² + q²`. -/
def sq2 (p q : ℕ) : ℕ := Nat.add (Nat.mul p p) (Nat.mul q q)

/-- Lower bound for `2 ^ 80 cos` of the angle between two directions. -/
def lowN (p q s p' q' s' : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul scl (Nat.add (Nat.mul p p') (Nat.mul q q'))) (Nat.mul 2 (Nat.mul s s')))
    (Nat.add (Nat.mul (Nat.mul s s') (Nat.mul s s')) (Nat.mul (sq2 p q) (sq2 p' q')))

/-- The upper bound with a given positive trial value `Y` for the square root of `K`. -/
def uppY (m K Y : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul scl m) (Nat.add K (Nat.mul Y Y))) (Nat.mul (Nat.mul 2 Y) K))

/-- Upper bound for `2 ^ 80 cos` of the angle between two directions. -/
def uppN (p q p' q' : ℕ) : ℕ :=
  uppY (Nat.add (Nat.mul p p') (Nat.mul q q')) (Nat.mul (sq2 p q) (sq2 p' q'))
    (newton (Nat.mul (sq2 p q) (sq2 p' q')) (Nat.div (Nat.add (sq2 p q) (sq2 p' q')) 2) 4)

/-- `∑ k < n, f k`. -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (sumN f k) (f k)

/-- First coordinate of the lattice direction. -/
def lx (i : ℕ) : ℕ := Nat.mul (Nat.succ (Nat.mul 2 i)) 4294967296

/-- Lower bound for the patch terms of row `i`. -/
def lowRow (n : ℕ) (tab : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.add (Nat.add
    (sumN (fun k => lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab (Nat.succ i) k) (py n tab (Nat.succ i) k) (ps n tab (Nat.succ i) k)) (Nat.succ i))
    (sumN (fun k => lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab i (Nat.succ k)) (py n tab i (Nat.succ k)) (ps n tab i (Nat.succ k))) i))
    (Nat.div (Nat.mul scl (Nat.mul (lx 0) (lx 0))) (sq2 (lx i) (lx 0)))

/-- Upper bound for the lattice terms of row `i`. -/
def uppRow (n : ℕ) (tab : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.add (Nat.add
    (sumN (fun k => uppN (lx i) (lx k) (lx (Nat.succ i)) (lx k)) (Nat.succ i))
    (sumN (fun k => uppN (lx i) (lx k) (lx i) (lx (Nat.succ k))) i))
    (Nat.succ (Nat.div (Nat.mul scl (Nat.mul (py n tab i 0) (py n tab i 0)))
      (sq2 (px n tab i 0) (py n tab i 0))))

/-! ### Correctness of the bounds -/

/-- The unit number in the direction `p + q i`. -/
def dir (p q : ℕ) : ℂ := ph ((p : ℂ) + (q : ℂ) * I)

theorem norm_dir_aux (p q : ℕ) : ‖(p : ℂ) + (q : ℂ) * I‖ = Real.sqrt ((sq2 p q : ℕ) : ℝ) := by
  have := norm_add_mul_I (p : ℝ) (q : ℝ)
  push_cast at this
  rw [this]
  congr 1
  show _ = ((p * p + q * q : ℕ) : ℝ)
  push_cast
  ring

theorem dir_eq (p q : ℕ) : dir p q =
    (((Real.sqrt ((sq2 p q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * I) := by
  unfold dir ph
  rw [norm_dir_aux, div_eq_inv_mul]
  push_cast
  rfl

theorem dir_dot (p q p' q' : ℕ) : (dir p' q' * conj (dir p q)).re =
    ((p * p' + q * q' : ℕ) : ℝ) / Real.sqrt ((sq2 p q * sq2 p' q' : ℕ) : ℝ) := by
  rw [dir_eq, dir_eq]
  simp only [map_mul, map_add, conj_ofReal, conj_I, mul_im, mul_re, add_im, add_re, ofReal_re,
    ofReal_im, I_re, I_im, neg_re, neg_im]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv]
  ring

theorem dir_im_sq (p q : ℕ) : (dir p q).im ^ 2 = ((q * q : ℕ) : ℝ) / ((sq2 p q : ℕ) : ℝ) := by
  rw [dir_eq]
  simp only [mul_im, add_im, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_re]
  have h : (Real.sqrt ((sq2 p q : ℕ) : ℝ))⁻¹ ^ 2 = ((sq2 p q : ℕ) : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_eq_mul_inv, ← h]
  push_cast
  ring

theorem two_mul_le_sqrt {K Y : ℝ} (hK : 0 < K) : 2 * Y * Real.sqrt K ≤ Y * Y + K := by
  have h := Real.mul_self_sqrt hK.le
  nlinarith [sq_nonneg (Y - Real.sqrt K)]

theorem lowN_le {p q s p' q' s' : ℕ} (h : 0 < sq2 p q * sq2 p' q') :
    ((lowN p q s p' q' s' : ℕ) : ℝ) ≤ scl * (dir p' q' * conj (dir p q)).re := by
  rw [dir_dot]
  have hK : (0 : ℝ) < ((sq2 p q * sq2 p' q' : ℕ) : ℝ) := Nat.cast_pos.mpr h
  have hs := Real.sqrt_pos.mpr hK
  refine (Nat.cast_div_le (m := scl * (p * p' + q * q') * (2 * (s * s')))
    (n := s * s' * (s * s') + sq2 p q * sq2 p' q')).trans ?_
  have hD : (0 : ℝ) < ((s * s' * (s * s') + sq2 p q * sq2 p' q' : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hD]
  have key := two_mul_le_sqrt (Y := ((s * s' : ℕ) : ℝ)) hK
  have hn : (0 : ℝ) ≤ (scl : ℝ) * ((p * p' + q * q' : ℕ) : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left key (div_nonneg hn hs.le)
  have e : (scl : ℝ) * ((p * p' + q * q' : ℕ) : ℝ) / Real.sqrt ((sq2 p q * sq2 p' q' : ℕ) : ℝ) *
      (2 * ((s * s' : ℕ) : ℝ) * Real.sqrt ((sq2 p q * sq2 p' q' : ℕ) : ℝ)) =
      ((scl * (p * p' + q * q') * (2 * (s * s')) : ℕ) : ℝ) := by
    field_simp
    push_cast
    ring
  rw [e] at h2
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem newton_pos (K y t : ℕ) : 0 < newton K y (t + 1) := Nat.succ_pos _

theorem le_succ_div_mul {a b : ℕ} (hb : 0 < b) : a ≤ Nat.succ (Nat.div a b) * b := by
  rw [Nat.mul_comm]
  exact (Nat.lt_mul_div_succ a hb).le

theorem uppY_ge {m K Y : ℕ} (hK : 0 < K) (hY : 0 < Y) :
    (scl : ℝ) * ((m : ℝ) / Real.sqrt (K : ℝ)) ≤ ((uppY m K Y : ℕ) : ℝ) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hY' : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hs := Real.sqrt_pos.mpr hK'
  have h1 : ((scl * m * (K + Y * Y) : ℕ) : ℝ) / ((2 * Y * K : ℕ) : ℝ) ≤ ((uppY m K Y : ℕ) : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by positivity)), ← Nat.cast_mul]
    exact Nat.cast_le.mpr (le_succ_div_mul (Nat.mul_pos (Nat.mul_pos two_pos hY) hK))
  refine le_trans ?_ h1
  rw [le_div_iff₀ (Nat.cast_pos.mpr (by positivity))]
  have key := two_mul_le_sqrt (Y := (Y : ℝ)) hK'
  have hn : (0 : ℝ) ≤ (scl : ℝ) * (m : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left key hn
  have e : (scl : ℝ) * ((m : ℝ) / Real.sqrt (K : ℝ)) * ((2 * Y * K : ℕ) : ℝ) =
      (scl : ℝ) * (m : ℝ) * (2 * (Y : ℝ) * Real.sqrt (K : ℝ)) := by
    have h3 : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK'.le).symm
    push_cast
    rw [div_eq_mul_inv]
    nth_rewrite 2 [h3]
    field_simp
  rw [e]
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem uppN_ge {p q p' q' : ℕ} (h : 0 < sq2 p q * sq2 p' q') :
    (scl : ℝ) * (dir p' q' * conj (dir p q)).re ≤ ((uppN p q p' q' : ℕ) : ℝ) := by
  rw [dir_dot]
  exact uppY_ge h (newton_pos _ _ _)

theorem sumN_cast (f : ℕ → ℕ) (n : ℕ) : ((sumN f n : ℕ) : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← Nat.cast_add]
    rfl

/-! ### The patch -/

section
variable (n : ℕ) (tab : ℕ → ℕ)

theorem ent_lt (i k : ℕ) : ent tab i k < 2147483648 := Nat.mod_lt _ (by norm_num)

theorem px_pos (i k : ℕ) : 0 < px n tab i k := by
  unfold px
  cases inTab n i k
  · exact Nat.mul_pos (Nat.succ_pos _) (by norm_num)
  · have h := ent_lt tab i k
    have : ent tab i k * ent tab i k < 2147483648 * 2147483648 := Nat.mul_lt_mul'' h h
    exact Nat.sub_pos_of_lt (this.trans (by norm_num))

theorem sq2_pos {p : ℕ} (h : 0 < p) (q : ℕ) : 0 < sq2 p q :=
  Nat.add_pos_left (Nat.mul_pos h h) _

/-- The patch on the octant `k ≤ i`. -/
def oct (i k : ℕ) : ℂ := dir (px n tab i k) (py n tab i k)

/-- The patch on the first quadrant. -/
def quad (i j : ℕ) : ℂ := if j ≤ i then oct n tab i j else I * conj (oct n tab j i)

/-- The patch on all offsets. -/
def patchV (a b : ℤ) : ℂ :=
  if 1 ≤ a then
    if 1 ≤ b then quad n tab (a - 1).toNat (b - 1).toNat
    else conj (quad n tab (a - 1).toNat (-b).toNat)
  else
    if 1 ≤ b then -conj (quad n tab (-a).toNat (b - 1).toNat)
    else -quad n tab (-a).toNat (-b).toNat

theorem dir_scale {c : ℕ} (hc : 0 < c) (p q : ℕ) : dir (p * c) (q * c) = dir p q := by
  unfold dir
  rw [← ph_natCast_mul hc.ne' ((p : ℂ) + (q : ℂ) * I)]
  congr 1
  push_cast
  ring

theorem dir_lx (i k : ℕ) : dir (lx i) (lx k) = latV ((i : ℤ) + 1) ((k : ℤ) + 1) := by
  show dir (Nat.succ (2 * i) * 4294967296) (Nat.succ (2 * k) * 4294967296) = _
  rw [dir_scale (by norm_num)]
  unfold dir latV
  congr 1
  push_cast
  ring

theorem oct_diag (i : ℕ) : oct n tab i i = latV ((i : ℤ) + 1) ((i : ℤ) + 1) := by
  rw [← dir_lx]
  have : inTab n i i = false := by
    unfold inTab
    rw [show Nat.blt i i = false from by
      rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.blt_eq.mp h) (lt_irrefl _)]
    rfl
  unfold oct px py
  rw [this]
  rfl

theorem oct_out {i : ℕ} (hi : n ≤ i) (k : ℕ) :
    oct n tab i k = latV ((i : ℤ) + 1) ((k : ℤ) + 1) := by
  rw [← dir_lx]
  have : inTab n i k = false := by
    unfold inTab
    rw [show Nat.blt i n = false from by
      rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.blt_eq.mp h) (not_lt.mpr hi)]
    exact Bool.and_false _
  unfold oct px py
  rw [this]
  rfl

theorem quad_swap (i j : ℕ) : quad n tab j i = I * conj (quad n tab i j) := by
  unfold quad
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h), map_mul, conj_I, conj_conj, ← mul_assoc,
      mul_neg, I_mul_I, neg_neg, one_mul]
  · subst h
    rw [ite_eq_left le_rfl, oct_diag]
    exact latV_sym.swap _ _
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le]

theorem norm_oct (i k : ℕ) : ‖oct n tab i k‖ = 1 := by
  unfold oct dir
  refine norm_ph ?_
  intro h
  have h1 := norm_dir_aux (px n tab i k) (py n tab i k)
  rw [h, norm_zero] at h1
  have h2 : (0 : ℝ) < ((sq2 (px n tab i k) (py n tab i k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (sq2_pos (px_pos n tab i k) _)
  exact absurd h1 (Real.sqrt_pos.mpr h2).ne

theorem norm_quad (i j : ℕ) : ‖quad n tab i j‖ = 1 := by
  unfold quad
  split
  · exact norm_oct n tab i j
  · rw [norm_mul, norm_I, norm_conj, norm_oct, one_mul]

theorem quad_out {i j : ℕ} (h : n ≤ i ∨ n ≤ j) :
    quad n tab i j = latV ((i : ℤ) + 1) ((j : ℤ) + 1) := by
  unfold quad
  split
  · exact oct_out n tab (by omega) j
  · rw [oct_out n tab (by omega) i]
    exact (latV_sym.swap _ _).symm

theorem patchV_sym : SquareSym (patchV n tab) where
  unit a b := by
    unfold patchV
    split <;> split <;> simp only [norm_neg, norm_conj, norm_quad]
  reflA a b := by
    unfold patchV
    by_cases ha : 1 ≤ a
    · have h1 : ¬(1 ≤ 1 - a) := by omega
      have h2 : (-(1 - a)).toNat = (a - 1).toNat := by congr 1; ring
      simp only [ha, h1, h2, ite_true, ite_false]
      split <;> simp
    · have h1 : 1 ≤ 1 - a := by omega
      have h2 : (1 - a - 1).toNat = (-a).toNat := by congr 1; ring
      simp only [ha, h1, h2, ite_true, ite_false]
      split <;> simp
  reflB a b := by
    unfold patchV
    by_cases hb : 1 ≤ b
    · have h1 : ¬(1 ≤ 1 - b) := by omega
      have h2 : (-(1 - b)).toNat = (b - 1).toNat := by congr 1; ring
      simp only [hb, h1, h2, ite_true, ite_false]
      split <;> simp
    · have h1 : 1 ≤ 1 - b := by omega
      have h2 : (1 - b - 1).toNat = (-b).toNat := by congr 1; ring
      simp only [hb, h1, h2, ite_true, ite_false]
      split <;> simp
  swap a b := by
    unfold patchV
    by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b <;> simp only [ha, hb, ite_true, ite_false]
    · exact quad_swap _ _ _ _
    · rw [quad_swap n tab (a - 1).toNat]; simp
    · rw [quad_swap n tab (-a).toNat]; simp
    · rw [quad_swap n tab (-a).toNat]; simp

theorem patchV_quad (i j : ℕ) : patchV n tab ((i : ℤ) + 1) ((j : ℤ) + 1) = quad n tab i j := by
  unfold patchV
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 1 <;> omega

theorem patchV_out (a b : ℤ) (h : ¬InBox n a b) : patchV n tab a b = latV a b := by
  have hq : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → ¬InBox n a b → patchV n tab a b = latV a b := by
    intro a b ha hb h
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = (i : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, b = (j : ℤ) + 1 := ⟨(b - 1).toNat, by omega⟩
    rw [patchV_quad, quad_out]
    unfold InBox at h
    omega
  have hs := patchV_sym n tab
  have hl := latV_sym
  have hbox : ∀ a b, ¬InBox n a b → ¬InBox n (1 - a) b ∧ ¬InBox n a (1 - b) := by
    intro a b h
    unfold InBox at h ⊢
    omega
  by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b
  · exact hq a b ha hb h
  · have := hq a (1 - b) ha (by omega) (hbox a b h).2
    rw [hs.reflB, hl.reflB] at this
    exact (starRingEnd ℂ).injective this
  · have := hq (1 - a) b (by omega) hb (hbox a b h).1
    rw [hs.reflA, hl.reflA] at this
    exact (starRingEnd ℂ).injective (neg_injective this)
  · have := hq (1 - a) (1 - b) (by omega) (by omega) (hbox _ _ (hbox a b h).2).1
    rw [hs.reflB, hl.reflB, hs.reflA, hl.reflA] at this
    simpa using this

/-! ### One row -/

theorem rad_patch {i k : ℕ} (hk : k ≤ i) : (lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab (Nat.succ i) k) (py n tab (Nat.succ i) k) (ps n tab (Nat.succ i) k) : ℝ) ≤
    scl * rad (patchV n tab) i k := by
  have e1 := patchV_quad n tab (i + 1) k
  have e2 := patchV_quad n tab i k
  push_cast at e1
  unfold rad
  rw [e1, e2]
  unfold quad
  rw [ite_eq_left (by omega), ite_eq_left hk]
  exact lowN_le (Nat.mul_pos (sq2_pos (px_pos _ _ _ _) _) (sq2_pos (px_pos _ _ _ _) _))

theorem tan_patch {i k : ℕ} (hk : k < i) : (lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab i (Nat.succ k)) (py n tab i (Nat.succ k)) (ps n tab i (Nat.succ k)) : ℝ) ≤
    scl * tan (patchV n tab) i k := by
  have e1 := patchV_quad n tab i (k + 1)
  have e2 := patchV_quad n tab i k
  push_cast at e1
  unfold tan
  rw [e1, e2]
  unfold quad
  rw [ite_eq_left (by omega), ite_eq_left hk.le]
  exact lowN_le (Nat.mul_pos (sq2_pos (px_pos _ _ _ _) _) (sq2_pos (px_pos _ _ _ _) _))

theorem lx_pos (i : ℕ) : 0 < lx i := Nat.mul_pos (Nat.succ_pos _) (by norm_num)

theorem rad_lat (i k : ℕ) :
    scl * rad latV i k ≤ (uppN (lx i) (lx k) (lx (Nat.succ i)) (lx k) : ℝ) := by
  have e1 := dir_lx (i + 1) k
  push_cast at e1
  unfold rad
  rw [← e1, ← dir_lx]
  exact uppN_ge (Nat.mul_pos (sq2_pos (lx_pos _) _) (sq2_pos (lx_pos _) _))

theorem tan_lat (i k : ℕ) :
    scl * tan latV i k ≤ (uppN (lx i) (lx k) (lx i) (lx (Nat.succ k)) : ℝ) := by
  have e1 := dir_lx i (k + 1)
  push_cast at e1
  unfold tan
  rw [← e1, ← dir_lx]
  exact uppN_ge (Nat.mul_pos (sq2_pos (lx_pos _) _) (sq2_pos (lx_pos _) _))

/-- **Row bound.** -/
theorem rowGain_ge (i : ℕ) :
    (lowRow n tab i : ℝ) - (uppRow n tab i : ℝ) ≤ scl * rowGain latV (patchV n tab) i := by
  have h1 : ((Nat.div (Nat.mul scl (Nat.mul (lx 0) (lx 0))) (sq2 (lx i) (lx 0)) : ℕ) : ℝ) ≤
      scl * (latV ((i : ℤ) + 1) 1).im ^ 2 := by
    have e := dir_lx i 0
    norm_num at e
    rw [← e, dir_im_sq, ← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  have h2 : scl * (patchV n tab ((i : ℤ) + 1) 1).im ^ 2 ≤
      ((Nat.succ (Nat.div (Nat.mul scl (Nat.mul (py n tab i 0) (py n tab i 0)))
        (sq2 (px n tab i 0) (py n tab i 0))) : ℕ) : ℝ) := by
    have e := patchV_quad n tab i 0
    norm_num at e
    rw [e]
    unfold quad
    rw [ite_eq_left (Nat.zero_le _)]
    unfold oct
    have hp := sq2_pos (px_pos n tab i 0) (py n tab i 0)
    rw [dir_im_sq, ← mul_div_assoc, ← Nat.cast_mul, div_le_iff₀ (Nat.cast_pos.mpr hp),
      ← Nat.cast_mul]
    exact Nat.cast_le.mpr (le_succ_div_mul hp)
  have h3 : ((sumN (fun k => lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab (Nat.succ i) k) (py n tab (Nat.succ i) k) (ps n tab (Nat.succ i) k))
        (Nat.succ i) : ℕ) : ℝ) ≤ scl * ∑ k ∈ range (i + 1), rad (patchV n tab) i k := by
    rw [sumN_cast, mul_sum]
    exact sum_le_sum fun k hk => rad_patch n tab (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have h4 : ((sumN (fun k => lowN (px n tab i k) (py n tab i k) (ps n tab i k)
      (px n tab i (Nat.succ k)) (py n tab i (Nat.succ k)) (ps n tab i (Nat.succ k))) i : ℕ) : ℝ) ≤
      scl * ∑ k ∈ range i, tan (patchV n tab) i k := by
    rw [sumN_cast, mul_sum]
    exact sum_le_sum fun k hk => tan_patch n tab (mem_range.mp hk)
  have h5 : scl * ∑ k ∈ range (i + 1), rad latV i k ≤
      ((sumN (fun k => uppN (lx i) (lx k) (lx (Nat.succ i)) (lx k)) (Nat.succ i) : ℕ) : ℝ) := by
    rw [sumN_cast, mul_sum]
    exact sum_le_sum fun k _ => rad_lat i k
  have h6 : scl * ∑ k ∈ range i, tan latV i k ≤
      ((sumN (fun k => uppN (lx i) (lx k) (lx i) (lx (Nat.succ k))) i : ℕ) : ℝ) := by
    rw [sumN_cast, mul_sum]
    exact sum_le_sum fun k _ => tan_lat i k
  have e1 : (lowRow n tab i : ℝ) = _ := (Nat.cast_add _ _).trans (congrArg (· + _) (Nat.cast_add _ _))
  have e2 : (uppRow n tab i : ℝ) = _ := (Nat.cast_add _ _).trans (congrArg (· + _) (Nat.cast_add _ _))
  rw [e1, e2]
  unfold rowGain
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith

end

end FHG
