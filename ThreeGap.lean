/-
# The three-gap theorem (Steinhaus, 1957; Sós, Świerczkowski, Surányi)

Place the points `0, α, 2α, …, (N-1)α` on a circle of circumference 1.
However many points you place, the gaps between neighbours take at most
three lengths; when there are three, the largest is the sum of the other two.

A sunflower places its seeds this way, with `α` the golden angle.

Formulation. `F α d` is the clockwise distance from point `i` to point `i + d`,
namely `fract (d·α)`. The gap after point `i` is attained at its clockwise
neighbour `j`: the `j ≠ i` minimising `F α (j - i)`. We prove that some `j`
attains the minimum and that its distance is one of `g₁`, `g₂`, `g₁ + g₂`,
where `g₁, g₂` depend only on `α` and `N`.
-/
import Mathlib

namespace ThreeGap

/-- Clockwise distance on the unit circle travelled by `d` steps of `α`. -/
noncomputable def F (α : ℝ) (d : ℤ) : ℝ := Int.fract ((d : ℝ) * α)

variable {α : ℝ}

lemma F_nonneg (d : ℤ) : 0 ≤ F α d := Int.fract_nonneg _

lemma F_lt_one (d : ℤ) : F α d < 1 := Int.fract_lt_one _

lemma F_ne_zero (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) : F α d ≠ 0 := by
  intro h
  unfold F at h
  rw [Int.fract_eq_iff] at h
  obtain ⟨-, -, z, hz⟩ := h
  apply hα
  refine ⟨(z : ℚ) / d, ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hd']
  linear_combination -hz

lemma F_pos (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) : 0 < F α d :=
  lt_of_le_of_ne (F_nonneg d) (Ne.symm (F_ne_zero hα hd))

lemma F_sub (x y : ℤ) (h : F α y ≤ F α x) : F α (x - y) = F α x - F α y := by
  unfold F at *
  rw [Int.fract_eq_iff]
  refine ⟨by linarith,
    by linarith [Int.fract_lt_one ((x : ℝ) * α), Int.fract_nonneg ((y : ℝ) * α)],
    ⌊(x : ℝ) * α⌋ - ⌊(y : ℝ) * α⌋, ?_⟩
  simp only [Int.fract]
  push_cast
  ring

lemma F_add (x y : ℤ) (h : F α x + F α y < 1) : F α (x + y) = F α x + F α y := by
  unfold F at *
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Int.fract_nonneg ((x : ℝ) * α), Int.fract_nonneg ((y : ℝ) * α)],
    h, ⌊(x : ℝ) * α⌋ + ⌊(y : ℝ) * α⌋, ?_⟩
  simp only [Int.fract]
  push_cast
  ring

lemma F_neg (hα : Irrational α) {x : ℤ} (hx : x ≠ 0) : F α (-x) = 1 - F α x := by
  unfold F
  rw [Int.cast_neg, neg_mul]
  exact Int.fract_neg (F_ne_zero hα hx)

lemma F_inj (hα : Irrational α) {x y : ℤ} (h : F α x = F α y) : x = y := by
  by_contra hne
  have h' := F_sub (α := α) x y h.ge
  rw [h, sub_self] at h'
  exact F_ne_zero hα (sub_ne_zero.mpr hne) h'

/-- **The three-gap theorem.** For irrational `α` and `N ≥ 2` points `kα mod 1`
(`k < N`), every point's gap to its clockwise neighbour is `g₁`, `g₂` or `g₁ + g₂`. -/
theorem three_gap (hα : Irrational α) (N : ℕ) (hN : 2 ≤ N) :
    ∃ g₁ g₂ : ℝ, 0 < g₁ ∧ 0 < g₂ ∧
      ∀ i < N, ∃ j < N, j ≠ i ∧
        (F α ((j : ℤ) - i) = g₁ ∨ F α ((j : ℤ) - i) = g₂ ∨
          F α ((j : ℤ) - i) = g₁ + g₂) ∧
        ∀ k < N, k ≠ i → F α ((j : ℤ) - i) ≤ F α ((k : ℤ) - i) := by
  set S : Finset ℕ := Finset.Icc 1 (N - 1) with hS
  have memS : ∀ d : ℕ, d ∈ S ↔ 1 ≤ d ∧ d ≤ N - 1 := fun d => by simp [hS]
  have hSne : S.Nonempty := ⟨1, (memS 1).2 ⟨le_rfl, by omega⟩⟩
  -- `a`: the step landing closest after the start; `b`: closest before it.
  obtain ⟨a, haS, ha⟩ := S.exists_min_image (fun d : ℕ => F α d) hSne
  obtain ⟨b, hbS, hb⟩ := S.exists_max_image (fun d : ℕ => F α d) hSne
  rw [memS] at haS hbS
  have hmin : ∀ d : ℤ, 1 ≤ d → d ≤ (N : ℤ) - 1 → F α a ≤ F α d := by
    intro d h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ d)
    exact ha n ((memS n).2 ⟨by omega, by omega⟩)
  have hmax : ∀ d : ℤ, 1 ≤ d → d ≤ (N : ℤ) - 1 → F α d ≤ F α b := by
    intro d h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ d)
    exact hb n ((memS n).2 ⟨by omega, by omega⟩)
  have hnegb := F_neg hα (show (b : ℤ) ≠ 0 by omega)
  refine ⟨F α a, 1 - F α b, F_pos hα (by omega), sub_pos.2 (F_lt_one _), ?_⟩
  intro i hi
  by_cases hA : i + a < N
  · -- Case 1: the neighbour is `i + a`, gap `g₁`.
    have hj : ((i + a : ℕ) : ℤ) - i = a := by omega
    refine ⟨i + a, hA, by omega, Or.inl (by rw [hj]), ?_⟩
    intro k hk hki
    rw [hj]
    refine le_of_not_gt fun hlt => ?_
    rcases lt_or_gt_of_ne (show ((k : ℤ) - i) ≠ 0 by omega) with hneg | hpos
    · have h1 := F_sub (α := α) (a : ℤ) ((k : ℤ) - i) hlt.le
      have h2 := hmin ((a : ℤ) - ((k : ℤ) - i)) (by omega) (by omega)
      have h3 := F_pos hα (show ((k : ℤ) - i) ≠ 0 by omega)
      linarith
    · have := hmin ((k : ℤ) - i) (by omega) (by omega)
      linarith
  · by_cases hB : b ≤ i
    · -- Case 2: the neighbour is `i - b`, gap `g₂`.
      have hj : ((i - b : ℕ) : ℤ) - i = -(b : ℤ) := by omega
      refine ⟨i - b, by omega, by omega, Or.inr (Or.inl (by rw [hj, hnegb])), ?_⟩
      intro k hk hki
      rw [hj, hnegb]
      refine le_of_not_gt fun hlt => ?_
      rcases lt_or_gt_of_ne (show ((k : ℤ) - i) ≠ 0 by omega) with hneg | hpos
      · have h1 := hmax (-((k : ℤ) - i)) (by omega) (by omega)
        have h2 := F_neg hα (show (-((k : ℤ) - i)) ≠ 0 by omega)
        rw [neg_neg] at h2
        linarith
      · have h3 := F_pos hα (show ((k : ℤ) - i) ≠ 0 by omega)
        have h1 := F_add (α := α) ((k : ℤ) - i) b (by linarith)
        have h2 := hmax (((k : ℤ) - i) + b) (by omega) (by omega)
        linarith
    · -- Case 3: the neighbour is `i + a - b`, gap `g₁ + g₂`.
      have hab : a ≠ b := by
        intro hab
        rcases (show N = 2 ∨ 3 ≤ N by omega) with h2 | h3
        · omega
        · have e1 : F α (1 : ℤ) = F α a :=
            le_antisymm (by rw [hab]; exact hmax 1 (by omega) (by omega))
              (hmin 1 (by omega) (by omega))
          have e2 : F α (2 : ℤ) = F α a :=
            le_antisymm (by rw [hab]; exact hmax 2 (by omega) (by omega))
              (hmin 2 (by omega) (by omega))
          have := F_inj hα e1
          have := F_inj hα e2
          omega
      have hFab : F α a < F α b :=
        lt_of_le_of_ne (hmin b (by omega) (by omega))
          (fun h => hab (by exact_mod_cast F_inj hα h))
      have hval : F α ((a : ℤ) + -(b : ℤ)) = F α a + (1 - F α b) := by
        rw [F_add (α := α) (a : ℤ) (-(b : ℤ)) (by rw [hnegb]; linarith), hnegb]
      have hj : ((i + a - b : ℕ) : ℤ) - i = (a : ℤ) + -(b : ℤ) := by omega
      refine ⟨i + a - b, by omega, by omega, Or.inr (Or.inr (by rw [hj, hval])), ?_⟩
      intro k hk hki
      rw [hj, hval]
      refine le_of_not_gt fun hlt => ?_
      rcases lt_or_gt_of_ne (show ((k : ℤ) - i) ≠ 0 by omega) with hneg | hpos
      · have h1 := hmax (-((k : ℤ) - i)) (by omega) (by omega)
        have h2 := F_neg hα (show (-((k : ℤ) - i)) ≠ 0 by omega)
        rw [neg_neg] at h2
        have h3 := F_sub (α := α) ((k : ℤ) - i) (-(b : ℤ)) (by rw [hnegb]; linarith)
        have h4 := hmin (((k : ℤ) - i) - -(b : ℤ)) (by omega) (by omega)
        rw [hnegb] at h3
        linarith
      · have h1 := hmin ((k : ℤ) - i) (by omega) (by omega)
        have h3 := F_sub (α := α) ((k : ℤ) - i) (a : ℤ) h1
        have h2 := F_neg hα (show ((k : ℤ) - i) - a ≠ 0 by omega)
        have h4 := hmax (-(((k : ℤ) - i) - a)) (by omega) (by omega)
        linarith

end ThreeGap

#print axioms ThreeGap.three_gap
