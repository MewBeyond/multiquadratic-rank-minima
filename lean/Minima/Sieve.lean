import Minima.Counting

/-!
# A weighted loss from a one-variable exceptional count

For the fixed degree n at least two, s is the complementary radical.
The first sum below is bounded by Mertens' estimate. The second is
o(main) because the complementary label weight is at most one.
-/

open Finset
namespace Minima.Count
noncomputable section

def Negligible (f main : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ y ≥ N, f y ≤ ε * main y

theorem truncate (B : ℕ → ℝ) (hle : ∀ u, B u ≤ u)
    (h : Negligible B (fun n => n)) {δ : ℝ} (hd : 0 < δ) :
    ∃ Z : ℕ, ∀ u : ℕ, B u ≤ δ * u + Z := by
  obtain ⟨Z,hZ⟩ := h δ hd
  refine ⟨Z,?_⟩
  intro u
  by_cases hh : Z ≤ u
  · exact (hZ u hh).trans (le_add_of_nonneg_right (by positivity))
  · have h' : (u:ℝ) ≤ Z := by exact_mod_cast (le_of_not_ge hh : u ≤ Z)
    exact (hle u).trans (h'.trans (le_add_of_nonneg_left (by positivity)))

theorem convolution {I : Type} (s : ℕ → Finset I) (w : ℕ → I → ℝ)
    (height : ℕ → I → ℕ) (B main : ℕ → ℝ) (hw : ∀ y, ∀ i ∈ s y, 0 ≤ w y i)
    (hle : ∀ u, B u ≤ u)
    (h : Negligible B (fun n => n))
    (h0 : Negligible (fun y => ∑ i ∈ s y, w y i) main)
    {C : ℝ} (hc : 0 < C)
    (h1 : ∀ y, (∑ i ∈ s y, w y i * (height y i:ℝ)) ≤ C * main y) :
    Negligible (fun y => ∑ i ∈ s y, w y i * B (height y i)) main := by
  intro ε he
  let δ := ε/(2*C)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Z,hZ⟩ := truncate B hle h hd
  let r := ε/(2*((Z:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N,hN⟩ := h0 r hr
  refine ⟨N,?_⟩
  intro y hy
  have ha : δ*(C*main y)=ε*main y/2 := by dsimp [δ]; field_simp
  have hb : ((Z:ℝ)+1)*(r*main y)=ε*main y/2 := by
    dsimp [r]
    have : 0 < (Z:ℝ)+1 := by positivity
    field_simp
  calc
    _ ≤ ∑ i ∈ s y, (δ * (w y i * height y i) + (Z:ℝ) * w y i) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hZ (height y i)) (hw y i hi)).trans (by linarith)
    _ = δ * (∑ i ∈ s y, w y i * height y i) + (Z:ℝ) * (∑ i ∈ s y, w y i) := by
      rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ δ*(C*main y)+((Z:ℝ)+1)*(r*main y) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (h1 y) hd.le)
        (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
          (hN y hy) (sum_nonneg (hw y)) (by positivity))
    _ = ε * main y := by rw [ha,hb]; ring

end
end Minima.Count
