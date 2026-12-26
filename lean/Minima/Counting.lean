import Minima.Labels
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting fields by discriminant

Two moment estimates imply positive mass in a fixed upper tail. A finite
union bound then deletes the exceptional labels. A lower bound on reciprocal
weight gives an unweighted count of distinct images.
-/

open Finset
open scoped Classical
namespace Minima.Count
noncomputable section

variable {Ω I K : Type} {s : Finset Ω} {w z : Ω → ℝ}
    {U T B L : ℝ}

def mass (s : Finset Ω) (w : Ω → ℝ) (p : Ω → Prop) :=
  ∑ x ∈ s, if p x then w x else 0

theorem tilt (hw : ∀ x ∈ s, 0 ≤ w x) (hb : 0 < B)
    (h1 : T * (∑ x ∈ s, w x) + U ≤ ∑ x ∈ s, w x * z x)
    (h2 : ∑ x ∈ s, w x * z x ^ 2 ≤ B * U)
    (ht : 0 ≤ T) :
    U ≤ B * mass s w (fun x => T < z x) := by
  have h : 2*B*(∑ x ∈ s, w x*z x) ≤
      2*B*(T*(∑ x ∈ s, w x)) + (∑ x ∈ s, w x*z x^2) +
        B^2*mass s w (fun x => T < z x) := by
    unfold mass
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases he : T < z x
    · rw [if_pos he]
      nlinarith only [mul_nonneg (hw x hx) (sq_nonneg (z x - B)),
        mul_nonneg hb.le (mul_nonneg ht (hw x hx))]
    · rw [if_neg he]
      nlinarith only [mul_nonneg (hw x hx) (sq_nonneg (z x)),
        mul_nonneg hb.le (mul_nonneg (hw x hx) (sub_nonneg.mpr (le_of_not_gt he)))]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*B by positivity), h2]

theorem union_bound (r : Finset I) (bad : I → Ω → Prop) (hw : ∀ x ∈ s, 0 ≤ w x) :
    mass s w (fun x => ∃ i ∈ r, bad i x) ≤ ∑ i ∈ r, mass s w (bad i) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have hn : ∀ i ∈ r, 0 ≤ if bad i x then w x else 0 :=
    fun _ _ => by split <;> first | exact hw x hx | exact le_rfl
  split
  next h =>
    obtain ⟨i,hi,hb⟩ := h
    exact (if_pos hb : (if bad i x then w x else 0) = w x).ge.trans
      (single_le_sum hn hi)
  next => exact sum_nonneg hn

theorem retain (hw : ∀ x ∈ s, 0 ≤ w x) (p q : Ω → Prop) :
    mass s w p ≤ mass s w q + mass s w (fun x => p x ∧ ¬ q x) := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp,hq,hw x hx]

theorem unweight (good : Ω → Prop) {fields : Finset K} (map : Ω → K)
    (inject : Set.InjOn map (s.filter good))
    (lands : ∀ x ∈ s, good x → map x ∈ fields)
    (light : ∀ x ∈ s, good x → L * w x ≤ 1) :
    L * mass s w good ≤ fields.card := by
  classical
  have hi : (s.filter good).image map ⊆ fields := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact lands _ (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hc := card_le_card hi
  rw [card_image_iff.mpr inject] at hc
  unfold mass
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ _x ∈ s.filter good, (1:ℝ) := sum_le_sum (fun x hx =>
          light x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    _ = ((s.filter good).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

def survives (r : Finset I) (bad : I → Ω → Prop) (z : Ω → ℝ) (T : ℝ) (x : Ω) :=
  T < z x ∧ ¬ ∃ i ∈ r, bad i x

/-- Finite estimates for one height. The two tilted moments are the
Euler-product estimates. The only loss input is the sum of the separate
bad-row masses. No joint density or lower bound for a good set is assumed. -/
structure Data (fields : Finset K) (s : Finset Ω) (r : Finset I)
    (w z : Ω → ℝ) (bad : I → Ω → Prop) (map : Ω → K) (U T B L : ℝ) : Prop where
  weights : ∀ x ∈ s, 0 ≤ w x
  positive : 0 < B
  tail : 0 ≤ T
  bonus : 0 ≤ L
  first : T * (∑ x ∈ s, w x) + U ≤ ∑ x ∈ s, w x * z x
  second : ∑ x ∈ s, w x * z x ^ 2 ≤ B * U
  lost : 2 * B * (∑ i ∈ r, mass s w (bad i)) ≤ U
  inject : Set.InjOn map (s.filter (survives r bad z T))
  lands : ∀ x ∈ s, survives r bad z T x → map x ∈ fields
  light : ∀ x ∈ s, survives r bad z T x → L * w x ≤ 1

variable {fields : Finset K} {r : Finset I} {bad : I → Ω → Prop} {map : Ω → K}

theorem field_bound (H : Data fields s r w z bad map U T B L) :
    U * L ≤ 2 * B * fields.card := by
  have h1 := tilt H.weights H.positive H.first H.second H.tail
  have h2 := retain H.weights (fun x => T < z x) (fun x => ∃ i ∈ r, bad i x)
  have h3 := union_bound r bad H.weights
  have h4 := unweight (survives r bad z T) map H.inject H.lands H.light
  have hb : 0 ≤ 2 * B := by have := H.positive; positivity
  have h : U ≤ 2 * B * mass s w (survives r bad z T) := by
    unfold survives
    linarith only [h1, H.lost, mul_le_mul_of_nonneg_left h2 hb,
      mul_le_mul_of_nonneg_left h3 hb]
  linarith only [mul_le_mul_of_nonneg_right h H.bonus, mul_le_mul_of_nonneg_left h4 hb]

def Beats (f g : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ n : ℕ, ∀ x ≥ n, A * g x ≤ f x

theorem count (F : ℕ → Finset K) (S : ℕ → Finset Ω) (R : ℕ → Finset I)
    (W Z : ℕ → Ω → ℝ) (bad : ℕ → I → Ω → Prop) (key : ℕ → Ω → K)
    (main cut bonus scale : ℕ → ℝ) (hb : 0 < B)
    (h : ∃ N, ∀ x ≥ N,
      Data (F x) (S x) (R x) (W x) (Z x) (bad x) (key x) (main x) (cut x) B (bonus x))
    (hs : Beats (fun x => main x * bonus x) scale) :
    Beats (fun x => (F x).card) scale := by
  intro A ha
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := hs (2*B*A) (by positivity)
  refine ⟨max N M, ?_⟩
  intro x hx
  have le := (hM x (le_trans (le_max_right _ _) hx)).trans
    (field_bound (hN x (le_trans (le_max_left _ _) hx)))
  rw [mul_assoc (2*B)] at le
  exact le_of_mul_le_mul_left le (by positivity)

end
end Minima.Count
