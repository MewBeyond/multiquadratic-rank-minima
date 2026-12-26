import Minima.Cover
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fibres, parity costs and the exact rank formula
-/

open Finset
open scoped Classical

namespace Minima
noncomputable section

variable {D B : Type} [AddCommGroup D] [AddCommGroup B]
    {V : Finset D} {T : Finset B}

def zeroFibre (π : D →+ B) (V : Finset D) := active (fun d => π d = 0) V

@[simp] theorem mem_zeroFibre {π : D →+ B} {d : D} :
    d ∈ zeroFibre π V ↔ d ∈ V ∧ π d = 0 := mem_active

theorem plane_zeroFibre (π : D →+ B) (hv : Plane V) : Plane (zeroFibre π V) := by
  refine ⟨mem_zeroFibre.mpr ⟨hv.zero, map_zero π⟩, ?_⟩
  intro x y hx hy
  obtain ⟨hx,ex⟩ := mem_zeroFibre.mp hx
  obtain ⟨hy,ey⟩ := mem_zeroFibre.mp hy
  exact mem_zeroFibre.mpr ⟨hv.add hx hy, by rw [map_add, ex, ey, zero_add]⟩

theorem fibre_size [Binary D] [DecidableEq B] (π : D →+ B) (hv : Plane V) :
    V.card = (zeroFibre π V).card * (V.image π).card := by
  classical
  have hf : ∀ b ∈ V.image π, (V.filter (fun d => π d = b)).card =
      (zeroFibre π V).card := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    have eq : V.filter (fun d => π d = π x) = shift x (zeroFibre π V) := by
      ext y
      rw [mem_filter, in_shift]
      constructor
      · rintro ⟨hy, e⟩
        refine ⟨x + y, mem_zeroFibre.mpr ⟨hv.add hx hy, ?_⟩, twice_left _ _⟩
        rw [map_add, e, ← map_add, Binary.twice, map_zero]
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hz, ez⟩ := mem_zeroFibre.mp hz
        exact ⟨hv.add hx hz, by rw [map_add, ez, add_zero]⟩
    rw [eq, card_shift]
  calc
    V.card = ∑ b ∈ V.image π, (V.filter (fun d => π d = b)).card :=
      card_eq_sum_card_image π V
    _ = ∑ _b ∈ V.image π, (zeroFibre π V).card := sum_congr rfl hf
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

omit [AddCommGroup D] in
theorem active_cost {p : D → Prop} (r : D → ℕ)
    (hp : ∀ d ∈ V, p d → 1 ≤ r d) :
    (active p V).card ≤ ∑ d ∈ V, r d := by
  calc
    _ = ∑ _d ∈ active p V, 1 := by simp
    _ ≤ ∑ d ∈ active p V, r d := sum_le_sum fun d hd =>
      hp d (mem_active.mp hd).1 (mem_active.mp hd).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (active_le p V) (fun _ _ _ => Nat.zero_le _)

theorem cost_base (hv : Plane V) {p : D → Prop} (h0 : p 0) (r : D → ℕ)
    (hp : ∀ d ∈ V, p d → 1 ≤ r d) :
    r 0 + (active p V).card ≤ (∑ d ∈ V, r d) + 1 := by
  classical
  have h := active_cost (V := V.erase 0) (p := p) r
    (fun d hd => hp d (mem_erase.mp hd).2)
  have eq : active p (V.erase 0) = (active p V).erase 0 := by
    ext x; simp [and_assoc]
  rw [eq, card_erase_of_mem (mem_active.mpr ⟨hv.zero, h0⟩)] at h
  have s := add_sum_erase V r hv.zero
  omega

theorem exact_cost (hv : Plane V) {p : D → Prop} (h0 : p 0) (r : D → ℕ)
    (hp : ∀ d ∈ V, d ≠ 0 → r d = if p d then 1 else 0) :
    (∑ d ∈ V, r d) + 1 = r 0 + (active p V).card := by
  classical
  let t : D → ℕ := fun d => if p d then 1 else 0
  have h : ∑ d ∈ V.erase 0, r d = ∑ d ∈ V.erase 0, t d := by
    apply sum_congr rfl
    intro d hd
    exact hp d (mem_erase.mp hd).2 (mem_erase.mp hd).1
  have hs : (active p V).card = ∑ d ∈ V, t d := by
    simp only [active, t, card_filter]
  have hz : t 0 = 1 := if_pos h0
  rw [hs, ← add_sum_erase V r hv.zero, ← add_sum_erase V t hv.zero, hz, h]
  omega

theorem even_cost (hv : Plane V) (r : D → ℕ)
    (hp : ∀ d ∈ V, d ≠ 0 → r d = 0) : ∑ d ∈ V, r d = r 0 :=
  sum_eq_single_of_mem 0 hv.zero hp

theorem rank_lower [Binary D] (π : D →+ B) {hit : B → Prop}
    {U : Finset B} (hz : hit 0) (ht : Optimal hit U T)
    (hv : Plane V) (hu : ∀ x ∈ V, π x ∈ U)
    (r : D → ℕ) (hp : ∀ d ∈ V, hit (π d) → 1 ≤ r d) :
    V.card + r 0 * min V.card T.card ≤ ((∑ d ∈ V, r d) + 1) * min V.card T.card := by
  have h := lower π hz ht hv hu
  have hz' : (hit ∘ π) 0 := by simpa using hz
  have hi := Nat.mul_le_mul_right (min V.card T.card) (cost_base hv hz' r hp)
  rw [Nat.add_mul, Nat.add_comm (r 0 * _)] at hi
  exact (Nat.add_le_add_right h _).trans hi

end
end Minima
