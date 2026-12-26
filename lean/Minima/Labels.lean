import Minima.Fibres
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Prime labellings

Primes dividing a given squarefree radical are separated into those
seen by a fixed nontrivial character and those it misses. Each list
is indexed in increasing order.
-/

open Finset
open scoped Classical
namespace Minima.Count
noncomputable section

variable {X : Type} [AddCommGroup X] [Binary X] [Fintype X]
    {l : ℕ}

def fibre (χ : X →+ Bit) (b : Bit) := univ.filter fun x => χ x = b

theorem halves (χ : X →+ Bit) (hχ : χ ≠ 0) (hl : Fintype.card X = 2*l) :
    (fibre χ 1).card = l ∧ ((fibre χ 0).erase 0).card = l-1 := by
  classical
  have h : ∃ a, χ a ≠ 0 := by
    by_contra! he
    exact hχ (AddMonoidHom.ext he)
  obtain ⟨a,ha⟩ := h
  have h1 : χ a = 1 := (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) _ ha
  have h0 : 0 ∈ fibre χ 0 := mem_filter.mpr ⟨mem_univ _, map_zero _⟩
  have im : univ.image χ = univ := by
    apply eq_univ_of_forall
    intro b
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) b with rfl | rfl
    · exact mem_image.mpr ⟨0, mem_univ _, map_zero _⟩
    · exact mem_image.mpr ⟨a, mem_univ _, h1⟩
  have hp : Plane (univ : Finset X) := ⟨mem_univ _,fun _ _ => mem_univ _⟩
  have hs := fibre_size χ hp
  rw [im, card_univ,card_univ,ZMod.card,hl] at hs
  have e0 : (fibre χ 0).card = l := by
    have eq : fibre χ 0 = zeroFibre χ univ := by ext y; simp [fibre]
    rw [eq]
    omega
  have eq : fibre χ 1 = shift a (fibre χ 0) := by
    ext y
    constructor
    · intro hy
      refine in_shift.mpr ⟨a+y,mem_filter.mpr ⟨mem_univ _,?_⟩,twice_left _ _⟩
      rw [map_add,h1,(mem_filter.mp hy).2,Binary.twice]
    · intro hy
      obtain ⟨v,hv,rfl⟩ := in_shift.mp hy
      exact mem_filter.mpr ⟨mem_univ _, by rw [map_add,h1,(mem_filter.mp hv).2,add_zero]⟩
  rw [eq,card_shift,card_erase_of_mem h0,e0]
  exact ⟨rfl,rfl⟩

def labels (χ : X →+ Bit) (k j : ℕ) : ℕ :=
  Fintype.card ((Fin k → ↥(fibre χ 1)) × (Fin j → ↥((fibre χ 0).erase 0)))

theorem label_card (χ : X →+ Bit) (hχ : χ ≠ 0) (hl : Fintype.card X = 2*l) (k j : ℕ) :
    labels χ k j = l^k * (l-1)^j := by
  obtain ⟨h1,h0⟩ := halves χ hχ hl
  simp only [labels,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_coe,h1,h0]

theorem marginal (χ : X →+ Bit) (hχ : χ ≠ 0) (hl : Fintype.card X = 2*l)
    (k j : ℕ) (hp : 1 ≤ l) :
    (labels χ k j : ℝ) / (l:ℝ)^(k+j) = ((l:ℝ)-1)^j / (l:ℝ)^j := by
  rw [label_card χ hχ hl k j, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hp,Nat.cast_one,pow_add]
  have h0 : (l:ℝ) ≠ 0 := by positivity
  field_simp

end
end Minima.Count
