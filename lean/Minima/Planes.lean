import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary planes

A plane is a finite additive subspace of a possibly infinite group of
exponent two. Working directly with its cardinal avoids choosing a basis
when passing between square classes, local data and subfields.
-/

open Finset

namespace Minima

class Binary (X : Type*) [AddCommGroup X] : Prop where
  twice : ∀ x : X, x + x = 0

attribute [simp] Binary.twice

instance : Binary (ZMod 2) where
  twice x := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

instance {ι X : Type*} [AddCommGroup X] [Binary X] : Binary (ι → X) where
  twice x := by ext i; exact Binary.twice (x i)

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

structure Plane (V : Finset X) : Prop where
  zero : 0 ∈ V
  add : ∀ {x y}, x ∈ V → y ∈ V → x + y ∈ V

theorem origin : Plane ({0} : Finset X) := by
  constructor
  · exact mem_singleton_self _
  · simp

variable {U V W : Finset X}

theorem Plane.pos (h : Plane V) : 0 < V.card := card_pos.mpr ⟨0, h.zero⟩

theorem Plane.image (h : Plane V) (f : X →+ Y) [DecidableEq Y] :
    Plane (V.image f) := by
  constructor
  · exact mem_image.mpr ⟨0, h.zero, map_zero f⟩
  · intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a + b, h.add ha hb, map_add f _ _⟩

variable [Binary X]

@[simp] theorem twice_left (x y : X) : x + (x + y) = y := by
  rw [← add_assoc, Binary.twice, zero_add]

@[simp] theorem twice_right (x y : X) : x + y + y = x := by
  rw [add_assoc, Binary.twice, add_zero]

theorem eq_of_sum_zero {x y : X} (h : x + y = 0) : x = y := by
  rw [← twice_right x y, h, zero_add]

variable [DecidableEq X]

def shift (x : X) (V : Finset X) := V.image (x + ·)

def grow (V : Finset X) (x : X) := V ∪ shift x V

omit [Binary X] in
theorem in_shift {x y : X} : y ∈ shift x V ↔ ∃ v ∈ V, x + v = y :=
  mem_image

omit [Binary X] in
theorem in_grow {x y : X} : y ∈ grow V x ↔ y ∈ V ∨ ∃ v ∈ V, x + v = y := by
  rw [grow, mem_union, in_shift]

omit [Binary X] in
theorem old_le (V : Finset X) (x : X) : V ⊆ grow V x :=
  fun _ ha => in_grow.mpr (.inl ha)

omit [Binary X] in
theorem Plane.new_mem (h : Plane V) (x : X) : x ∈ grow V x :=
  in_grow.mpr (.inr ⟨0, h.zero, add_zero _⟩)

omit [Binary X] in
theorem grow_le {x : X} (h : Plane V) (hc : U ⊆ V) (hx : x ∈ V) : grow U x ⊆ V := by
  intro z hz
  rcases in_grow.mp hz with hz | ⟨u, hu, rfl⟩
  · exact hc hz
  · exact h.add hx (hc hu)

theorem Plane.grow_closed (h : Plane V) (x : X) : Plane (grow V x) := by
  refine ⟨old_le _ _ h.zero, ?_⟩
  intro a b ha hb
  rw [in_grow] at ha hb ⊢
  rcases ha with ha | ⟨c, hc, rfl⟩ <;> rcases hb with hb | ⟨d, hd, rfl⟩
  · exact .inl (h.add ha hb)
  · exact .inr ⟨a + d, h.add ha hd, add_left_comm _ _ _⟩
  · exact .inr ⟨c + b, h.add hc hb, (add_assoc _ _ _).symm⟩
  · left
    rw [add_add_add_comm, Binary.twice, zero_add]
    exact h.add hc hd

omit [Binary X] in
theorem card_shift (x : X) (V : Finset X) : (shift x V).card = V.card := by
  exact card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem shift_disjoint (h : Plane V) {x : X} (hx : x ∉ V) : Disjoint V (shift x V) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨v, hv, rfl⟩ := in_shift.mp hb
  apply hx
  simpa only [twice_right] using h.add ha hv

theorem card_grow (h : Plane V) {x : X} (hx : x ∉ V) :
    (grow V x).card = 2 * V.card := by
  rw [grow, card_union_of_disjoint (shift_disjoint h hx), card_shift, two_mul]

omit [Binary X] in
theorem image_grow [DecidableEq Y] (f : X →+ Y) (V : Finset X) (x : X) :
    (grow V x).image f = grow (V.image f) (f x) := by
  simp [grow, shift, image_union, image_image, Function.comp_def]

theorem next_in {U V : Finset X} (hu : Plane U) (hv : Plane V)
    (hi : U ⊆ V) (hne : U ≠ V) : ∃ x ∈ V, x ∉ U ∧ 2 * U.card ≤ V.card := by
  have hn : ¬ V ⊆ U := fun hs => hne (Subset.antisymm hi hs)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hn
  exact ⟨x, hx, hx', (card_grow hu hx').symm.le.trans (card_le_card (grow_le hv hi hx))⟩

theorem plane_size (hv : Plane V) (n : ℕ) :
    ∃ U ⊆ V, Plane U ∧ U.card = min (2 ^ n) V.card := by
  induction n with
  | zero =>
    exact ⟨{0}, singleton_subset_iff.mpr hv.zero, origin,
      by rw [card_singleton, pow_zero, min_eq_left hv.pos]⟩
  | succ n ih =>
    obtain ⟨U, hi, hu, he⟩ := ih
    by_cases ha : U = V
    · subst U
      have hl : V.card ≤ 2 ^ n := he.le.trans (min_le_left _ _)
      exact ⟨V, Subset.rfl, hv, by rw [pow_succ, min_eq_right (by omega : V.card ≤ 2 ^ n * 2)]⟩
    obtain ⟨x, hx, hx', h2⟩ := next_in hu hv hi ha
    have pos := hu.pos
    have he' : U.card = 2 ^ n := by omega
    refine ⟨grow U x, grow_le hv hi hx, hu.grow_closed _, ?_⟩
    rw [card_grow hu hx', pow_succ]
    omega

theorem plane_size_eight (hv : Plane V) (hc : V.card ≤ 8) :
    V.card = 1 ∨ V.card = 2 ∨ V.card = 4 ∨ V.card = 8 := by
  have h1 := hv.pos
  obtain ⟨U, hi, hu, he⟩ := plane_size hv 1
  obtain ⟨W, hj, hw, hf⟩ := plane_size hv 2
  norm_num at he hf
  by_cases ha : U = V
  · subst U; omega
  obtain ⟨_, _, _, hu2⟩ := next_in hu hv hi ha
  by_cases hb : W = V
  · subst W; omega
  obtain ⟨_, _, _, hw2⟩ := next_in hw hv hj hb
  omega

end Minima
