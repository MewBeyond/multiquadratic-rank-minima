import Minima.Planes

/-!
# Local signs and a bound independent of the number of bad primes

The target of a single local restriction has at most eight elements over
the rationals. No degree bound for the full table is an input.
-/

open Finset
open scoped Classical

namespace Minima

abbrev Bit := ZMod 2

variable {B : Type} [AddCommGroup B]

/-- A sum of local truth tables. A constant uses the zero homomorphism. -/
inductive LocalSum (B : Type) [AddCommGroup B] : (B → Bit) → Prop
  | atom {Y : Type} [AddCommGroup Y] [Fintype Y] (φ : B →+ Y) (g : Y → Bit)
      (small : Fintype.card Y ≤ 8) : LocalSum B (fun b => g (φ b))
  | add {f g : B → Bit} (hf : LocalSum B f) (hg : LocalSum B g) :
      LocalSum B (fun b => f b + g b)

theorem LocalSum.const (a : Bit) : LocalSum B (fun _ => a) :=
  .atom (0 : B →+ Bit) (fun _ => a) (by rw [ZMod.card]; decide)

variable [Binary B]

theorem cancel_collision {Y : Type} [AddCommGroup Y]
    (φ : B →+ Y) (g : Y → Bit) {W : Finset B} (hw : Plane W)
    {x y : B} (hx : x ∈ W) (hy : y ∈ W) (hn : x ≠ y) (he : φ x = φ y) :
    ∑ w ∈ W, g (φ w) = 0 := by
  have hz : φ (x + y) = 0 := by
    rw [map_add, ← he, ← map_add, Binary.twice, map_zero]
  refine sum_involution (fun w _ => (x + y) + w) ?_ ?_ ?_ ?_
  · intro w _
    rw [map_add φ (x + y), hz, zero_add, Binary.twice]
  · intro w _ _ h
    exact hn (eq_of_sum_zero (add_right_cancel (h.trans (zero_add w).symm)))
  · intro w h
    exact hw.add (hw.add hx hy) h
  · intro w _
    exact twice_left _ _

theorem local_pair {Y : Type} [AddCommGroup Y] [Fintype Y]
    (φ : B →+ Y) (g : Y → Bit) {k : ℕ} (small : Fintype.card Y ≤ k)
    {W : Finset B} (hw : Plane W) (hc : k < W.card) :
    ∑ w ∈ W, g (φ w) = 0 := by
  have lt : (univ : Finset Y).card < W.card := by rw [card_univ]; exact small.trans_lt hc
  obtain ⟨x, hx, y, hy, hn, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := φ) lt (fun _ _ => mem_univ _)
  exact cancel_collision φ g hw hx hy hn he

theorem LocalSum.vanish {f : B → Bit} (hf : LocalSum B f)
    {W : Finset B} (hw : Plane W) (hc : 8 < W.card) :
    ∑ w ∈ W, f w = 0 := by
  induction hf with
  | atom φ g h => exact local_pair φ g h hw hc
  | add _ _ ih jh => rw [sum_add_distrib, ih, jh, zero_add]

def Avoid (hit : B → Prop) (W : Finset B) : Prop :=
  Plane W ∧ ∀ w ∈ W, hit w → w = 0

/-- It suffices that one root number be negative at the origin. -/
theorem index_bound {hit : B → Prop} {f : B → Bit} (hf : LocalSum B f)
    (hz : f 0 ≠ 0) (hs : ∀ x, f x ≠ 0 → hit x)
    {W : Finset B} (hw : Avoid hit W) : W.card ≤ 8 := by
  by_contra! h
  have eq := hf.vanish hw.1 h
  rw [sum_eq_single_of_mem 0 hw.1.zero] at eq
  · exact hz eq
  · intro b hb hn
    by_contra hne
    exact hn (hw.2 b hb (hs b hne))

/-- A finite admissible local space and a maximizing plane in it. -/
structure Optimal (hit : B → Prop) (U W : Finset B) : Prop where
  inside : W ⊆ U
  avoid : Avoid hit W
  bound : ∀ T ⊆ U, Avoid hit T → T.card ≤ W.card

omit [Binary B] in
theorem exists_optimal (hit : B → Prop) {U : Finset B} (hu : Plane U) :
    ∃ W, Optimal hit U W := by
  let c := U.powerset.filter (Avoid hit)
  have h : ({0} : Finset B) ∈ c := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu.zero),
      origin, fun _ ha _ => mem_singleton.mp ha⟩
  obtain ⟨W, hw, hm⟩ := exists_max_image c card ⟨_, h⟩
  exact ⟨W, mem_powerset.mp (mem_filter.mp hw).1, (mem_filter.mp hw).2,
    fun T ht ha => hm T (mem_filter.mpr ⟨mem_powerset.mpr ht, ha⟩)⟩

/-- For a single unrestricted curve the real place supplies a sign flip. -/
theorem possible_indices {hit : B → Prop} {f : B → Bit} (hf : LocalSum B f)
    (hz : f 0 ≠ 0) (hs : ∀ x, f x ≠ 0 → hit x)
    {U W : Finset B} (hw : Optimal hit U W)
    {x : B} (hx : x ∈ U) (hne : x ≠ 0) (hn : ¬ hit x) :
    W.card = 2 ∨ W.card = 4 ∨ W.card = 8 := by
  classical
  have ha := hw.bound {0, x} (by
    intro y hy
    rcases mem_insert.mp hy with h | h
    · rw [h]; exact hw.inside hw.avoid.1.zero
    · rw [mem_singleton.mp h]; exact hx) (by
    constructor
    · constructor
      · simp
      · intro a b ha hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · intro b hb h
      rcases mem_insert.mp hb with e | e
      · exact e
      · rw [mem_singleton.mp e] at h; exact (hn h).elim)
  rw [card_insert_of_notMem (by simpa using Ne.symm hne : (0 : B) ∉ ({x} : Finset B)),
    card_singleton] at ha
  have c := plane_size_eight hw.avoid.1 (index_bound hf hz hs hw.avoid)
  omega

end Minima
