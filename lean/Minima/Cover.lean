import Minima.Local

/-!
# The avoidance bound

The covering argument is valid for any predicate containing the origin.
It uses neither local dimensions nor a choice of basis.
-/

open Finset
open scoped Classical

namespace Minima

noncomputable section

variable {X B : Type} [AddCommGroup X] [AddCommGroup B]

def active (p : X → Prop) (V : Finset X) : Finset X := V.filter p

omit [AddCommGroup X] in
@[simp] theorem mem_active {p : X → Prop} {V : Finset X} {x : X} :
    x ∈ active p V ↔ x ∈ V ∧ p x := mem_filter

omit [AddCommGroup X] in
theorem active_le (p : X → Prop) (V : Finset X) : active p V ⊆ V :=
  filter_subset _ _

variable [Binary X] {p : X → Prop} {V W : Finset X}

theorem cover (hv : Plane V) (hz : p 0) (hw : Optimal p V W) :
    ∀ x ∈ V, ∃ a ∈ active p V, ∃ w ∈ W, a + w = x := by
  classical
  intro x hx
  by_cases inW : x ∈ W
  · exact ⟨0, mem_active.mpr ⟨hv.zero, hz⟩, x, inW, zero_add _⟩
  by_contra! bad
  have hg : Avoid p (grow W x) := by
    refine ⟨hw.avoid.1.grow_closed _, ?_⟩
    intro a ha hpa
    rcases in_grow.mp ha with ha | ⟨w, h, rfl⟩
    · exact hw.avoid.2 _ ha hpa
    · exact (bad (x + w) (mem_active.mpr ⟨hv.add hx (hw.inside h), hpa⟩)
        w h (twice_right _ _)).elim
  have le := hw.bound _ (grow_le hv hw.inside hx) hg
  rw [card_grow hw.avoid.1 inW] at le
  have := hw.avoid.1.pos
  omega

theorem cover_size (hv : Plane V) (hz : p 0) (hw : Optimal p V W) :
    V.card ≤ (active p V).card * W.card := by
  classical
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z : X × X => z.1 + z.2)
  intro x hx
  obtain ⟨a, ha, w, h, e⟩ := cover hv hz hw x hx
  exact ⟨(a,w), mem_product.mpr ⟨ha, h⟩, e⟩

variable {hit : B → Prop} {U T : Finset B}

theorem Avoid.injective (π : X →+ B) (hz : hit 0)
    (hw : Avoid (hit ∘ π) W) : Set.InjOn π W := by
  intro x hx y hy eq
  apply eq_of_sum_zero
  apply hw.2 _ (hw.1.add hx hy)
  show hit (π (x + y))
  rwa [map_add, ← eq, ← map_add, Binary.twice, map_zero]

omit [Binary X] in
theorem Avoid.push [DecidableEq B] (π : X →+ B) (hw : Avoid (hit ∘ π) W) :
    Avoid hit (W.image π) := by
  refine ⟨hw.1.image π, ?_⟩
  intro b hb h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  rw [hw.2 x hx h, map_zero]

theorem lower (π : X →+ B) (hz : hit 0) (ht : Optimal hit U T)
    (hv : Plane V) (hu : ∀ x ∈ V, π x ∈ U) :
    V.card ≤ (active (hit ∘ π) V).card * min V.card T.card := by
  classical
  obtain ⟨W, hw⟩ := exists_optimal (hit ∘ π) hv
  have h0 : (hit ∘ π) 0 := by simpa using hz
  have him : W.image π ⊆ U := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact hu x (hw.inside hx)
  have le := ht.bound _ him (Avoid.push π hw.avoid)
  rw [card_image_iff.mpr (Avoid.injective π hz hw.avoid)] at le
  exact (cover_size hv h0 hw).trans
    (Nat.mul_le_mul_left _ (le_min (card_le_card hw.inside) le))

theorem eighth (π : X →+ B) {f : B → Bit} [Binary B]
    (hf : LocalSum B f) (hz : f 0 ≠ 0) (hs : ∀ x, f x ≠ 0 → hit x)
    (hu : Plane U) (hv : Plane V) (ht : ∀ x ∈ V, π x ∈ U) :
    V.card ≤ (active (hit ∘ π) V).card * 8 := by
  obtain ⟨T,hT⟩ := exists_optimal hit hu
  exact (lower π (hs 0 hz) hT hv ht).trans
    (Nat.mul_le_mul_left _ ((min_le_right _ _).trans (index_bound hf hz hs hT.avoid)))

omit [Binary X] in
/-- A Frobenius profile is unnecessary for the equality direction.
The active part can be forced to be exactly the zero fibre. -/
theorem active_kernel (π : X →+ B) (hz : hit 0) (ht : Avoid hit T)
    (htv : ∀ x ∈ V, π x ∈ T) :
    active (hit ∘ π) V = active (fun x => π x = 0) V := by
  ext x
  simp only [mem_active, Function.comp_apply]
  exact and_congr_right fun hx => ⟨ht.2 _ (htv x hx), fun e => e.symm ▸ hz⟩

end
end Minima
