import Minima.Local

/-!
# Extending a subspace to a hyperplane avoiding a point
-/

open Finset
open scoped Classical
namespace Minima

variable {X : Type} [AddCommGroup X] [Binary X] [DecidableEq X]

theorem half_space {V W : Finset X} (hv : Plane V) (hw : Plane W) (hi : W ⊆ V)
    {x : X} (hx : x ∈ V) (hn : x ∉ W) :
    ∃ H : Finset X, Plane H ∧ W ⊆ H ∧ H ⊆ V ∧ x ∉ H ∧ grow H x = V := by
  let S := V.powerset.filter (fun A => Plane A ∧ W ⊆ A ∧ x ∉ A)
  have h0 : W ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hi, hw, Subset.rfl, hn⟩
  obtain ⟨H,hH,hm⟩ := exists_max_image S card ⟨W,h0⟩
  obtain ⟨h1,p,h2,h3⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp h1
  refine ⟨H,p,h2,hs,h3,Subset.antisymm (grow_le hv hs hx) ?_⟩
  intro y hy
  by_cases h : y ∈ H
  · exact old_le _ _ h
  have hh : x ∈ grow H y := by
    by_contra he
    have ht : grow H y ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (grow_le hv hs hy),
      p.grow_closed y, Subset.trans h2 (old_le _ _), he⟩
    have hl := hm _ ht
    rw [card_grow p h] at hl
    have := p.pos
    omega
  rcases in_grow.mp hh with he | ⟨v,he,rfl⟩
  · exact (h3 he).elim
  · exact in_grow.mpr (.inr ⟨v,he,twice_right _ _⟩)

theorem separate [Fintype X] {W : Finset X} (hw : Plane W) {x : X} (hx : x ∉ W) :
    ∃ χ : X →+ Bit, χ x = 1 ∧ ∀ y ∈ W, χ y = 0 := by
  have hu : Plane (univ : Finset X) := ⟨mem_univ _, fun _ _ => mem_univ _⟩
  obtain ⟨H,hH,hs,_,hn,hf⟩ := half_space hu hw (subset_univ _) (mem_univ _) hx
  let f := fun y => if y ∈ H then (0 : Bit) else 1
  have off : ∀ y ∈ H, x+y ∉ H := by
    intro y hy he
    exact hn (by simpa using hH.add he hy)
  have either : ∀ y, y ∈ H ∨ ∃ v ∈ H, x+v=y :=
    fun y => in_grow.mp (by rw [hf]; exact mem_univ _)
  have hadd : ∀ a b, f (a+b)=f a+f b := by
    intro a b
    rcases either a with ha | ⟨c,hc,rfl⟩ <;> rcases either b with hb | ⟨d,hd,rfl⟩
    · simp [f, ha, hb, hH.add ha hb]
    · rw [add_left_comm]
      simp [f, ha, off d hd, off _ (hH.add ha hd)]
    · rw [add_assoc]
      simp [f, off c hc, hb, off _ (hH.add hc hb)]
    · rw [add_add_add_comm, Binary.twice, zero_add]
      simp [f, off c hc, off d hd, hH.add hc hd]
  let χ : X →+ Bit := ⟨⟨f, by simp [f,hH.zero]⟩,hadd⟩
  exact ⟨χ, if_neg hn, fun y hy => if_pos (hs hy)⟩

end Minima
