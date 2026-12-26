import Minima.Cover
import Minima.Separation

/-!
# Equality in the binary bound

At equality the active representatives in distinct cosets of a largest
avoiding plane form a plane. The argument is confined to three nonzero
cosets and a hyperplane of the avoiding plane.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {X : Type} [AddCommGroup X] [Binary X] [DecidableEq X]
    {p : X → Prop} {V W : Finset X}

theorem unique_coset (hv : Plane V) (hz : p 0) (hw : Optimal p V W)
    (he : (active p V).card * W.card = V.card)
    {a b : X} (ha : a ∈ active p V) (hb : b ∈ active p V) (hwab : a+b ∈ W) :
    a = b := by
  let f := fun z : X × X => z.1 + z.2
  let R := active p V ×ˢ W
  have hs : V ⊆ R.image f := by
    intro x hx
    obtain ⟨u,hu,w,h,e⟩ := cover hv hz hw x hx
    exact mem_image.mpr ⟨(u,w),mem_product.mpr ⟨hu,h⟩,e⟩
  have hi : Set.InjOn f R := card_image_iff.mp <| le_antisymm card_image_le (by
    dsimp [R]
    rw [card_product,he]
    exact card_le_card hs)
  have h₁ : (a,0) ∈ R := mem_product.mpr ⟨ha,hw.avoid.1.zero⟩
  have h₂ : (b,a+b) ∈ R := mem_product.mpr ⟨hb,hwab⟩
  have hf : f (a,0) = f (b,a+b) := by
    change a+0=b+(a+b)
    rw [add_left_comm b a, Binary.twice]
  exact congrArg Prod.fst (hi h₁ h₂ hf)

theorem equality_closed (hv : Plane V) (hz : p 0) (hw : Optimal p V W)
    (he : (active p V).card * W.card = V.card) :
    Plane (active p V) := by
  have h0 : 0 ∈ active p V := mem_active.mpr ⟨hv.zero,hz⟩
  refine ⟨h0,?_⟩
  intro a b ha hb
  have va := (mem_active.mp ha).1
  have vb := (mem_active.mp hb).1
  by_contra hab
  obtain ⟨c,hc,w,hw',e⟩ := cover hv hz hw (a+b) (hv.add va vb)
  have hn : w ≠ 0 := by
    intro h
    rw [h,add_zero] at e
    exact hab (e ▸ hc)
  have pW := hw.avoid.1
  obtain ⟨H,hH,_,hsub,hwH,hfull⟩ :=
    half_space pW origin (singleton_subset_iff.mpr pW.zero) hw' (by simpa using hn)
  have haW : a ∉ W := by
    intro h
    have h' := unique_coset hv hz hw he ha h0 (by rwa [add_zero])
    exact hab (by rwa [h',zero_add])
  have hbW : b ∉ W := by
    intro h
    have h' := unique_coset hv hz hw he hb h0 (by rwa [add_zero])
    exact hab (by rwa [h',add_zero])
  have habW : a+b ∉ W := by
    intro h
    have h' := unique_coset hv hz hw he ha hb h
    exact hab (by rwa [h',Binary.twice])
  have not1 : a+w ∉ H := by
    intro h; exact haW (by simpa using pW.add (hsub h) hw')
  have not2 : b+w ∉ grow H (a+w) := by
    intro h
    rcases in_grow.mp h with h | ⟨v,hv',eq⟩
    · exact hbW (by simpa using pW.add (hsub h) hw')
    · rw [add_right_comm] at eq
      have e' := add_right_cancel eq
      exact habW (by rw [← e', twice_left]; exact hsub hv')
  have sub : grow (grow H (a+w)) (b+w) ⊆ V :=
    grow_le hv (grow_le hv (Subset.trans hsub hw.inside)
      (hv.add va (hw.inside hw'))) (hv.add vb (hw.inside hw'))
  have no : ∀ x ∈ active p V, ∀ u ∈ H, x+w+u ∉ active p V := by
    intro x hx u hu h
    have h' : x+(x+w+u) ∈ W := by
      rw [add_assoc x w u,twice_left]
      exact pW.add hw' (hsub hu)
    have eq := unique_coset hv hz hw he hx h h'
    rw [add_assoc] at eq
    exact hwH (eq_of_sum_zero (add_left_cancel ((add_zero x).trans eq).symm) ▸ hu)
  have avoid : Avoid p (grow (grow H (a+w)) (b+w)) := by
    refine ⟨(hH.grow_closed _).grow_closed _,?_⟩
    intro x hx h
    have hm := mem_active.mpr ⟨sub hx,h⟩
    rcases in_grow.mp hx with hx | ⟨y,hy,rfl⟩
    · rcases in_grow.mp hx with hx | ⟨u,hu,rfl⟩
      · exact hw.avoid.2 _ (hsub hx) h
      · exact (no _ ha _ hu hm).elim
    · rcases in_grow.mp hy with hy | ⟨u,hu,rfl⟩
      · exact (no _ hb _ hy hm).elim
      · rw [← add_assoc, add_add_add_comm, Binary.twice, add_zero, add_comm b a, ← e] at hm
        exact (no _ hc _ hu hm).elim
  have hbnd := hw.bound _ sub avoid
  rw [card_grow (hH.grow_closed _) not2,card_grow hH not1,← hfull,card_grow hH hwH] at hbnd
  have := hH.pos
  omega

theorem rigid_lower {Y : Type} [AddCommGroup Y] {hit : Y → Prop} {U T : Finset Y}
    (π : X →+ Y) (hz : hit 0) (ht : Optimal hit U T)
    (hv : Plane V) (hu : ∀ x ∈ V, π x ∈ U)
    (he : (active (hit ∘ π) V).card * min V.card T.card = V.card) :
    Plane (active (hit ∘ π) V) := by
  obtain ⟨W,hw⟩ := exists_optimal (hit ∘ π) hv
  have h0 : (hit ∘ π) 0 := by simpa using hz
  have hi : W.image π ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hu x (hw.inside hx)
  have hb := ht.bound _ hi (Avoid.push π hw.avoid)
  rw [card_image_iff.mpr (Avoid.injective π hz hw.avoid)] at hb
  have hwle := le_min (card_le_card hw.inside) hb
  exact equality_closed hv h0 hw
    (le_antisymm ((Nat.mul_le_mul_left _ hwle).trans he.le) (cover_size hv h0 hw))

end
end Minima
