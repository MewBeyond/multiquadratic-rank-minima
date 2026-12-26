import Minima.Synthesis
import Minima.Rigidity

/-!
# Compressing simultaneous minima by dual avoidance

A perfect finite pairing is used through the elementary cardinality
identity for annihilators. We deduce a small simultaneous transversal,
with no general-position assumption on the subspaces.
-/

open Finset
open scoped Classical
namespace Minima.Threshold
noncomputable section

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {V : Finset X} {A U W : Finset Y}

def perp (V : Finset X) (e : Y →+ (X →+ Bit)) (U : Finset Y) : Finset X :=
  active (fun x => ∀ u ∈ U, e u x = 0) V

theorem perp_plane (hv : Plane V) (e : Y →+ (X →+ Bit)) (U : Finset Y) :
    Plane (perp V e U) := by
  refine ⟨mem_active.mpr ⟨hv.zero,fun u _ => map_zero (e u)⟩,?_⟩
  intro x y hx hy
  obtain ⟨h₁,hx'⟩ := mem_active.mp hx
  obtain ⟨h₂,hy'⟩ := mem_active.mp hy
  exact mem_active.mpr ⟨hv.add h₁ h₂,fun u hu => by rw [map_add,hx' u hu,hy' u hu,zero_add]⟩

def join (U W : Finset Y) : Finset Y :=
  (U ×ˢ W).image (fun z => z.1+z.2)

theorem mem_join {x : Y} :
    x ∈ join U W ↔ ∃ u ∈ U, ∃ w ∈ W, u+w=x := by
  constructor
  · intro hx
    obtain ⟨⟨u,w⟩,h,rfl⟩ := mem_image.mp hx
    exact ⟨u,(mem_product.mp h).1,w,(mem_product.mp h).2,rfl⟩
  · rintro ⟨u,hu,w,hw,rfl⟩
    exact mem_image.mpr ⟨(u,w),mem_product.mpr ⟨hu,hw⟩,rfl⟩

theorem join_plane (hu : Plane U) (hw : Plane W) : Plane (join U W) := by
  refine ⟨mem_join.mpr ⟨0,hu.zero,0,hw.zero,zero_add _⟩,?_⟩
  intro x y hx hy
  obtain ⟨u,h₁,w,h₂,rfl⟩ := mem_join.mp hx
  obtain ⟨a,h₃,b,h₄,rfl⟩ := mem_join.mp hy
  exact mem_join.mpr ⟨u+a,hu.add h₁ h₃,w+b,hw.add h₂ h₄,add_add_add_comm ..⟩

theorem join_size [Binary Y] (hu : Plane U) (hw : Plane W)
    (h : ∀ x ∈ U, x ∈ W → x = 0) :
    (join U W).card = U.card * W.card := by
  unfold join
  rw [← card_product]
  apply card_image_iff.mpr
  rintro ⟨u,w⟩ huv ⟨a,b⟩ hab he
  obtain ⟨h₁,h₂⟩ := mem_product.mp huv
  obtain ⟨h₃,h₄⟩ := mem_product.mp hab
  change u + w = a + b at he
  have eq : u+a = w+b := by
    apply eq_of_sum_zero
    rw [add_add_add_comm, he, Binary.twice]
  have e : u=a := eq_of_sum_zero (h (u+a) (hu.add h₁ h₃) (eq.symm ▸ hw.add h₂ h₄))
  subst a
  exact Prod.ext rfl (add_left_cancel he)

theorem perp_join [DecidableEq X] (V : Finset X) (e : Y →+ (X →+ Bit)) (hu : Plane U) (hw : Plane W) :
    perp V e (join U W) = perp V e U ∩ perp V e W := by
  ext x
  simp only [perp,mem_active,mem_inter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨hx,fun u h₁ => h u (mem_join.mpr ⟨u,h₁,0,hw.zero,add_zero _⟩)⟩,
      hx,fun w h₂ => h w (mem_join.mpr ⟨0,hu.zero,w,h₂,zero_add _⟩)⟩
  · rintro ⟨⟨hx,h₁⟩,_,h₂⟩
    refine ⟨hx,?_⟩
    intro z hz
    obtain ⟨u,hu',w,hw',rfl⟩ := mem_join.mp hz
    rw [map_add,AddMonoidHom.add_apply,h₁ u hu',h₂ w hw',zero_add]

def blocked (F : Finset I) (U : I → Finset Y) (y : Y) :=
  y = 0 ∨ ∃ i ∈ F, y ∈ U i

theorem budget (F : Finset I) (U : I → Finset Y) (A : Finset Y)
    (h : ∀ i ∈ F, Plane (U i)) :
    (active (blocked F U) A).card ≤ 1 + ∑ i ∈ F, ((U i).card - 1) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hs : active (blocked ∅ U) A ⊆ {0} := by
      intro y hy
      simpa [blocked] using (mem_active.mp hy).2
    simpa using card_le_card hs
  | @insert i F hi ih =>
    have hp := h i (mem_insert_self ..)
    have le := ih fun j hj => h j (mem_insert_of_mem hj)
    have hs : active (blocked (insert i F) U) A ⊆
        active (blocked F U) A ∪ (U i).erase 0 := by
      intro y hy
      obtain ⟨ha,hb⟩ := mem_active.mp hy
      by_cases h0 : y = 0
      · exact mem_union.mpr (.inl (mem_active.mpr ⟨ha,.inl h0⟩))
      rcases hb with hz | ⟨j,hj,hy'⟩
      · exact (h0 hz).elim
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_union.mpr (.inr (mem_erase.mpr ⟨h0,hy'⟩))
      · exact mem_union.mpr (.inl (mem_active.mpr ⟨ha,.inr ⟨j,hj,hy'⟩⟩))
    have hn := (card_le_card hs).trans (card_union_le _ _)
    rw [card_erase_of_mem hp.zero] at hn
    rw [sum_insert hi]
    omega

/-- The terminal inequality in the paper is the power of two on the
left versus the union budget on the right. Groups of coincident
annihilators need only one representative. -/
theorem compress [Binary Y] [DecidableEq X] (hv : Plane V) (ha : Plane A)
    (e : Y →+ (X →+ Bit))
    (perfect : ∀ T ⊆ A, Plane T → (perp V e T).card * T.card = A.card)
    (F : Finset I) (U : I → Finset Y)
    (sub : ∀ i ∈ F, U i ⊆ A) (pl : ∀ i ∈ F, Plane (U i)) :
    ∃ Z ⊆ V, Plane Z ∧ Z.card ≤ 1 + ∑ i ∈ F, ((U i).card - 1) ∧
      ∀ i ∈ F, (Z ∩ perp V e (U i)).card * (U i).card = Z.card := by
  classical
  obtain ⟨W,hw⟩ := exists_optimal (blocked F U) ha
  have pW := hw.avoid.1
  have hW := perfect W hw.inside pW
  have hcov := cover_size ha (show blocked F U 0 from Or.inl rfl) hw
  have hle : (perp V e W).card ≤ (active (blocked F U) A).card :=
    Nat.le_of_mul_le_mul_right (hW.le.trans hcov) pW.pos
  refine ⟨perp V e W,active_le _ _,perp_plane hv e W,hle.trans (budget F U A pl),?_⟩
  intro i hi
  have h₀ : ∀ x ∈ W, x ∈ U i → x = 0 :=
    fun x hx hu => hw.avoid.2 x hx (.inr ⟨i,hi,hu⟩)
  have hs : join W (U i) ⊆ A := by
    intro x hx
    obtain ⟨u,hu,w,hw',rfl⟩ := mem_join.mp hx
    exact ha.add (hw.inside hu) (sub i hi hw')
  have he := perfect _ hs (join_plane pW (pl i hi))
  rw [perp_join _ _ pW (pl i hi),join_size pW (pl i hi) h₀,
      Nat.mul_comm W.card,← Nat.mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_right pW.pos (he.trans hW.symm)

end
end Minima.Threshold
