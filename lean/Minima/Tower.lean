import Minima.Markers

/-!
# Nested simultaneous realization

New classes fill the chosen local plane before the kernel starts to grow.
The choice is recursive and only involves finitely many old twists.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B I : Type} [AddCommGroup D] [AddCommGroup B]
    [DecidableEq B] {L : Places D B} {good : I → D → Prop}
    {F : Finset I} {V : Finset D} {T : Finset B} {a n : ℕ}

structure Stage (L : Places D B) (good : I → D → Prop) (F : Finset I)
    (T : Finset B) (n a : ℕ) (V : Finset D) : Prop where
  plane : Plane V
  deg : V.card = 2 ^ n
  lands : V.image L.loc ⊆ T
  full : (V.image L.loc).card = min V.card T.card
  small : ∀ i ∈ F, ∀ d ∈ V, d ≠ 0 → good i d
  marked : Framed L V a
  allMarkers : Marked L V a

theorem start (L : Places D B) (good : I → D → Prop) (F : Finset I)
    (ht : Plane T) : Stage L good F T 0 0 {0} := by
  refine ⟨origin, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ht.zero
  · simpa using (show T.Nonempty from ⟨0, ht.zero⟩)
  · simp
  · simp [Framed]
  · simp [Marked]

variable [Binary B] [Binary D]

omit [Binary D] in
theorem expand_image (hu : Plane V) (ht : Plane T)
    (hl : V.image L.loc ⊆ T) (he : (V.image L.loc).card = min V.card T.card) :
    ∃ b ∈ T, (b = 0 ∨ b ∉ V.image L.loc) ∧
      (grow (V.image L.loc) b).card = min (2 * V.card) T.card := by
  by_cases ha : V.image L.loc = T
  · rw [ha] at he ⊢
    have eg : grow T 0 = T := Subset.antisymm (grow_le ht Subset.rfl ht.zero) (old_le _ _)
    exact ⟨0, ht.zero, .inl rfl, by rw [eg]; omega⟩
  obtain ⟨b,hb,hb',hb2⟩ := next_in (hu.image L.loc) ht hl ha
  have hlt : (V.image L.loc).card < T.card :=
    lt_of_le_of_ne (card_le_card hl) (fun e => ha (eq_of_subset_of_card_le hl e.ge))
  refine ⟨b,hb,.inr hb',?_⟩
  rw [card_grow (hu.image _) hb']
  omega

theorem Stage.step (H : Inputs L good) (ht : Plane T) (h : Stage L good F T n a V) :
    ∃ a' V', V ⊆ V' ∧ Stage L good F T (n+1) a' V' := by
  classical
  obtain ⟨b,hb,hb',he⟩ := expand_image (L := L) h.plane ht h.lands h.full
  obtain ⟨j,hj,x,hx,hc,hv,hg⟩ := H.pick F V b a
  refine ⟨j+2, grow V x, old_le _ _, h.plane.grow_closed x, ?_, ?_, ?_, ?_,
    frame_extend hj h.marked hc hb' hv, marked_extend hj h.allMarkers hc hv⟩
  · rw [card_grow h.plane hx, h.deg, pow_succ, Nat.mul_comm]
  · rw [image_grow, hc.1]
    exact grow_le ht h.lands hb
  · rw [image_grow, hc.1, card_grow h.plane hx, he]
  · intro i hi d hd hn
    rcases in_grow.mp hd with hd | ⟨v,hv',rfl⟩
    · exact h.small i hi d hd hn
    · exact hg i hi v hv'

/-- Every finite prefix occurs on the same infinite branch. -/
theorem tower (H : Inputs L good) (F : Finset I) (ht : Plane T) :
    ∃ seq : ℕ → Finset D, (∀ n, seq n ⊆ seq (n+1)) ∧
      ∀ n, ∃ a, Stage L good F T n a (seq n) := by
  let S := fun n => { w : ℕ × Finset D // Stage L good F T n w.1 w.2 }
  have next : ∀ n, ∀ u : S n, ∃ v : S (n+1), u.val.2 ⊆ v.val.2 := by
    intro n u
    obtain ⟨a, V, hi, hs⟩ := Stage.step H ht u.property
    exact ⟨⟨(a,V), hs⟩, hi⟩
  let path : (n : ℕ) → S n := Nat.rec (motive := S)
    ⟨(0,{0}), start L good F ht⟩ (fun n s => Classical.choose (next n s))
  refine ⟨fun n => (path n).val.2, ?_, fun n => ⟨(path n).val.1, (path n).property⟩⟩
  intro n
  exact Classical.choose_spec (next n (path n))

omit [Binary B] in
theorem Stage.kernel (h : Stage L good F T n a V) :
    (zeroFibre L.loc V).card * min (2^n) T.card = 2^n := by
  have e := fibre_size L.loc h.plane
  rw [h.full, h.deg] at e
  exact e.symm

end
end Minima
