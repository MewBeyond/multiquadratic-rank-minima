import Minima.Leading
import Minima.Counting

/-!
# Interpreting a finite stage

The separate corank and leading-term formulas hold on the same
subfields, including for curves of positive base sign. The degree
formula is stated both without division and as a natural number quotient.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B I : Type} [AddCommGroup D] [AddCommGroup B]
    [DecidableEq B] {L : Places D B} {V J : Finset D} {T : Finset B}
    {C : I → Cost L} {F : Finset I} {n a : ℕ} {good : I → D → Prop}

/-- Every stage that passes the smallness, dimension and marking
checks can be continued. The sequence starts at that exact stage. -/
theorem Stage.extend [Binary D] [Binary B] (H : Inputs L good) (ht : Plane T)
    (h : Stage L good F T n a V) :
    ∃ s : ℕ → Finset D, s 0 = V ∧ (∀ j, s j ⊆ s (j+1)) ∧
      ∀ j, ∃ a', Stage L good F T (n+j) a' (s j) := by
  let S := fun j => { w : ℕ × Finset D // Stage L good F T (n+j) w.1 w.2 }
  have next : ∀ j, ∀ u : S j, ∃ v : S (j+1), u.val.2 ⊆ v.val.2 := by
    intro j u
    obtain ⟨a',V',hi,hs⟩ := Stage.step H ht u.property
    exact ⟨⟨(a',V'),hs⟩,hi⟩
  let path : (j : ℕ) → S j := Nat.rec (motive := S)
    ⟨(a,V),h⟩ (fun j u => Classical.choose (next j u))
  refine ⟨fun j => (path j).val.2,rfl,?_,fun j => ⟨(path j).val.1,(path j).property⟩⟩
  intro j
  exact Classical.choose_spec (next j (path j))

theorem Stage.quotient [Binary D] (ht : Plane T) (h : Stage L good F T n a V) :
    (zeroFibre L.loc V).card = 2^n / min (2^n) T.card := by
  have hp : 0 < min (2^n) T.card := lt_min (by positivity) ht.pos
  exact (Nat.mul_div_cancel _ hp).symm.trans
    (congrArg (fun t => t / min (2^n) T.card) h.kernel)

theorem Stage.member {i : I} (h : Stage L (allLow C) F T n a V) (hi : i ∈ F) :
    Stage L (C i).low {()} T n a V := by
  exact ⟨h.plane,h.deg,h.lands,h.full,fun _ _ => h.small i hi,h.marked,h.allMarkers⟩

theorem Stage.member_total {i : I} (h : Stage L (allLow C) F T n a V)
    (ht : Avoid (anyOdd C F) T) (hi : i ∈ F) (hj : Plane J) (hs : J ⊆ V) :
    total (C i).r J = (C i).r 0 +
      (if (C i).hit 0 then (zeroFibre L.loc J).card - 1 else 0) := by
  have ha : Avoid (C i).hit T :=
    ⟨ht.1,fun b hb hh => ht.2 b hb ⟨i,hi,hh⟩⟩
  by_cases hz : (C i).hit 0
  · rw [if_pos hz]
    have he := single_subfield (C i) hz ha (h.member hi) hj hs
    have hp : 0 < (zeroFibre L.loc J).card := (plane_zeroFibre L.loc hj).pos
    omega
  rw [if_neg hz,add_zero]
  apply even_cost hj
  intro d hd hn
  have hb : ¬ (C i).hit (L.loc d) := by
    intro hh
    have he := ha.2 _ (h.lands (mem_image_of_mem _ (hs hd))) hh
    exact hz (he ▸ hh)
  rw [(C i).small_value (h.small i hi d (hs hd) hn),if_neg hb]

theorem Stage.family {R : Type} [CommMonoid R]
    (A : ∀ i, Comparison (C i) R) (h : Stage L (allLow C) F T n a V)
    (ht : Avoid (anyOdd C F) T) (hj : Plane J) (hs : J ⊆ V) :
    ∀ i ∈ F, total (A i).an J = total (A i).mw J ∧
      total (A i).mw J = total (C i).r J ∧
      total (C i).r J = (C i).r 0 +
        (if (C i).hit 0 then (zeroFibre L.loc J).card - 1 else 0) ∧
      (A i).finiteSha J ∧ (A i).relative J = (A i).ratio 0 ∧
      ((C i).r 0 ≤ 1 → (A i).relative J = 1) := by
  intro i hi
  obtain ⟨ha,hb,hc,hd,he⟩ := (A i).stage (h.member hi) hj hs
  exact ⟨ha,hb,h.member_total ht hi hj hs,hc,hd,he⟩

namespace Count

/-- The marker map reads the original coordinates on each marked
Kummer plane. This fixes the ordered section, eliminating basis
multiplicities in the field count. -/
theorem recover {Ω X Y K : Type} (field : Ω → K) (plane : K → Set Y)
    (sectionOf : Ω → X → Y) (marker : Y → X)
    (range_eq : ∀ x, Set.range (sectionOf x) = plane (field x))
    (read : ∀ x i, marker (sectionOf x i) = i)
    (decode : Function.Injective sectionOf) : Function.Injective field := by
  intro x y he
  apply decode
  funext i
  have h : sectionOf x i ∈ Set.range (sectionOf y) := by
    rw [range_eq, ← he, ← range_eq]
    exact ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := h
  have eq := congrArg marker hj
  rw [read,read] at eq
  exact hj.symm.trans (congrArg (sectionOf y) eq)

end Count
end
end Minima
