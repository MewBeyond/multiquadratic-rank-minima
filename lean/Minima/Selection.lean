import Minima.Cover

/-!
# One fixed translate at a time

The input below is a zero-density assertion separately for each curve and
each fixed old class. There is no uniformity in either parameter.
-/

open Finset
open scoped Classical

namespace Minima
noncomputable section

variable {D B I : Type}

def Thin (s : ℕ → Finset D) (p : D → Prop) : Prop :=
  ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (active p (s n)).card < n

theorem thin_union {s : ℕ → Finset D} {p q : D → Prop} (hp : Thin s p) (hq : Thin s q) :
    Thin s (fun x => p x ∨ q x) := by
  classical
  intro k
  obtain ⟨a, ha⟩ := hp (2*k)
  obtain ⟨b, hb⟩ := hq (2*k)
  refine ⟨max a b, ?_⟩
  intro n hn
  have h := ha n (le_trans (le_max_left _ _) hn)
  have j := hb n (le_trans (le_max_right _ _) hn)
  have hi : active (fun x => p x ∨ q x) (s n) ⊆ active p (s n) ∪ active q (s n) := by
    intro x hx
    simp only [mem_active, mem_union] at hx ⊢
    exact and_or_left.mp hx
  have hl := Nat.mul_le_mul_left k ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.mul_add] at hl
  rw [Nat.mul_assoc] at h j
  omega

theorem thin_finite {s : ℕ → Finset D} (f : I → D → Prop)
    (h : ∀ i, Thin s (f i)) (t : Finset I) : Thin s (fun x => ∃ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro k
    refine ⟨1, ?_⟩
    intro n hn
    simpa [active] using hn
  | @insert a t _ ih =>
    have hu := thin_union (h a) ih
    simpa only [exists_mem_insert] using hu

theorem eventually_finite (t : Finset D) (p : D → ℕ → Prop)
    (h : ∀ d, ∃ N, ∀ n ≥ N, p d n) :
    ∃ N, ∀ n ≥ N, ∀ d ∈ t, p d n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨b, hb⟩ := h a
    obtain ⟨c, hc⟩ := ih
    refine ⟨max b c, ?_⟩
    intro n hn d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact hb _ (le_trans (le_max_left _ _) hn)
    · exact hc _ (le_trans (le_max_right _ _) hn) d hd

variable [AddCommGroup D] [AddCommGroup B]

/-- The indexed valuations range over distinct odd common good primes. -/
structure Places (D B : Type) [AddCommGroup D] [AddCommGroup B] where
  loc : D →+ B
  val : ℕ → D →+ Bit

def Cell (L : Places D B) (b : B) (j : ℕ) (x : D) : Prop :=
  L.loc x = b ∧ L.val j x = 1 ∧ L.val (j+1) x = 1 ∧ ∀ i < j, L.val i x = 0

/-- Squarefree counting, finite support, and one-curve analytic density. -/
structure Inputs (L : Places D B) (good : I → D → Prop) where
  sample : ℕ → Finset D
  support : ∀ d, ∃ N, ∀ j ≥ N, L.val j d = 0
  localMass : ∀ b j, ∃ k N, ∀ n ≥ N, n ≤ k * (active (Cell L b j) (sample n)).card
  density : ∀ i d, Thin sample (fun x => ¬ good i (x + d))

theorem Inputs.pick {L : Places D B} {good : I → D → Prop} (H : Inputs L good)
    (curves : Finset I) (V : Finset D) (b : B) (a : ℕ) :
    ∃ j ≥ a, ∃ x ∉ V, Cell L b j x ∧
     (∀ d ∈ V, L.val j d = 0 ∧ L.val (j+1) d = 0) ∧
     ∀ i ∈ curves, ∀ d ∈ V, good i (x + d) := by
  obtain ⟨m, hm⟩ := eventually_finite V (fun d j => L.val j d = 0) H.support
  let j := max a m
  have hj : m ≤ j := le_max_right _ _
  obtain ⟨k, R, hR⟩ := H.localMass b j
  let bad := fun (i : I) (x : D) => ∃ d ∈ V, ¬ good i (x + d)
  have ht : ∀ i, Thin H.sample (bad i) :=
    fun i => thin_finite (fun d x => ¬ good i (x + d)) (H.density i) V
  obtain ⟨S, hS⟩ := thin_finite bad ht curves k
  let n := max R S
  have lt := (hS n (le_max_right _ _)).trans_le (hR n (le_max_left _ _))
  obtain ⟨x, hx, hex⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_not_ge (fun h => lt.not_ge (Nat.mul_le_mul_left _ h)))
  obtain ⟨hx', hc⟩ := mem_active.mp hx
  have hnv : x ∉ V := by
    intro h
    exact zero_ne_one ((hm j hj x h).symm.trans hc.2.1)
  refine ⟨j, le_max_left _ _, x, hnv, hc, fun d hd =>
    ⟨hm j hj d hd, hm (j+1) (by omega) d hd⟩, ?_⟩
  intro i hi d hd
  by_contra hng
  exact hex (mem_active.mpr ⟨hx', i, hi, d, hd, hng⟩)

end
end Minima
