import Minima.Selection
import Minima.Fibres

/-!
# Pairs of ramified good primes

The two inertia elements have the same restriction to the finite layer.
Each such pair detects a direction outside the zero fibre.
-/

open Finset
open scoped Classical
namespace Minima

variable {D B : Type} [AddCommGroup D] [AddCommGroup B]
    {V : Finset D} {x : D} {L : Places D B} {j a : ℕ}

/-- A pair has equal actions and annihilates the zero fibre. -/
def Pair (L : Places D B) (V : Finset D) (i : ℕ) : Prop :=
  ∀ y ∈ V, L.val i y = L.val (i+1) y ∧ (L.loc y = 0 → L.val i y = 0)

def Framed (L : Places D B) (V : Finset D) (a : ℕ) : Prop :=
  ∀ y ∈ V, L.loc y ≠ 0 → ∃ i, i + 1 < a ∧ L.val i y = 1 ∧ Pair L V i

variable [DecidableEq D] [DecidableEq B] [Binary B]

omit [DecidableEq D] in
theorem old_zero {b : B} (hc : Cell L b j x)
    (hb : b = 0 ∨ b ∉ V.image L.loc) {v : D} (hv : v ∈ V)
    (hz : L.loc (x + v) = 0) : b = 0 ∧ L.loc v = 0 := by
  rw [map_add, hc.1] at hz
  have eq := eq_of_sum_zero hz
  rcases hb with rfl | hn
  · exact ⟨rfl, eq.symm⟩
  · exact (hn (mem_image.mpr ⟨v,hv,eq.symm⟩)).elim

theorem Pair.extend {i} (hi : i + 1 < j)
    {b : B} (hc : Cell L b j x)
    (hb : b = 0 ∨ b ∉ V.image L.loc) (h : Pair L V i) :
    Pair L (grow V x) i := by
  intro y hy
  rcases in_grow.mp hy with hy | ⟨v, hv, rfl⟩
  · exact h y hy
  · rw [map_add, map_add (L.val (i+1)), hc.2.2.2 i (by omega),
        hc.2.2.2 _ hi, zero_add, zero_add]
    exact ⟨(h v hv).1, fun hz => (h v hv).2 (old_zero hc hb hv hz).2⟩

theorem frame_extend {b : B} (ha : a ≤ j) (hf : Framed L V a)
    (hc : Cell L b j x) (hb : b = 0 ∨ b ∉ V.image L.loc)
    (hv : ∀ d ∈ V, L.val j d = 0 ∧ L.val (j+1) d = 0) :
    Framed L (grow V x) (j+2) := by
  intro y hy hn
  rcases in_grow.mp hy with hy | ⟨v, hv', rfl⟩
  · obtain ⟨i,hi,he,hp⟩ := hf y hy hn
    exact ⟨i, by omega, he, hp.extend (by omega : i + 1 < j) hc hb⟩
  · by_cases hz : b = 0
    · rw [map_add, hc.1, hz, zero_add] at hn
      obtain ⟨i,hi,he,hp⟩ := hf v hv' hn
      refine ⟨i, by omega, ?_, hp.extend (by omega : i + 1 < j) hc hb⟩
      rw [map_add, hc.2.2.2 i (by omega), zero_add, he]
    · refine ⟨j, by omega, ?_, ?_⟩
      · rw [map_add, hc.2.1, (hv v hv').1, add_zero]
      · intro z h
        rcases in_grow.mp h with h | ⟨w,hw,rfl⟩
        · exact ⟨(hv z h).1.trans (hv z h).2.symm, fun _ => (hv z h).1⟩
        · refine ⟨?_, fun e => (hz (old_zero hc hb hw e).1).elim⟩
          rw [map_add, map_add, hc.2.1, hc.2.2.1, (hv w hw).1, (hv w hw).2]

/-- For stability at positive sign all directions, including the kernel,
need to be separated. -/
def Marked (L : Places D B) (V : Finset D) (a : ℕ) : Prop :=
  ∀ y ∈ V, y ≠ 0 → ∃ i, i + 1 < a ∧ L.val i y = 1 ∧
    ∀ z ∈ V, L.val i z = L.val (i+1) z

omit [DecidableEq B] [Binary B] in
theorem marked_extend {b : B} (ha : a ≤ j) (hf : Marked L V a)
    (hc : Cell L b j x) (hv : ∀ d ∈ V, L.val j d = 0 ∧ L.val (j+1) d = 0) :
    Marked L (grow V x) (j+2) := by
  intro y hy hn
  rcases in_grow.mp hy with hy | ⟨v, hv', rfl⟩
  · obtain ⟨i,hi,he,hp⟩ := hf y hy hn
    refine ⟨i, by omega, he, ?_⟩
    intro z hz
    rcases in_grow.mp hz with hz | ⟨w,hw,rfl⟩
    · exact hp z hz
    · rw [map_add, map_add, hc.2.2.2 i (by omega), hc.2.2.2 (i+1) (by omega), hp w hw]
  · refine ⟨j, by omega, ?_, ?_⟩
    · rw [map_add, hc.2.1, (hv v hv').1, add_zero]
    · intro z hz
      rcases in_grow.mp hz with hz | ⟨w,hw,rfl⟩
      · exact (hv z hz).1.trans (hv z hz).2.symm
      · rw [map_add, map_add, hc.2.1, hc.2.2.1, (hv w hw).1, (hv w hw).2]

end Minima
