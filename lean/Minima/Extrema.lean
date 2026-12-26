import Minima.Points

/-!
# Exact minima at every level and simultaneous stability

The same statement applies to a Selmer corank, an analytic rank, or
a Mordell--Weil rank once parity, additivity and scarcity are supplied.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B I M : Type} [AddCommGroup D] [AddCommGroup B] [AddCommGroup M]
    {L : Places D B} {V U' : Finset D} {U T : Finset B} {F : Finset I}
    {good : I → D → Prop} {n a : ℕ}

/-- An additive invariant with a parity rule on rational twists. -/
structure Cost (L : Places D B) where
  r : D → ℕ
  sign : B → Bit
  localSum : LocalSum B sign
  parity : ∀ d, sign (L.loc d) ≠ 0 ↔ r d % 2 = 1

def Cost.hit (C : Cost L) (b : B) := C.sign b ≠ 0

def Cost.low (C : Cost L) (_ : Unit) (d : D) := C.r d ≤ 1

def total (r : D → ℕ) (V : Finset D) := ∑ d ∈ V, r d

theorem Cost.odd (C : Cost L) {d : D} (h : C.hit (L.loc d)) : 0 < C.r d := by
  have := (C.parity d).mp h
  omega

theorem Cost.small_value (C : Cost L) {d : D} (h : C.r d ≤ 1) :
    C.r d = if C.hit (L.loc d) then 1 else 0 := by
  have he : C.hit (L.loc d) ↔ C.r d % 2 = 1 := C.parity d
  split
  next h' =>
    have hx := he.mp h'
    omega
  next h' =>
    have hx := mt he.mpr h'
    omega

theorem min_bound [Binary D] (C : Cost L) (hz : C.hit 0) (ht : Optimal C.hit U T)
    (hv : Plane V) (hu : ∀ d ∈ V, L.loc d ∈ U) :
    V.card + C.r 0 * min V.card T.card ≤ (total C.r V + 1) * min V.card T.card :=
  rank_lower L.loc hz ht hv hu C.r (fun _ _ h => C.odd h)

theorem single_subfield [DecidableEq B] (C : Cost L) (hz : C.hit 0)
    (ht : Avoid C.hit T) (h : Stage L C.low {()} T n a V)
    (hj : Plane U') (hi : U' ⊆ V) :
    total C.r U' + 1 = C.r 0 + (zeroFibre L.loc U').card := by
  have eq := active_kernel (V := U') L.loc hz ht
    (fun d hd => h.lands (mem_image_of_mem _ (hi hd)))
  have e := exact_cost hj (p := C.hit ∘ L.loc) (by simpa using hz) C.r
    (fun d hd hn => C.small_value (h.small () (mem_singleton_self _) d (hi hd) hn))
  rw [eq] at e
  exact e

theorem single_eq [Binary D] [DecidableEq B] (C : Cost L) (hz : C.hit 0)
    (ht : Avoid C.hit T) (h : Stage L C.low {()} T n a V) :
    (total C.r V + 1) * min (2^n) T.card = 2^n + C.r 0 * min (2^n) T.card := by
  rw [single_subfield C hz ht h h.plane Subset.rfl, Nat.add_mul, h.kernel, Nat.add_comm]

theorem single_minimum [Binary D] [Binary B] (C : Cost L) (hz : C.hit 0)
    (ht : Optimal C.hit U T) (H : Inputs L C.low) :
    T.card ≤ 8 ∧
    (∀ V, Plane V → (∀ d ∈ V, L.loc d ∈ U) →
      V.card + C.r 0 * min V.card T.card ≤ (total C.r V + 1) * min V.card T.card) ∧
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧ ∀ n, Plane (s n) ∧
      (s n).card = 2^n ∧ (∀ d ∈ s n, L.loc d ∈ U) ∧
      (total C.r (s n) + 1) * min (2^n) T.card = 2^n + C.r 0 * min (2^n) T.card ∧
      ∀ J ⊆ s n, Plane J → total C.r J + 1 = C.r 0 + (zeroFibre L.loc J).card := by
  classical
  obtain ⟨s, hs, hs'⟩ := tower H {()} ht.avoid.1
  refine ⟨index_bound C.localSum hz (fun _ h => h) ht.avoid,
    fun _ => min_bound C hz ht, s, hs, ?_⟩
  intro n
  obtain ⟨_,h⟩ := hs' n
  exact ⟨h.plane,h.deg,fun _ hd => ht.inside (h.lands (mem_image_of_mem _ hd)),
    single_eq C hz ht.avoid h, fun _ hi hj => single_subfield C hz ht.avoid h hj hi⟩

/-- The inequality for the actual rank on the constructed tower uses
only its comparison with a parity-controlled cost. -/
theorem upper_comparison [DecidableEq B] (C : Cost L) (hz : C.hit 0)
    (ht : Avoid C.hit T) (h : Stage L C.low {()} T n a V)
    (r : D → ℕ) (hle : ∀ d, r d ≤ C.r d) :
    total r V + 1 ≤ r 0 + (zeroFibre L.loc V).card := by
  classical
  have e := single_subfield C hz ht h h.plane Subset.rfl
  have hsum := sum_le_sum (s := V.erase 0) (f := r) (g := C.r) (fun d _ => hle d)
  unfold total at *
  rw [← add_sum_erase V C.r h.plane.zero] at e
  rw [← add_sum_erase V r h.plane.zero]
  omega

theorem positive_rank [Binary D] [Binary B] (C : Cost L) (hz : C.hit 0)
    (ht : Optimal C.hit U T) (H : Inputs L C.low) (r : D → ℕ)
    (pos : ∀ d, C.hit (L.loc d) → 0 < r d) (cmp : ∀ d, r d ≤ C.r d) :
    (∀ V, Plane V → (∀ d ∈ V, L.loc d ∈ U) →
      V.card + r 0 * min V.card T.card ≤ (total r V + 1) * min V.card T.card) ∧
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧ ∀ n, Plane (s n) ∧
      (s n).card = 2^n ∧ (∀ d ∈ s n, L.loc d ∈ U) ∧
      (total r (s n) + 1) * min (2^n) T.card = 2^n + r 0 * min (2^n) T.card := by
  classical
  have lo : ∀ V, Plane V → (∀ d ∈ V, L.loc d ∈ U) →
      V.card + r 0 * min V.card T.card ≤ (total r V + 1) * min V.card T.card :=
    fun _ hv hu => rank_lower L.loc hz ht hv hu r (fun d _ => pos d)
  obtain ⟨s,hs,hs'⟩ := tower H {()} ht.avoid.1
  refine ⟨lo,s,hs,?_⟩
  intro n
  obtain ⟨_,h⟩ := hs' n
  have inside : ∀ d ∈ s n, L.loc d ∈ U :=
    fun _ hd => ht.inside (h.lands (mem_image_of_mem _ hd))
  have a := lo (s n) h.plane inside
  rw [h.deg] at a
  have b := Nat.mul_le_mul_right (min (2^n) T.card)
    (upper_comparison C hz ht.avoid h r cmp)
  rw [Nat.add_mul (r 0), h.kernel, Nat.add_comm (r 0 * _)] at b
  exact ⟨h.plane,h.deg,inside,le_antisymm b a⟩

end
end Minima
