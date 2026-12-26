import Minima.Families

/-!
# Leading coefficients

Use the ratio of the actual leading coefficient to the BSD prediction.
The maps below are the standard Weil restriction and isogeny input,
including the factors at two. They are not statements of rank minima.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B : Type} [AddCommGroup D] [AddCommGroup B]
    {L : Places D B} {V J U : Finset D} {T : Finset B}

/-- Separate the pointwise analytic and arithmetic hypotheses.
`C.r` is the full two-primary Selmer corank. `ratio` is the normalized
leading term, valued in the multiplicative monoid of positive reals. -/
structure Comparison (C : Cost L) (R : Type) [CommMonoid R] where
  mw : D → ℕ
  an : D → ℕ
  finiteSha : Finset D → Prop
  ratio : D → R
  relative : Finset D → R
  finite : ∀ W, Plane W → finiteSha W
  kummer : ∀ d, mw d = C.r d
  rank : ∀ d, an d = mw d
  low : ∀ d, C.r d ≤ 1 → ratio d = 1
  transport : ∀ W, Plane W → finiteSha W → relative W = ∏ d ∈ W, ratio d

variable {R : Type} [CommMonoid R] {C : Cost L} {a n : ℕ}

theorem Comparison.additive (A : Comparison C R) (V : Finset D) :
    total A.an V = total A.mw V ∧ total A.mw V = total C.r V :=
  ⟨sum_congr rfl (fun d _ => A.rank d), sum_congr rfl (fun d _ => A.kummer d)⟩

theorem Comparison.defect (A : Comparison C R) (hj : Plane J)
    (hl : ∀ d ∈ J, d ≠ 0 → C.r d ≤ 1) :
    A.finiteSha J ∧ A.relative J = A.ratio 0 ∧
    (A.relative J = 1 ↔ A.ratio 0 = 1) := by
  have main : A.relative J = A.ratio 0 := by
    rw [A.transport J hj (A.finite J hj)]
    exact prod_eq_single_of_mem 0 hj.zero (fun d hd hn => A.low d (hl d hd hn))
  exact ⟨A.finite J hj, main, by rw [main]⟩

theorem Comparison.stage [DecidableEq B] (A : Comparison C R)
    (h : Stage L C.low {()} T n a V) (hj : Plane J) (hi : J ⊆ V) :
    total A.an J = total A.mw J ∧ total A.mw J = total C.r J ∧ A.finiteSha J ∧
    A.relative J = A.ratio 0 ∧ (C.r 0 ≤ 1 → A.relative J = 1) := by
  obtain ⟨hf, hv, he⟩ := A.defect hj
    (fun d hd hn => h.small () (mem_singleton_self _) d (hi hd) hn)
  exact ⟨(A.additive J).1, (A.additive J).2, hf, hv, fun h0 => he.mpr (A.low 0 h0)⟩

/-- The exact tower is shared by the three additive invariants, all
subfield ratios, and the fields of definition. -/
theorem full_tower [Binary D] [Binary B] {M : Type} [AddCommGroup M]
    (A : Comparison C R) (P : Points L M A.mw)
    (hz : C.hit 0) (ht : Avoid C.hit T) (H : Inputs L C.low) :
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧
      ∀ n, Plane (s n) ∧ (s n).card = 2^n ∧
        (zeroFibre L.loc (s n)).card * min (2^n) T.card = 2^n ∧
        ∀ J ⊆ s n, Plane J →
          total A.an J = total A.mw J ∧ total A.mw J = total C.r J ∧
          total C.r J + 1 = C.r 0 + (zeroFibre L.loc J).card ∧
          A.finiteSha J ∧ A.relative J = A.ratio 0 ∧
          (C.r 0 ≤ 1 → A.relative J = 1) ∧
          (∀ Q, P.field Q ⊆ J ↔ P.field Q ⊆ zeroFibre L.loc J) ∧
          ∃ Q, P.field Q = zeroFibre L.loc J := by
  classical
  obtain ⟨s, hs, hs'⟩ := tower H {()} ht.1
  refine ⟨s, hs, ?_⟩
  intro n
  obtain ⟨_, h⟩ := hs' n
  refine ⟨h.plane,h.deg,h.kernel,?_⟩
  intro J hi hj
  obtain ⟨han,hmw,hf,he,hb⟩ := A.stage h hj hi
  refine ⟨han,hmw,single_subfield C hz ht h hj hi,hf,he,hb,
    P.subfields h.marked ?_ hj hi⟩
  intro d hd
  rw [A.kummer]
  constructor
  · intro hr
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    apply ht.2 _ (h.lands (mem_image_of_mem _ hd))
    by_contra hn
    have val := C.small_value (h.small () (mem_singleton_self _) d hd h0)
    rw [if_neg hn] at val
    exact hr.ne' val
  · intro e
    exact C.odd (by rwa [e])

end
end Minima
