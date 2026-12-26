import Minima.Extrema

/-!
# Several curves, the field of a single point and the stable case
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B I M : Type} [AddCommGroup D] [AddCommGroup B] [AddCommGroup M]
    {L : Places D B} {V J : Finset D} {U T : Finset B} {n a : ℕ}

def anyOdd (C : I → Cost L) (F : Finset I) (b : B) : Prop := ∃ i ∈ F, (C i).hit b

def allLow (C : I → Cost L) (i : I) (d : D) : Prop := (C i).r d ≤ 1

def combined (C : I → Cost L) (F : Finset I) (d : D) : ℕ := ∑ i ∈ F, (C i).r d

variable {C : I → Cost L} {F : Finset I}

theorem combined_pos {d : D} (h : anyOdd C F (L.loc d)) :
    0 < combined C F d := by
  obtain ⟨i,hi,hn⟩ := h
  exact lt_of_lt_of_le ((C i).odd hn)
    (single_le_sum (f := fun i => (C i).r d) (fun _ _ => Nat.zero_le _) hi)

theorem combined_small [DecidableEq B] (h : Stage L (allLow C) F T n a V)
    {d : D} (hd : d ∈ V) (hne : d ≠ 0) (hp : ¬ anyOdd C F (L.loc d)) :
    combined C F d = 0 := by
  apply sum_eq_zero
  intro i hi
  have hn : ¬ (C i).hit (L.loc d) := fun he => hp ⟨i,hi,he⟩
  rw [(C i).small_value (h.small i hi d hd hne), if_neg hn]

theorem rank_support [DecidableEq B] (hz : anyOdd C F 0)
    (ht : Avoid (anyOdd C F) T) (h : Stage L (allLow C) F T n a V)
    (d : D) (hd : d ∈ V) :
    0 < combined C F d ↔ L.loc d = 0 := by
  constructor
  · intro hr
    by_contra hn
    have hd' : d ≠ 0 := fun eq => hn (eq ▸ map_zero L.loc)
    have ho : ¬ anyOdd C F (L.loc d) :=
      fun e => hn (ht.2 _ (h.lands (mem_image_of_mem _ hd)) e)
    exact hr.ne' (combined_small h hd hd' ho)
  · intro e
    apply combined_pos
    rwa [e]

theorem joint_minimum [Binary B] [Binary D]
    (hz : anyOdd C F 0) (ht : Optimal (anyOdd C F) U T)
    (H : Inputs L (allLow C)) (A : Points L M (combined C F)) :
    T.card ≤ 8 ∧
    (∀ V : Finset D, Plane V → (∀ d ∈ V, L.loc d ∈ U) →
      ∃ P, A.field P ⊆ V ∧ V.card ≤ (A.field P).card * min V.card T.card) ∧
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧ ∀ n, Plane (s n) ∧
      (s n).card = 2^n ∧ (∀ d ∈ s n, L.loc d ∈ U) ∧
      (zeroFibre L.loc (s n)).card * min (2^n) T.card = 2^n ∧
      ∀ J ⊆ s n, Plane J →
        (∀ P, A.field P ⊆ J ↔ A.field P ⊆ zeroFibre L.loc J) ∧
        ∃ P, A.field P = zeroFibre L.loc J := by
  classical
  obtain ⟨i,hi,ho⟩ := hz
  have q := index_bound (C i).localSum ho (fun _ hh => ⟨i,hi,hh⟩) ht.avoid
  obtain ⟨s,hs,hs'⟩ := tower H F ht.avoid.1
  refine ⟨q, fun _ hv hu =>
      A.lower_degree ⟨i,hi,ho⟩ ht hv hu (fun _ _ h => combined_pos h), s, hs, ?_⟩
  intro n
  obtain ⟨_,h⟩ := hs' n
  exact ⟨h.plane, h.deg, fun _ hd => ht.inside (h.lands (mem_image_of_mem _ hd)),
    h.kernel, fun _ hJ hj =>
      A.subfields h.marked (rank_support ⟨i,hi,ho⟩ ht.avoid h) hj hJ⟩

/-- Negative twists need only have positive rank. Parity of the actual
Mordell--Weil rank is not used. The corank controls all other summands. -/
theorem positive_minimum [Binary B] [Binary D]
    (hz : anyOdd C F 0) (ht : Optimal (anyOdd C F) U T)
    (H : Inputs L (allLow C)) {r : D → ℕ} (A : Points L M r)
    (upper : ∀ d, r d ≤ combined C F d)
    (pos : ∀ d, anyOdd C F (L.loc d) → 0 < r d) :
    (∀ V : Finset D, Plane V → (∀ d ∈ V, L.loc d ∈ U) →
      ∃ P, A.field P ⊆ V ∧ V.card ≤ (A.field P).card * min V.card T.card) ∧
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧ ∀ n, Plane (s n) ∧
      (s n).card = 2^n ∧ (∀ d ∈ s n, L.loc d ∈ U) ∧
      (zeroFibre L.loc (s n)).card * min (2^n) T.card = 2^n ∧
      ∀ J ⊆ s n, Plane J →
        (∀ P, A.field P ⊆ J ↔ A.field P ⊆ zeroFibre L.loc J) ∧
        ∃ P, A.field P = zeroFibre L.loc J := by
  classical
  obtain ⟨s,hs,hs'⟩ := tower H F ht.avoid.1
  refine ⟨fun _ hv hu => A.lower_degree hz ht hv hu (fun d _ => pos d), s,hs,?_⟩
  intro n
  obtain ⟨_,h⟩ := hs' n
  have hsup : ∀ d ∈ s n, 0 < r d ↔ L.loc d = 0 := by
    intro d hd
    refine ⟨fun hp => (rank_support hz ht.avoid h d hd).mp (hp.trans_le (upper d)), ?_⟩
    intro e
    exact pos d (by rwa [e])
  exact ⟨h.plane,h.deg,fun _ hd => ht.inside (h.lands (mem_image_of_mem _ hd)),
    h.kernel, fun _ hJ hj => A.subfields h.marked hsup hj hJ⟩

/-- Even if no negative twist is known to have positive rank, all points
descend to the zero fibre on the same simultaneous tower. -/
theorem family_descent [DecidableEq B] {r : D → ℕ} (A : Points L M r)
    (hz : anyOdd C F 0) (ht : Avoid (anyOdd C F) T)
    (upper : ∀ d, r d ≤ combined C F d)
    (h : Stage L (allLow C) F T n a V) (hi : J ⊆ V) :
    ∀ P, A.field P ⊆ J ↔ A.field P ⊆ zeroFibre L.loc J := by
  intro P
  constructor
  · intro hp d hd
    have h' := A.descend h.marked
      (fun e he hr => (rank_support hz ht h e he).mp (hr.trans_le (upper e))) P
      (Subset.trans hp hi)
    exact mem_zeroFibre.mpr ⟨hp hd,(mem_zeroFibre.mp (h' hd)).2⟩
  · exact fun h' => Subset.trans h' (active_le _ _)

/-- An upper comparison suffices for point stability. No parity assertion
about the actual ranks is used. At even base sign we take all local
images to be zero and use the full list of markers. -/
theorem stable_points {r : D → ℕ} (A : Points L M r)
    (hf : ∀ d ∈ V, d ≠ 0 → ∃ i, L.val i d = 1 ∧
      ∀ e ∈ V, L.val i e = L.val (i+1) e)
    (hs : ∀ d ∈ V, d ≠ 0 → r d = 0) :
    ∀ P, A.field P ⊆ V → A.field P = {0} := by
  intro P hp
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (A.plane P).zero)
  intro d hd
  rw [mem_singleton]
  by_contra hn
  obtain ⟨i, hi, he⟩ := hf d (hp hd) hn
  have h := A.pair_fixes P i (fun e h => he e (hp h)) (by
    intro e h hr
    by_cases h0 : e = 0
    · rw [h0, map_zero]
    · exact (hr.ne' (hs e (hp h) h0)).elim)
  exact zero_ne_one ((h _ hd).symm.trans hi)

theorem stable_tower [Binary D] [Binary B] (hz : ¬ anyOdd C F 0)
    (H : Inputs L (allLow C)) {r : D → ℕ}
    (hr : ∀ d, r d ≤ combined C F d) (A : Points L M r) :
    ∃ s : ℕ → Finset D, (∀ n, s n ⊆ s (n+1)) ∧ ∀ n, Plane (s n) ∧
      (s n).card = 2^n ∧ (∀ d ∈ s n, L.loc d = 0) ∧
      total r (s n) = r 0 ∧ ∀ P, A.field P ⊆ s n → A.field P = {0} := by
  classical
  obtain ⟨s,hs,hs'⟩ := tower H F (origin : Plane ({0} : Finset B))
  refine ⟨s,hs,?_⟩
  intro n
  obtain ⟨_,h⟩ := hs' n
  have loc : ∀ d ∈ s n, L.loc d = 0 :=
    fun _ hd => mem_singleton.mp (h.lands (mem_image_of_mem _ hd))
  have cost : ∀ d ∈ s n, d ≠ 0 → r d = 0 := by
    intro d hd hn
    have he := combined_small h hd hn (by rwa [loc d hd])
    exact Nat.eq_zero_of_le_zero ((hr d).trans he.le)
  refine ⟨h.plane,h.deg,loc,even_cost h.plane r cost,stable_points A ?_ cost⟩
  intro d hd hn
  obtain ⟨i,_,hi,he⟩ := h.allMarkers d hd hn
  exact ⟨i,hi,he⟩

end
end Minima
