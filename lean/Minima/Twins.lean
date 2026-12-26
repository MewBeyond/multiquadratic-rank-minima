import Minima.Points

/-!
# Quadratic fields separating the point collections of isogenous curves

Two auxiliary primes divide the varying twist. Use good reduction on
the untwisted model over the ramified quadratic extension. After
untwisting, the reduction of every point is fixed by negation. At
these two primes the two-torsion of the losing curve is split.
-/

open Finset
open scoped Classical
namespace Minima.Twins
noncomputable section

/-- The discriminant of the quadratic factor and the numerator used in j. -/
theorem coefficients (t : ℤ) :
    let b := t^2 - 64
    b^2 - 4*(-16*b) = b*t^2 ∧
    (-2*b)^2 - 4*(b*t^2) = -256*b ∧
    b^2 - 3*(-16*b) = b*(t^2-16) ∧
    16*(-16*b)^2*(b*t^2) = 4096*b^3*t^2 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem between (t : ℤ) (ht : 37 ≤ t) :
    (t-1)^2 < t^2-64 ∧ t^2-64 < t^2 := by
  constructor <;> nlinarith

theorem nonsquare (t : ℤ) (ht : 37 ≤ t) (x : ℤ) : x^2 ≠ t^2 - 64 := by
  obtain ⟨ha,hb⟩ := between t ht
  by_cases hl : x ≤ -t
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : x+t ≤ 0) (by omega : x-t ≤ 0)]
  by_cases hr : t ≤ x
  · nlinarith [mul_nonneg (by omega : 0 ≤ x+t) (by omega : 0 ≤ x-t)]
  nlinarith [mul_nonneg (by omega : 0 ≤ t-1-x) (by omega : 0 ≤ t-1+x)]

variable {M R S : Type} [AddCommGroup M] [AddCommGroup R] [AddCommGroup S]

/-- On points over a quadratic extension, the anti-invariant rank
is bounded by c. Order zero denotes a point of infinite order. -/
structure Action (M : Type) [AddCommGroup M] (c : ℕ) where
  σ : M →+ M
  order : M → ℕ
  unit : ∀ T, order T = 1 → T = 0
  finite : c = 0 → ∀ P, order (σ P - P) ≠ 0

variable {c : ℕ}

/-- One odd residue characteristic. The map into R includes the
identification with the untwisted curve before reducing. -/
structure Test (A : Action M c) (R : Type) [AddCommGroup R] where
  p : ℕ
  prime : p.Prime
  red : M →+ R
  frob : R → R
  inertia : ∀ P, red (-P) = red P
  lift : ∀ P, red (A.σ P) = frob (red P)
  split : ∀ T, -T = T → frob T = T
  kernel : ∀ T, A.order T ≠ 0 → red T = 0 → ∃ n : ℕ, A.order T = p^n

variable {A : Action M c}

theorem Test.vanish (u : Test A R) (P : M) : u.red (A.σ P - P) = 0 := by
  have h := u.inertia P
  rw [map_neg] at h
  rw [map_sub,u.lift,u.split (u.red P) h,sub_self]

theorem fixed (u : Test A R) (v : Test A S) (hp : u.p ≠ v.p) (hc : c = 0) (P : M) :
    A.σ P = P := by
  have ht := A.finite hc P
  obtain ⟨i,hi⟩ := u.kernel _ ht (u.vanish P)
  obtain ⟨j,hj⟩ := v.kernel _ ht (v.vanish P)
  have h := Nat.coprime_pow_primes i j u.prime v.prime hp
  rw [← hi,← hj] at h
  apply sub_eq_zero.mp
  exact A.unit _ (by simpa [Nat.Coprime] using h)

/-- g is membership of the quadratic field in the second point
collection. On the first curve a new two-torsion point witnesses
membership. No rank condition enters a certificate. -/
def Certificate (c : ℕ) (g : Prop) : Prop :=
  ∃ (M R S : Type) (_ : AddCommGroup M) (_ : AddCommGroup R) (_ : AddCommGroup S)
    (A : Action M c) (u : Test A R) (v : Test A S),
    u.p ≠ v.p ∧ (g ↔ ∃ P, A.σ P ≠ P)

theorem excludes {g : Prop} (h : Certificate c g) (hz : c = 0) : ¬ g := by
  obtain ⟨M,R,S,iM,iR,iS,A,u,v,hp,hg⟩ := h
  intro h'
  obtain ⟨P,hn⟩ := hg.mp h'
  exact hn (fixed u v hp hz P)

variable {X Y : Type} {s : ℕ → Finset X}

/-- Opposite signs, two upper bounds and the local certificates
force one of the two specified quadratic fields to distinguish the curves. -/
theorem distinguish {l r : Y → Prop} {a b : Y} {i j : ℕ}
    (ha : l a) (hb : r b) (he : i % 2 ≠ j % 2)
    (hi : i ≤ 1) (hj : j ≤ 1)
    (hl : Certificate i (r a)) (hr : Certificate j (l b)) :
    (l a ∧ ¬ r a) ∨ (r b ∧ ¬ l b) := by
  rcases (show i = 0 ∨ j = 0 by omega) with h | h
  · exact .inl ⟨ha,excludes hl h⟩
  · exact .inr ⟨hb,excludes hr h⟩

theorem thin_mono {p q : X → Prop} (h : Thin s q) (hi : ∀ x, p x → q x) : Thin s p := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  have hle : active p (s n) ⊆ active q (s n) :=
    fun x hx => mem_active.mpr ⟨(mem_active.mp hx).1,hi x (mem_active.mp hx).2⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left k (card_le_card hle)) (hN n hn)

/-- Each exception is one-variable. In the application i and j are
the coranks on two fixed translates. The other exceptional sets are
controlled by a sieve for two prime factors of the varying twist. -/
theorem density (l r : X → Y → Prop) (a b : Y) (i j : X → ℕ)
    (ha : ∀ x, l x a) (hb : ∀ x, r x b)
    (he : ∀ x, i x % 2 ≠ j x % 2)
    (hi : Thin s (fun x => ¬ i x ≤ 1)) (hj : Thin s (fun x => ¬ j x ≤ 1))
    (hl : Thin s (fun x => ¬ Certificate (i x) (r x a)))
    (hr : Thin s (fun x => ¬ Certificate (j x) (l x b))) :
    Thin s (fun x => ¬ ((l x a ∧ ¬ r x a) ∨ (r x b ∧ ¬ l x b))) := by
  apply thin_mono (thin_union (thin_union hi hj) (thin_union hl hr))
  intro x hn
  by_contra! h
  exact hn (distinguish (ha x) (hb x) (he x) h.1.1 h.1.2 h.2.1 h.2.2)

/-- Amplification. A torsion point defined by b and a sum of independent
components on W generate the compositum as the field of one point. -/
theorem adjoin {D B : Type} [AddCommGroup D] [Binary D] [DecidableEq D] [AddCommGroup B]
    {L : Places D B} {r : D → ℕ} (P : Points L M r)
    (neg : ∀ Q, P.field (-Q) = P.field Q)
    {W : Finset D} (hw : Plane W) {b : D} (T : M)
    (hb : b ∈ P.field T) (ht : P.field T ⊆ grow W b)
    (hz : ∀ d, ¬ P.component T d)
    (hpos : ∀ d ∈ W, d ≠ 0 → 0 < r d) :
    ∃ Q, P.field Q = grow W b := by
  classical
  obtain ⟨Q,hq,hc⟩ := P.assemble hw (W.erase 0) (erase_subset _ _)
    (fun d hd => hpos d (mem_erase.mp hd).2 (mem_erase.mp hd).1)
  have hi : W ⊆ P.field (Q+T) := by
    intro d hd
    by_cases he : d = 0
    · rw [he]
      exact (P.plane _).zero
    exact P.defined _ _ (P.add Q T d ((hc _).mpr (mem_erase.mpr ⟨he,hd⟩)) (hz d))
  have hinv : P.field (-Q) ⊆ P.field (Q+T) := by rw [neg]; exact Subset.trans hq hi
  have hs := P.sum (P.plane (Q+T)) (-Q) (Q+T) hinv Subset.rfl
  rw [← add_assoc,neg_add_cancel,zero_add] at hs
  exact ⟨Q+T, Subset.antisymm (P.sum (hw.grow_closed b) _ _
    (Subset.trans hq (old_le _ _)) ht) (grow_le (P.plane _) hi (hs hb))⟩

end
end Minima.Twins
