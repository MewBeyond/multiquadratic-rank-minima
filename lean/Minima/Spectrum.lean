import Minima.Twins

/-!
# Varying the twist over a fixed multiquadratic field

The case without visible two-torsion only requires killing twice the
Galois difference. The point attaining the maximal subfield uses a
torsion point and the nonzero projections of the free part.
-/

open Finset
open scoped Classical
namespace Minima.Twins
noncomputable section

variable {X R S : Type} [AddCommGroup X] [AddCommGroup R] [AddCommGroup S]
    {c : ℕ} {A : Action X c}

/-- At a ramified prime the reduction of any point on the untwisted
model is killed by two. No splitting in the two-torsion field is used. -/
structure Weak (A : Action X c) (R : Type) [AddCommGroup R] where
  p : ℕ
  prime : p.Prime
  red : X →+ R
  inertia : ∀ P, red (-P) = red P
  kernel : ∀ T, A.order T ≠ 0 → red T = 0 → ∃ n : ℕ, A.order T = p^n

theorem Weak.twice (u : Weak A R) (P : X) : u.red (P+P) = 0 := by
  have he := u.inertia P
  rw [map_neg] at he
  rw [map_add]
  calc
    _ = -u.red P + u.red P := congrArg (fun a => a + u.red P) he.symm
    _ = 0 := neg_add_cancel _

theorem no_two (u : Weak A R) (v : Weak A S) (hp : u.p ≠ v.p)
    (h₂ : ∀ T : X, T+T = 0 → T = 0)
    (hd : ∀ T, A.order T ≠ 0 → A.order (T+T) ≠ 0)
    (hc : c = 0) (P : X) : A.σ P = P := by
  let T := A.σ P - P
  have ht := hd T (A.finite hc P)
  obtain ⟨i,hi⟩ := u.kernel _ ht (u.twice T)
  obtain ⟨j,hj⟩ := v.kernel _ ht (v.twice T)
  have h := Nat.coprime_pow_primes i j u.prime v.prime hp
  rw [← hi,← hj] at h
  exact sub_eq_zero.mp (h₂ T (A.unit _ (by simpa [Nat.Coprime] using h)))

def Paired (A : Action X c) : Prop :=
  ∃ (R S : Type) (_ : AddCommGroup R) (_ : AddCommGroup S),
    (∃ (u : Test A R) (v : Test A S), u.p ≠ v.p) ∨
    ((∀ T : X, T+T = 0 → T = 0) ∧ (∀ T, A.order T ≠ 0 → A.order (T+T) ≠ 0) ∧
      ∃ (u : Weak A R) (v : Weak A S), u.p ≠ v.p)

theorem Paired.fixes (h : Paired A) (hc : c = 0) (P : X) : A.σ P = P := by
  obtain ⟨R,S,iR,iS,h⟩ := h
  rcases h with ⟨u,v,hp⟩ | ⟨h₂,hd,u,v,hp⟩
  · exact fixed u v hp hc P
  · exact no_two u v hp h₂ hd hc P

variable {D B M : Type} [AddCommGroup D] [AddCommGroup B] [AddCommGroup M]
    {L : Places D B} {r : D → ℕ} {V W : Finset D}

/-- For a direction outside W take a separating automorphism, its
action on the local group X of points defined over V, and two primes.
The map to X is only used on points defined over V. -/
def Separation (P : Points L M r) (V W : Finset D) : Prop :=
  ∀ d ∈ V, d ∉ W →
    ∃ (g : D →+ Bit) (X : Type) (_ : AddCommGroup X) (toX : M → X)
      (c : ℕ) (A : Action X c),
      g d ≠ 0 ∧ (∀ u ∈ W, g u = 0) ∧ Paired A ∧
      ((∀ u ∈ V, 0 < r u → g u = 0) → c = 0) ∧
      (∀ Q, P.field Q ⊆ V → A.σ (toX Q) = toX Q → ∀ u ∈ P.field Q, g u = 0)

theorem descend (P : Points L M r) (hw : W ⊆ V)
    (hs : ∀ u ∈ V, 0 < r u → u ∈ W) (sep : Separation P V W) (Q : M) :
    P.field Q ⊆ V ↔ P.field Q ⊆ W := by
  refine ⟨?_,fun h => Subset.trans h hw⟩
  intro hq d hd
  by_contra hn
  obtain ⟨g,X,iX,toX,c,A,hg,hw',pair,hr,hact⟩ := sep d (hq hd) hn
  have hc := hr fun u hu hpos => hw' _ (hs u hu hpos)
  exact hg (hact Q hq (pair.fixes hc _) d hd)

theorem support_span (hv : Plane V) (r : D → ℕ) :
    ∃ U : Finset D, Plane U ∧ U ⊆ V ∧ (∀ u ∈ V, 0 < r u → u ∈ U) ∧
      ∀ W, Plane W → (∀ u ∈ V, 0 < r u → u ∈ W) → U ⊆ W := by
  let all := fun u : D => ∀ W, Plane W → (∀ d ∈ V, 0 < r d → d ∈ W) → u ∈ W
  have h : Plane (active all V) := by
    refine ⟨mem_active.mpr ⟨hv.zero,fun _ hw _ => hw.zero⟩,?_⟩
    intro x y hx hy
    obtain ⟨ha,hx'⟩ := mem_active.mp hx
    obtain ⟨hb,hy'⟩ := mem_active.mp hy
    exact mem_active.mpr ⟨hv.add ha hb,fun W hw hi => hw.add (hx' W hw hi) (hy' W hw hi)⟩
  exact ⟨_,h,active_le _ _,fun u hu hp => mem_active.mpr ⟨hu,fun _ _ hi => hi u hu hp⟩,
    fun W hw hi _ h' => (mem_active.mp h').2 W hw hi⟩

/-- W is specified by its universal property as the span of the rank
support and the field of the visible torsion point T. -/
theorem spectrum (P : Points L M r) (hv : Plane V) (hw : W ⊆ V)
    (neg : ∀ Q, P.field (-Q) = P.field Q)
    (T : M) (ht : P.field T ⊆ W) (hz : ∀ d, ¬ P.component T d)
    (hs : ∀ u ∈ V, 0 < r u → u ∈ W)
    (span : ∀ U, Plane U → P.field T ⊆ U → (∀ u ∈ V, 0 < r u → u ∈ U) → W ⊆ U)
    (sep : Separation P V W) :
    (∀ Q, P.field Q ⊆ V ↔ P.field Q ⊆ W) ∧ ∃ Q, P.field Q = W := by
  have upper := descend P hw hs sep
  refine ⟨upper,?_⟩
  obtain ⟨U,hU,hUv,hinc,hmin⟩ := support_span hv r
  obtain ⟨Q,hqu,hc⟩ := P.assemble hU (active (fun u => 0 < r u) V)
    (fun _ h => hinc _ (mem_active.mp h).1 (mem_active.mp h).2)
    (fun _ h => (mem_active.mp h).2)
  have hq := Subset.trans hqu hUv
  have hi := P.sum hv Q T hq (Subset.trans ht hw)
  have hr : ∀ u ∈ V, 0 < r u → u ∈ P.field (Q+T) := by
    intro u hu hp
    exact P.defined _ _ (P.add Q T u ((hc u).mpr (mem_active.mpr ⟨hu,hp⟩)) (hz u))
  have hq' : P.field (-Q) ⊆ P.field (Q+T) := by
    rw [neg]
    exact Subset.trans hqu (hmin _ (P.plane _) hr)
  have hT := P.sum (P.plane (Q+T)) (-Q) (Q+T) hq' Subset.rfl
  rw [← add_assoc,neg_add_cancel,zero_add] at hT
  exact ⟨Q+T,Subset.antisymm ((upper _).mp hi) (span _ (P.plane _) hT hr)⟩

end
end Minima.Twins
