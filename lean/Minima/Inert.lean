import Minima.Fibres
import Minima.Local

/-!
# Twists supported away from primes split in the field of square root of five

The parameter h is the squarefree representative of 3d. In the two
isogeny descents the models have coefficients (5h,5h²) and (-10h,5h²).
The hypotheses describe the residue equations of a putative local point,
the real-place sign test and the exact-sequence bounds.
-/

open Finset
open scoped Classical
namespace Minima.Inert
noncomputable section

/-- Over any residue field where five is nonsquare, both quadratic
forms are anisotropic. The argument works in characteristic three. -/
theorem anisotropic {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    (ns : ∀ z : F, z^2 ≠ 5) {a x y : F}
    (ha : a = 5 ∨ a = -10) (e : x^2 + a*x*y + 5*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    have hx : x^2 = 0 := by simpa using e
    exact ⟨sq_eq_zero_iff.mp hx,rfl⟩
  obtain ⟨b,hb,hd⟩ : ∃ b : F, b ≠ 0 ∧ a^2-20=5*b^2 := by
    rcases ha with rfl | rfl
    · exact ⟨1,one_ne_zero,by ring⟩
    · exact ⟨2*2,mul_ne_zero h2 h2,by ring⟩
  exfalso
  apply ns ((2*x+a*y)/(b*y))
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero hb hy))]
  calc
    _ = 4*(x^2+a*x*y+5*y^2)+(a^2-20)*y^2 := by ring
    _ = _ := by rw [e,hd]; ring

/-- If a new inert prime divides an isogeny class t, write t=pT and h=pH.
After division by p and multiplication by T the reduction has this form. -/
def ramified (A : ℤ) : Prop :=
  ∃ (F : Type) (_ : Field F) (T H u v : F),
    (2:F) ≠ 0 ∧ (∀ z : F, z^2 ≠ 5) ∧ T ≠ 0 ∧ H ≠ 0 ∧
    (u ≠ 0 ∨ v ≠ 0) ∧
    (T*u^2)^2 + (A:F)*(T*u^2)*(H*v^2) + 5*(H*v^2)^2 = 0

theorem no_ramification {A : ℤ} (ha : A = 5 ∨ A = -10) : ¬ ramified A := by
  rintro ⟨F,inst,T,H,u,v,h2,ns,ht,hh,huv,e⟩
  have ha' : (A:F) = 5 ∨ (A:F) = -10 := by
    rcases ha with rfl | rfl <;> norm_num
  obtain ⟨h,k⟩ := anisotropic h2 ns ha' e
  rcases huv with hu | hv
  · exact mul_ne_zero ht (pow_ne_zero 2 hu) h
  · exact mul_ne_zero hh (pow_ne_zero 2 hv) k

def shortList : Finset ℤ := {1,-1,2,-2,5,-5,10,-10}

def unitPart (t : ℤ) : ZMod 5 :=
  if 5 ∣ t then ((t / 5 : ℤ) : ZMod 5) else (t : ZMod 5)

theorem test_five : ∀ t ∈ shortList, (∃ z : ZMod 5, z^2 = unitPart t) →
    t ∈ ({1,-1,5,-5} : Finset ℤ) := by
  decide +kernel

/-- The two normalized charts at five. If k ≤ e the term x² dominates.
If k ≥ e+1 the term 5h² dominates. The test concerns the unit part. -/
theorem five_dominance (k e : ℤ) :
    (k ≤ e ∧ 2*k < 1+e+k ∧ 2*k < 1+2*e) ∨
    (e+1 ≤ k ∧ 1+2*e < 2*k ∧ 1+2*e < 1+e+k) := by omega

structure Descent where
  image : ℤ → Finset ℤ
  support : ∀ A, A = 5 ∨ A = -10 → ∀ t ∈ image A, t ∈ shortList ∨ ramified A
  unit : ∀ A, A = 5 ∨ A = -10 → ∀ t ∈ image A, ∃ z : ZMod 5, z^2 = unitPart t
  realPlace : (∀ t ∈ image 5, 0 < t) ∨ (∀ t ∈ image (-10), 0 < t)
  sel : ℕ
  corank : ℕ
  isogeny : 2 * sel ≤ (image 5).card * (image (-10)).card
  kummer : 2 ^ (1 + corank) ≤ sel

variable (S : Descent)

theorem Descent.limited {A : ℤ} (ha : A = 5 ∨ A = -10) :
    S.image A ⊆ {1,-1,5,-5} := by
  intro t ht
  apply test_five t _ (S.unit A ha t ht)
  exact (S.support A ha t ht).resolve_right (no_ramification ha)

theorem Descent.positive {A : ℤ} (ha : A = 5 ∨ A = -10)
    (hp : ∀ t ∈ S.image A, 0 < t) : S.image A ⊆ {1,5} := by
  intro t ht
  have h := S.limited ha ht
  have ht' := hp t ht
  simp only [mem_insert,mem_singleton] at h ⊢
  omega

theorem Descent.low : S.sel ≤ 4 ∧ S.corank ≤ 1 := by
  have left : (S.image 5).card ≤ 4 := (card_le_card (S.limited (.inl rfl))).trans (by decide)
  have right : (S.image (-10)).card ≤ 4 := (card_le_card (S.limited (.inr rfl))).trans (by decide)
  have h : 2 * S.sel ≤ 8 := by
    apply S.isogeny.trans
    rcases S.realPlace with hp | hp
    · have hl : (S.image 5).card ≤ 2 :=
        (card_le_card (S.positive (.inl rfl) hp)).trans (by decide)
      exact Nat.mul_le_mul hl right
    · have hr : (S.image (-10)).card ≤ 2 :=
        (card_le_card (S.positive (.inr rfl) hp)).trans (by decide)
      exact Nat.mul_le_mul left hr
  refine ⟨by omega,?_⟩
  by_contra! bad
  have h' : 2^3 ≤ (2:ℕ)^(1+S.corank) := Nat.pow_le_pow_right (by decide) (by omega)
  have := S.kummer
  omega

theorem Descent.parity (b : Prop) [Decidable b]
    (p : S.corank % 2 = if b then 1 else 0) : S.corank = if b then 1 else 0 := by
  have low := S.low.2
  omega

variable {D B : Type} [AddCommGroup D] [AddCommGroup B]
    {V : Finset D} (π : D →+ B) (ψ : D →+ Bit)

def hit (d : D) : Prop := π d = 0 ↔ ψ d = 0

theorem sign_sum (R : D → Descent)
    (parity : ∀ d ∈ V, (R d).corank % 2 = if hit π ψ d then 1 else 0) :
    ∑ d ∈ V, (R d).corank = (active (hit π ψ) V).card := by
  calc
    _ = ∑ d ∈ V, if hit π ψ d then 1 else 0 :=
      sum_congr rfl fun d hd => (R d).parity _ (parity d hd)
    _ = _ := by rw [← sum_filter]; simp [active]

theorem toggle {x y : Bit} (hx : x ≠ 0) (hy : y ≠ 0) : x+y=0 := by
  have h : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a+b=0 := by decide
  exact h x y hx hy

theorem half [Binary D] (hv : Plane V) (hn : ¬ ∀ d ∈ V, ψ d = 0) :
    V.card ≤ 2*(active (hit π ψ) V).card := by
  classical
  have pair : ∃ a ∈ V, ∀ d ∈ V, ¬ hit π ψ d → hit π ψ (a+d) := by
    by_cases h : ∃ a ∈ V, π a=0 ∧ ψ a≠0
    · obtain ⟨a,ha,hπ,hψ⟩ := h
      refine ⟨a,ha,fun d _ hd => ?_⟩
      unfold hit at hd ⊢
      rw [map_add,hπ,zero_add,map_add]
      constructor
      · exact fun h0 => toggle hψ (fun z => hd (iff_of_true h0 z))
      · intro e
        by_contra he
        exact hd (iff_of_false he (fun z => hψ (by simpa [z] using e)))
    · push_neg at hn
      obtain ⟨a,ha,hψ⟩ := hn
      refine ⟨a,ha,fun d hd hh => ?_⟩
      have h0 : ψ d=0 := by
        by_contra h1
        exact hh (iff_of_false (fun h2 => h ⟨d,hd,h2,h1⟩) h1)
      have h1 : ψ (a+d) ≠ 0 := by simpa [map_add,h0] using hψ
      exact iff_of_false (fun h2 => h ⟨a+d,hv.add ha hd,h2,h1⟩) h1
  obtain ⟨a,ha,h⟩ := pair
  let A := active (hit π ψ) V
  have sub : V ⊆ A ∪ shift a A := by
    intro d hd
    by_cases he : hit π ψ d
    · exact mem_union.mpr (.inl (mem_active.mpr ⟨hd,he⟩))
    · exact mem_union.mpr (.inr (in_shift.mpr
        ⟨a+d,mem_active.mpr ⟨hv.add ha hd,h d hd he⟩,twice_left a d⟩))
  have hle := (card_le_card sub).trans (card_union_le _ _)
  rw [card_shift,← two_mul] at hle
  exact hle

theorem criterion [Binary D] [DecidableEq B] (hv : Plane V) :
    8*(active (hit π ψ) V).card = V.card ↔
      (∀ d ∈ V, ψ d = 0) ∧ (V.image π).card = 8 := by
  by_cases h : ∀ d ∈ V, ψ d = 0
  · have he : active (hit π ψ) V = zeroFibre π V := by
      ext d
      simp only [mem_active,mem_zeroFibre,hit]
      exact ⟨fun ⟨hd,hh⟩ => ⟨hd,hh.mpr (h d hd)⟩,
        fun ⟨hd,hh⟩ => ⟨hd,iff_of_true hh (h d hd)⟩⟩
    rw [he, and_iff_right h, Nat.mul_comm, fibre_size π hv]
    exact ⟨fun e => (Nat.eq_of_mul_eq_mul_left (plane_zeroFibre π hv).pos e).symm,
           fun e => by rw [e]⟩
  · have hl := half π ψ hv h
    have hp := hv.pos
    exact iff_of_false (by omega) (fun e => h e.1)

end
end Minima.Inert
