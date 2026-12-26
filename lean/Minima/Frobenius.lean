import Minima.Separation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Signed Frobenius cells

A row contains the value of a quadratic character times the prescribed
sign of that character on the cell. The odd trace statistic is read on
rational twists. The central loss is charged only once, globally.
-/

open Finset
open scoped Classical
namespace Minima
namespace Frob
noncomputable section

variable {Ω Γ : Type}

def mass (S : Finset Ω) (w f : Ω → ℝ) := ∑ p ∈ S, w p * f p

structure Test (S : Finset Ω) (R : Finset Γ) (one : Γ)
    (w y mid cell yes : Ω → ℝ) (row : Γ → Ω → ℝ) (X E c : ℝ) : Prop where
  present : one ∈ R
  weights : ∀ p ∈ S, 0 ≤ w p
  matchIndicator : ∀ p ∈ S, cell p = 0 ∨ cell p = 1
  centre : ∀ p ∈ S, 0 ≤ mid p
  partition : ∀ p ∈ S, 2 * yes p = 1 + y p - mid p
  orthogonal : ∀ p ∈ S, ∑ i ∈ R, row i p = (R.card : ℝ) * cell p
  primes : ∀ i ∈ R, (if i = one then X else 0) - E ≤ mass S w (row i)
  odd : ∀ i ∈ R, -E ≤ mass S w (fun p => row i p * y p)
  central : mass S w mid ≤ c * X + E

variable {S : Finset Ω} {R : Finset Γ} {one : Γ} {w y mid cell yes : Ω → ℝ}
    {row : Γ → Ω → ℝ} {X E c : ℝ}

theorem recombine (f : Ω → ℝ)
    (h : ∀ p ∈ S, ∑ i ∈ R, row i p = (R.card : ℝ) * cell p) :
    ∑ i ∈ R, mass S w (fun p => row i p * f p) =
      (R.card : ℝ) * mass S w (fun p => cell p * f p) := by
  unfold mass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum, ← sum_mul, h p hp]
  ring

theorem cell_bound (H : Test S R one w y mid cell yes row X E c) :
    (1 - (R.card : ℝ) * c) * X - 3 * (R.card : ℝ) * E ≤
      2 * (R.card : ℝ) * mass S w (fun p => cell p * yes p) := by
  classical
  have ha := sum_le_sum H.primes
  have hb := sum_le_sum H.odd
  have rone := recombine (w := w) (fun _ => 1) H.orthogonal
  simp only [mul_one] at rone
  rw [rone, sum_sub_distrib, sum_ite_eq', if_pos H.present, sum_const, nsmul_eq_mul] at ha
  rw [recombine y H.orthogonal, sum_const, nsmul_eq_mul] at hb
  have hc : mass S w cell + mass S w (fun p => cell p * y p) - mass S w mid ≤
      2 * mass S w (fun p => cell p * yes p) := by
    unfold mass
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro p hp
    rcases H.matchIndicator p hp with h | h
    · simp only [h, mul_zero, zero_mul, add_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (H.weights p hp) (H.centre p hp))
    · simp only [h, mul_one, one_mul]
      nlinarith only [congrArg (fun b => w p * b) (H.partition p hp)]
  have hD : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
  linarith only [ha, hb, mul_le_mul_of_nonneg_left H.central hD,
    mul_le_mul_of_nonneg_left hc hD]

theorem large_cell (H : Test S R one w y mid cell yes row X E c)
    (hx : 0 < X) (hc : (R.card : ℝ) * c ≤ 1/6)
    (he : (R.card : ℝ) * E ≤ X / 9) :
    X ≤ 4 * (R.card : ℝ) * mass S w (fun p => cell p * yes p) := by
  linarith only [cell_bound H, he, mul_le_mul_of_nonneg_right hc hx.le]

theorem survives (H : Test S R one w y mid cell yes row X E c)
    (hx : 0 < X) (hc : (R.card : ℝ) * c ≤ 1/6)
    (he : (R.card : ℝ) * E ≤ X / 9)
    (keep : Ω → Prop) (del : ℝ)
    (deleted : 4 * (R.card : ℝ) * del < X)
    (lost : mass S w (fun p => if keep p then 0 else cell p * yes p) ≤ del) :
    ∃ p ∈ S, keep p ∧ cell p * yes p ≠ 0 := by
  by_contra! bad
  have eq : mass S w (fun p => if keep p then 0 else cell p * yes p) =
      mass S w (fun p => cell p * yes p) := by
    unfold mass
    apply sum_congr rfl
    intro p hp
    by_cases hk : keep p
    · simp only [if_pos hk, bad p hp hk]
    · simp only [if_neg hk]
  rw [eq] at lost
  exact deleted.not_ge ((large_cell H hx hc he).trans
    (mul_le_mul_of_nonneg_left lost (by positivity)))

/-- A fresh row test for each nonzero character. The error does not
depend on the number of characters. -/
theorem generate {G : Type} [AddCommGroup G] [Binary G] [Fintype G]
    (fr : Ω → G) (keep tail : Ω → Prop)
    (hx : 0 < X) (hc : 2*c ≤ 1/6) (he : 2*E ≤ X/9)
    (hr : ∀ χ : G →+ Bit, χ ≠ 0 →
      ∃ cell : Ω → ℝ, ∃ row : Bool → Ω → ℝ,
        Test S univ false w y mid cell yes row X E c ∧
        (∀ p ∈ S, cell p*yes p ≠ 0 → tail p ∧ χ (fr p) = 1) ∧
        8 * mass S w (fun p => if keep p then 0 else cell p * yes p) < X)
    {W : Finset G} (hw : Plane W)
    (hs : ∀ p ∈ S, keep p → tail p → fr p ∈ W) : W = univ := by
  classical
  apply eq_univ_of_forall
  intro g
  by_contra hn
  obtain ⟨χ, hχ, hW⟩ := separate hw hn
  have ne : χ ≠ 0 := by intro ha; simp [ha] at hχ
  obtain ⟨cell,row,ht,hp,hd⟩ := hr χ ne
  have hc' : ((univ : Finset Bool).card : ℝ) * c ≤ 1/6 := by simpa using hc
  have he' : ((univ : Finset Bool).card : ℝ) * E ≤ X/9 := by simpa using he
  have del : 4*((univ : Finset Bool).card : ℝ) *
      mass S w (fun p => if keep p then 0 else cell p * yes p) < X := by
    norm_num
    exact hd
  obtain ⟨p,hm,hk,hp'⟩ := survives ht hx hc' he' keep _ del le_rfl
  obtain ⟨htail, hval⟩ := hp p hm hp'
  exact zero_ne_one ((hW _ (hs p hm hk htail)).symm.trans hval)

end
end Frob
end Minima
