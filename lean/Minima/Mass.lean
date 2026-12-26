import Minima.Inert
import Minima.Example
import Minima.Points
import Minima.Counting

/-!
# The count for twists supported away from split primes

The restriction of a character to the labels over a fixed odd residue
is either trivial or balanced. The main term is obtained from estimates
on ordered rows and an upper bound on dependent rows.
-/

open Finset
open scoped Classical
namespace Minima.Mass
noncomputable section

variable {X : Type} [AddCommGroup X] [Binary X] [Fintype X]

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

def coefficient (χ : X →+ Bit) : ℝ :=
  ∑ g ∈ (univ : Finset X).erase 0, sign (χ g)

omit [Binary X] in
theorem coefficient_zero : coefficient (0 : X →+ Bit) = (Fintype.card X:ℝ)-1 := by
  classical
  have h : 1 ≤ Fintype.card X := Fintype.card_pos
  simp [coefficient,sign,card_erase_of_mem (mem_univ (0:X)),Nat.cast_sub h]

theorem coefficient_nonzero (χ : X →+ Bit) (h : χ ≠ 0) : coefficient χ = -1 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra! he
    exact h (AddMonoidHom.ext he)
  have flip (g : X) : sign (χ (x+g)) = - sign (χ g) := by
    rw [map_add]
    by_cases h0 : χ g = 0
    · simp [sign,h0,hx]
    · simp [sign,h0,Inert.toggle hx h0]
  have perm : Function.Bijective (fun g : X => x+g) :=
    Function.Involutive.bijective (fun g => twice_left x g)
  have hz : (∑ g : X, sign (χ g)) = 0 := by
    have e : (∑ g : X, sign (χ (x+g))) = ∑ g : X, sign (χ g) :=
      Equiv.sum_comp (Equiv.ofBijective (fun g : X => x+g) perm) (fun g => sign (χ g))
    simp_rw [flip,sum_neg_distrib] at e
    linarith
  have hd := add_sum_erase (univ : Finset X) (fun g => sign (χ g)) (mem_univ (0:X))
  dsimp only at hd
  rw [hz,map_zero,show sign 0 = 1 by simp [sign]] at hd
  unfold coefficient
  linarith

/-- Strict loss in the coefficient of log(1/s) for every nonconstant
Fourier row. The rows here are the restrictions to the four unit residues. -/
theorem gap {I : Type} (S : Finset I) (χ : I → X →+ Bit)
    (hn : ∃ i ∈ S, χ i ≠ 0) :
    (∑ i ∈ S, coefficient (χ i)) < S.card * ((Fintype.card X:ℝ)-1) := by
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_lt_sum
  · intro i _
    by_cases hz : χ i = 0
    · rw [hz,coefficient_zero]
    · rw [coefficient_nonzero _ hz]; linarith
  · obtain ⟨i,hi,he⟩ := hn
    exact ⟨i,hi,by rw [coefficient_nonzero _ he]; linarith⟩

theorem dyadic {v l : ℕ} (hk : 8*v = 2*l) :
    v*(0+0+2+2+3+3+3+3) = 4*l := by omega

variable {I J : Type} [DecidableEq J]

def factor (z v : J) : ℝ := if v = z then 1 else 1/5

theorem factor_sum (B : Finset I) (V : Finset J) (z : J) (hz : z ∈ V) :
    ∑ _i ∈ B, ∑ v ∈ V, factor z v =
      B.card * (1+((V.card:ℝ)-1)/5) := by
  have h : ∑ v ∈ V, factor z v = 1+((V.card:ℝ)-1)/5 := by
    rw [← add_sum_erase V (factor z) hz]
    have he : ∑ v ∈ V.erase z, factor z v = ∑ _v ∈ V.erase z, (1:ℝ)/5 :=
      sum_congr rfl fun v hv => if_neg (mem_erase.mp hv).1
    have hp : 1 ≤ V.card := card_pos.mpr ⟨z,hz⟩
    rw [he,sum_const,card_erase_of_mem hz,nsmul_eq_mul,Nat.cast_sub hp]
    simp only [factor,if_true,Nat.cast_one]
    ring
  simp only [h,sum_const,nsmul_eq_mul]

/-- Relative error with respect to a positive main term. -/
def Asymptotic (M F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |M n - F n| ≤ ε * F n

/-- Sum ordered basis counts over the dyadic matrices and vectors at five.
The common scale includes the discriminant contribution at two and
the density for the prescribed residue vector. -/
theorem assemble (B : Finset I) (V : Finset J) (z : J) (hz : z ∈ V)
    (g : ℝ) (hg : 0 < g) (row : ℕ → I → J → ℝ) (M F loss : ℕ → ℝ)
    (hcount : ∀ n, g * M n + loss n = ∑ i ∈ B, ∑ v ∈ V, row n i v)
    (hrow : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ B, ∀ v ∈ V,
      |row n i v - factor z v * F n| ≤ ε * (factor z v * F n))
    (hloss : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |loss n| ≤ ε * (B.card * (1+((V.card:ℝ)-1)/5) * F n)) :
    Asymptotic M (fun n => B.card * (1+((V.card:ℝ)-1)/5) * F n / g) := by
  intro ε he
  obtain ⟨a,ha⟩ := hrow (ε/2) (by positivity)
  obtain ⟨b,hb⟩ := hloss (ε/2) (by positivity)
  refine ⟨max a b, fun n hn => ?_⟩
  have hu := ha n (le_trans (le_max_left _ _) hn)
  have hl := hb n (le_trans (le_max_right _ _) hn)
  have h₁ := sum_le_sum (s := B) fun i hi =>
    sum_le_sum (s := V) fun v hv => (abs_le.mp (hu i hi v hv)).1
  have h₂ := sum_le_sum (s := B) fun i hi =>
    sum_le_sum (s := V) fun v hv => (abs_le.mp (hu i hi v hv)).2
  simp only [sum_neg_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h₁ h₂
  rw [← hcount n] at h₁ h₂
  have hf := factor_sum B V z hz
  simp only [sum_const,nsmul_eq_mul] at h₁ h₂ hf
  have hmul : (∑ v ∈ V, factor z v) * ((B.card:ℝ) * F n) =
      B.card * (1+((V.card:ℝ)-1)/5) * F n := by
    rw [← hf]
    ring
  rw [hmul] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := abs_le.mp hl
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h₁,h₂,h₃,h₄]

variable {D Y M : Type} [AddCommGroup D] [AddCommGroup Y] [AddCommGroup M]
    {L : Places D Y} {r : D → ℕ} {W J' : Finset D}

/-- Two occurrences work for general curves, without a torsion bound. -/
theorem paired (P : Points L M r)
    (hp : ∀ d ∈ W, 0 < r d → L.loc d = 0)
    (hpair : ∀ d ∈ W, L.loc d ≠ 0 → ∃ i, L.val i d = 1 ∧
      (∀ e ∈ W, L.val i e = L.val (i+1) e) ∧
      ∀ e ∈ W, L.loc e = 0 → L.val i e = 0)
    (hj : J' ⊆ W) (Q : M) :
    P.field Q ⊆ J' ↔ P.field Q ⊆ zeroFibre L.loc J' := by
  constructor
  · intro h d hd
    refine mem_zeroFibre.mpr ⟨h hd,?_⟩
    by_contra he
    obtain ⟨i,hi,heq,hkill⟩ := hpair d (hj (h hd)) he
    have hz := P.pair_fixes Q i (fun e hh => heq e (hj (h hh)))
      (fun e hh hr => hkill e (hj (h hh)) (hp e (hj (h hh)) hr))
    exact zero_ne_one ((hz d hd).symm.trans hi)
  · exact fun h => Subset.trans h (active_le _ _)

/-- Prime field counts followed by the quadratic trace formula. -/
def degreeTwo (p : ℕ) := Example.points p * (2*(p+1)-Example.points p)

theorem counts : Example.points 7 = 10 ∧ Example.points 11 = 8 ∧
    degreeTwo 7 = 60 ∧ degreeTwo 11 = 128 := by decide +kernel

theorem torsion_bound {n a b : ℕ} (hs : n ∣ degreeTwo 7 * 7^a)
    (ht : n ∣ degreeTwo 11 * 11^b) : n ∣ 4 := by
  rw [counts.2.2.1] at hs
  rw [counts.2.2.2] at ht
  have h7 : Nat.Coprime n 7 := Nat.Coprime.coprime_dvd_left ht
    ((by decide : Nat.Coprime 128 7).mul_left ((by decide : Nat.Coprime 11 7).pow_left b))
  have h11 : Nat.Coprime n 11 := Nat.Coprime.coprime_dvd_left hs
    ((by decide : Nat.Coprime 60 11).mul_left ((by decide : Nat.Coprime 7 11).pow_left a))
  have h := Nat.dvd_gcd ((h7.pow_right a).dvd_of_dvd_mul_right hs)
    ((h11.pow_right b).dvd_of_dvd_mul_right ht)
  exact h

/-- On 1800.j2 the torsion bound makes one odd prime sufficient. -/
theorem descend (P : Points L M r)
    (bound : ∀ Q, P.field Q ⊆ W → ∀ i, P.order Q i ≠ 0 → P.order Q i ∣ 4)
    (hp : ∀ d ∈ W, 0 < r d → L.loc d = 0)
    (hprime : ∀ d ∈ W, L.loc d ≠ 0 → ∃ i, L.val i d = 1 ∧
      Nat.Coprime (P.prime i) 4 ∧ ∀ e ∈ W, L.loc e = 0 → L.val i e = 0)
    (hj : J' ⊆ W) (Q : M) :
    P.field Q ⊆ J' ↔ P.field Q ⊆ zeroFibre L.loc J' := by
  constructor
  · intro h d hd
    refine mem_zeroFibre.mpr ⟨h hd,?_⟩
    by_contra he
    obtain ⟨i,hi,hcop,hkill⟩ := hprime d (hj (h hd)) he
    have ht := P.torsion Q i (fun e hh hr => hkill e (hj (h hh)) (hp e (hj (h hh)) hr))
    obtain ⟨n,hn⟩ := P.reduction Q i ht
    have hb := bound Q (Subset.trans h hj) i ht
    have ho : P.order Q i = 1 := by
      have hc : Nat.Coprime (P.order Q i) 4 := hn.symm ▸ hcop.pow_left n
      exact Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) hb
    exact zero_ne_one ((P.detects Q i ho d hd).symm.trans hi)
  · exact fun h => Subset.trans h (active_le _ _)

/-- A missing separating direction in the order-eight annihilator
excludes four distinct labels. -/
theorem missing_four {S : Finset X} (χ : X →+ Bit) (h : χ ≠ 0)
    (hc : Fintype.card X = 8) (hk : ∀ x ∈ S, χ x = 0) :
    ∃ A : Finset X, A.card = 4 ∧ 0 ∉ A ∧ Disjoint A S := by
  refine ⟨Count.fibre χ 1,(Count.halves χ h (l := 4) hc).1,?_,?_⟩
  · simp [Count.fibre]
  · apply disjoint_left.mpr
    intro x hx hx'
    exact zero_ne_one ((hk x hx').symm.trans (mem_filter.mp hx).2)

theorem octic_constant : ((6:ℚ)*4*4)/(24*4^2*80*2) = 1/640 := by norm_num

end
end Minima.Mass
