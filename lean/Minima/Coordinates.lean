import Minima.Families

/-!
# Testing local characters on an ordered list

The list need not be independent in the local space. The lifts are
independent globally, even for repeated or zero prescribed columns.
-/

open Finset
open scoped Classical
namespace Minima
noncomputable section

variable {D B I : Type} [AddCommGroup D] [AddCommGroup B]
    {L : Places D B} {good : I → D → Prop} {V : Finset D} {n : ℕ}

def Silent (L : Places D B) (V : Finset D) (f : B →+ Bit) : Prop :=
  ∀ x ∈ V, f (L.loc x) = 0

def Tests (L : Places D B) (V : Finset D) (z : Fin n → B) : Prop :=
  ∀ f : B →+ Bit, Silent L V f ↔ ∀ i, f (z i) = 0

theorem tests_zero (L : Places D B) (z : Fin 0 → B) : Tests L {0} z := by
  intro f
  simp [Silent]

theorem tests_grow [DecidableEq D] {z : Fin (n+1) → B} {x : D}
    (hv : Plane V) (h : Tests L V (fun i : Fin n => z i.succ))
    (hx : L.loc x = z 0) : Tests L (grow V x) z := by
  intro f
  rw [Fin.forall_fin_succ]
  constructor
  · intro h'
    exact ⟨hx ▸ h' x (hv.new_mem x), (h f).mp (fun d hd => h' d (old_le _ _ hd))⟩
  · rintro ⟨h₀,hs⟩ d hd
    have u := (h f).mpr hs
    rcases in_grow.mp hd with hd | ⟨e,he,rfl⟩
    · exact u _ hd
    · rw [map_add, map_add, hx, h₀, u _ he, zero_add]

variable [Binary D]

/-- A test list of length n suffices on an arbitrary plane of size 2^n. -/
theorem read_columns (L : Places D B) (hv : Plane V) (hc : V.card = 2^n) :
    ∃ z : Fin n → B, Tests L V z := by
  classical
  induction n generalizing V with
  | zero =>
    have eq : ({0} : Finset D) = V := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hv.zero) (by simp [hc])
    rw [← eq]
    exact ⟨_,tests_zero L (fun _ => 0)⟩
  | succ n ih =>
    rw [pow_succ] at hc
    have hp : 0 < 2^n := by positivity
    obtain ⟨W,hw,hp',hk⟩ := plane_size hv n
    have he : W.card = 2^n := by omega
    obtain ⟨x,hx,hx',_⟩ := next_in hp' hv hw (by
      intro e
      rw [e] at he
      omega)
    have eq : grow W x = V := eq_of_subset_of_card_le
      (grow_le hv hw hx) (by rw [card_grow hp' hx']; omega)
    obtain ⟨z,hz⟩ := ih hp' he
    rw [← eq]
    exact ⟨Fin.cons (L.loc x) z,tests_grow hp' (by simpa using hz) (by simp)⟩

/-- Realize any list of local columns, with all nonzero classes good and
with the pairs of coordinate primes needed for integral descent. -/
theorem write_columns (H : Inputs L good) (F : Finset I) (z : Fin n → B) :
    ∃ V : Finset D, Plane V ∧ V.card = 2^n ∧ Tests L V z ∧
      (∀ i ∈ F, ∀ d ∈ V, d ≠ 0 → good i d) ∧ ∃ a, Marked L V a := by
  classical
  induction n with
  | zero => exact ⟨{0},origin,by simp,tests_zero L z,by simp,0,by simp [Marked]⟩
  | succ n ih =>
    obtain ⟨V,hv,hc,ht,hs,a,hm⟩ := ih (fun i : Fin n => z i.succ)
    obtain ⟨j,hj,x,hx,hcell,hval,hgood⟩ := H.pick F V (z 0) a
    refine ⟨grow V x,hv.grow_closed x,?_,tests_grow hv ht hcell.1,?_,
      j+2,marked_extend hj hm hcell hval⟩
    · rw [card_grow hv hx,hc,pow_succ,Nat.mul_comm]
    · intro i hi d hd hn
      rcases in_grow.mp hd with hd | ⟨v,hm',rfl⟩
      · exact hs i hi d hd hn
      · exact hgood i hi v hm'

end
end Minima
