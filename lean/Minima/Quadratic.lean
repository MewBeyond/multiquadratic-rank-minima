import Minima.Local
import Mathlib.Algebra.Group.Prod

/-!
# Normal forms in two and three binary variables

The dyadic correction has even weight. Its quadratic part is one product
of linear forms modulo a linear function, including the zero product.
-/

open Finset
namespace Minima

instance {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Binary X] [Binary Y] :
    Binary (X × Y) where
  twice x := Prod.ext (Binary.twice x.1) (Binary.twice x.2)

namespace Tables

abbrev Two := Bit × Bit
abbrev Dy := Bit × Bit × Bit

variable {X : Type} [AddCommGroup X]

def Linear (a : X → Bit) := ∀ x y, a (x + y) = a x + a y

def asHom {a : X → Bit} (ha : Linear a) : X →+ Bit where
  toFun := a
  map_add' := ha
  map_zero' := by simpa using ha 0 0

theorem split_bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide

theorem neg_bit : ∀ x : Bit, -x = x := by decide

theorem bit_sq : ∀ x : Bit, x*x = x := by decide

theorem bit_equiv : ∀ x y : Bit, x ≠ y ↔ x = 1 + y := by decide

theorem bit_solve : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide

theorem sum_dyadic (a : Dy → Bit) : ∑ x, a x =
    a (0,0,0) + a (1,0,0) + a (0,1,0) + a (0,0,1) +
    a (1,1,0) + a (1,0,1) + a (0,1,1) + a (1,1,1) := by
  have eq : (univ : Finset Dy) =
      {(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)} := by
    ext x
    obtain ⟨x,y,z⟩ := x
    rcases split_bit x with rfl | rfl <;> rcases split_bit y with rfl | rfl <;>
      rcases split_bit z with rfl | rfl <;> simp
  rw [eq]
  simp [add_assoc]

def form (a b c : Bit) : Dy →+ Bit where
  toFun v := a*v.1 + b*v.2.1 + c*v.2.2
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem decompose (a : Dy → Bit) (hz : a 0 = 0) (he : ∑ x, a x = 0) :
    ∃ u v l : Dy →+ Bit, ∀ p, a p = u p * v p + l p := by
  let A := a (1,0,0)
  let B := a (0,1,0)
  let C := a (0,0,1)
  let D := a (1,1,0) - (A + B)
  let E := a (1,0,1) - (A + C)
  let F := a (0,1,1) - (B + C)
  have h111 : a (1,1,1) = A+B+C+D+E+F := by
    rw [sum_dyadic, show a (0,0,0) = 0 from hz, zero_add] at he
    rw [bit_solve] at he
    rw [← he]
    have cancel : (A+B)+(A+C)+(B+C) = 0 :=
      (show _ = (A+B+C)+(A+B+C) by ring).trans (Binary.twice _)
    change A+B+C+a (1,1,0)+a (1,0,1)+a (0,1,1) = _
    calc
      _ = A+B+C+a (1,1,0)+a (1,0,1)+a (0,1,1) - ((A+B)+(A+C)+(B+C)) :=
        by rw [cancel, sub_zero]
      _ = _ := by dsimp only [D,E,F]; ring
  have formula : ∀ x y z : Bit,
      a (x,y,z) = A*x+B*y+C*z+D*x*y+E*x*z+F*y*z := by
    intro x y z
    rcases split_bit x with rfl | rfl <;> rcases split_bit y with rfl | rfl <;>
      rcases split_bit z with rfl | rfl <;> simp only [mul_zero, mul_one, add_zero, zero_add]
    · exact hz
    · rfl
    · rfl
    · dsimp [F]; ring
    · rfl
    · dsimp [E]; ring
    · dsimp [D]; ring
    · exact h111
  rcases split_bit D with hd | hd
  · refine ⟨form 0 0 1, form E F 0, form A B C, ?_⟩
    rintro ⟨x,y,z⟩
    rw [formula, hd]
    change _ = (0*x+0*y+1*z)*(E*x+F*y+0*z)+(A*x+B*y+C*z)
    ring
  · refine ⟨form 1 0 F, form 0 1 E, form A B (C-F*E), ?_⟩
    rintro ⟨x,y,z⟩
    rw [formula, hd]
    change _ = (1*x+0*y+F*z)*(0*x+1*y+E*z)+(A*x+B*y+(C-F*E)*z)
    have hh : z*z = z := bit_sq z
    calc
      _ = (1*x+0*y+F*z)*(0*x+1*y+E*z)+(A*x+B*y+C*z) - F*E*(z*z) := by ring
      _ = _ := by rw [hh]; ring

def direction [Binary X] (u : X) : Bit →+ X where
  toFun b := if b = 0 then 0 else u
  map_zero' := by simp
  map_add' := by
    intro x y
    rcases split_bit x with rfl | rfl <;> rcases split_bit y with rfl | rfl <;> simp

/-- A nonadditive normalized function supplies a two-variable multiplication
gate on one plane, up to linear terms. -/
theorem from_nonlinear [Binary X] (a : X → Bit) (hz : a 0 = 0) (hn : ¬ Linear a) :
    ∃ u v : X, ∀ x y : Bit, a (direction u x + direction v y) =
      x*y + (a u*x + a v*y) := by
  unfold Linear at hn
  push_neg at hn
  obtain ⟨u,v,h⟩ := hn
  refine ⟨u,v,?_⟩
  intro x y
  have hu : direction u 1 = u := by simp [direction]
  have hv : direction v 1 = v := by simp [direction]
  rcases split_bit x with rfl | rfl <;> rcases split_bit y with rfl | rfl <;>
    simp [hz, hu, hv, (bit_equiv _ _).mp h]

end Tables
end Minima
