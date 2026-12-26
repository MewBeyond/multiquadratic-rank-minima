import Std

/-!
# A finite two-isogeny descent certificate for 1800.j2

An obstruction of zero denotes the real place. A positive entry is a
prime power. Both primitive affine charts are tested. The entry one
marks a class retained for the upper bound. No numerical rank routine
or external file is evaluated by these proofs.
-/

namespace Minima.Example

def moduli : List Nat := [4,8,9,16,25,32,49,64]

def reps : List Int := [1,-1,2,-2,3,-3,5,-5,6,-6,7,-7,10,-10,14,-14,15,-15,21,-21,
  30,-30,35,-35,42,-42,70,-70,105,-105,210,-210]

def params : List Int := [1,-2,3,7,-6,-14,21,-42]

def candidates (d : Int) : List Int :=
  reps.filter fun t => 45*d*d % t == 0

def squares (m : Nat) : List Int :=
  ((List.range m).map fun i => Int.ofNat (i*i % m)).eraseDups

def obstruct (t a c : Int) (m : Nat) : Bool :=
  if m == 0 then t < 0 && a ≤ 0 && c < 0
  else
    let S := squares m
    moduli.contains m && S.all fun z =>
      !(S.contains (((t*z+a)*z+c) % (m : Int))) &&
      !(S.contains (((c*z+a)*z+t) % (m : Int)))

def retained (d A t : Int) : Bool :=
  t == 1 || t == 5 || (d == 1 && A == 15 && (t == -1 || t == -5))

def verify (d A : Int) (cert : List Nat) : Bool :=
  let ts := candidates d
  ts.length == cert.length && (ts.zip cert).all fun z =>
    if retained d A z.1 then z.2 == 1
    else obstruct z.1 (A*d) (45*d*d/z.1) z.2

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def row00 : List Nat := [1, 1, 9, 9, 1, 1, 9, 9]
theorem row00_ok : verify 1 15 row00 = true := by decide +kernel

def row01 : List Nat := [1, 0, 9, 0, 1, 0, 9, 0]
theorem row01_ok : verify 1 (-30) row01 = true := by decide +kernel

def row10 : List Nat := [1, 0, 4, 0, 9, 0, 1, 0, 4, 0, 4, 0, 9, 0, 4, 0]
theorem row10_ok : verify (-2) 15 row10 = true := by decide +kernel

def row11 : List Nat := [1, 16, 16, 25, 9, 9, 1, 16, 9, 9, 16, 25, 9, 9, 9, 9]
theorem row11_ok : verify (-2) (-30) row11 = true := by decide +kernel

def row20 : List Nat := [1, 4, 4, 25, 1, 4, 4, 25]
theorem row20_ok : verify 3 15 row20 = true := by decide +kernel

def row21 : List Nat := [1, 0, 25, 0, 1, 0, 25, 0]
theorem row21_ok : verify 3 (-30) row21 = true := by decide +kernel

def row30 : List Nat := [1, 4, 4, 9, 1, 4, 4, 25, 4, 9, 9, 4, 4, 25, 9, 4]
theorem row30_ok : verify 7 15 row30 = true := by decide +kernel

def row31 : List Nat := [1, 0, 9, 0, 1, 0, 25, 0, 9, 0, 9, 0, 25, 0, 9, 0]
theorem row31_ok : verify 7 (-30) row31 = true := by decide +kernel

def row40 : List Nat := [1, 0, 4, 0, 25, 0, 1, 0, 4, 0, 4, 0, 25, 0, 4, 0]
theorem row40_ok : verify (-6) 15 row40 = true := by decide +kernel

def row41 : List Nat := [1, 16, 25, 16, 16, 25, 1, 16, 16, 64, 25, 16, 16, 25, 16, 64]
theorem row41_ok : verify (-6) (-30) row41 = true := by decide +kernel

def row50 : List Nat := [1, 0, 4, 0, 9, 0, 1, 0, 4, 0, 25, 0, 4, 0, 4, 0, 9, 0, 9, 0, 4, 0, 25, 0, 4, 0, 4, 0, 9, 0, 4, 0]
theorem row50_ok : verify (-14) 15 row50 = true := by decide +kernel

def row51 : List Nat := [1, 16, 25, 16, 9, 9, 1, 16, 9, 9, 16, 25, 25, 16, 16, 49, 9, 9, 9, 9, 9, 9, 16, 25, 9, 9, 16, 49, 9, 9, 9, 9]
theorem row51_ok : verify (-14) (-30) row51 = true := by decide +kernel

def row60 : List Nat := [1, 8, 8, 25, 1, 8, 8, 25, 8, 25, 49, 8, 8, 25, 49, 8]
theorem row60_ok : verify 21 15 row60 = true := by decide +kernel

def row61 : List Nat := [1, 0, 25, 0, 1, 0, 25, 0, 25, 0, 49, 0, 25, 0, 49, 0]
theorem row61_ok : verify 21 (-30) row61 = true := by decide +kernel

def row70 : List Nat := [1, 0, 4, 0, 25, 0, 1, 0, 4, 0, 25, 0, 4, 0, 4, 0, 25, 0, 49, 0, 4, 0, 25, 0, 4, 0, 4, 0, 49, 0, 4, 0]
theorem row70_ok : verify (-42) 15 row70 = true := by decide +kernel

def row71 : List Nat := [1, 16, 16, 25, 16, 25, 1, 16, 64, 16, 16, 25, 16, 25, 49, 16, 16, 25, 49, 16, 64, 16, 16, 25, 16, 25, 49, 16, 49, 16, 16, 25]
theorem row71_ok : verify (-42) (-30) row71 = true := by decide +kernel

def certs : List (Int × Int × List Nat) := [
  (1, 15, row00),
  (1, -30, row01),
  (-2, 15, row10),
  (-2, -30, row11),
  (3, 15, row20),
  (3, -30, row21),
  (7, 15, row30),
  (7, -30, row31),
  (-6, 15, row40),
  (-6, -30, row41),
  (-14, 15, row50),
  (-14, -30, row51),
  (21, 15, row60),
  (21, -30, row61),
  (-42, 15, row70),
  (-42, -30, row71)]

theorem complete : certs.map (fun t => (t.1,t.2.1)) =
    params.flatMap (fun d => [(d,15),(d,-30)]) := by decide +kernel

theorem checked : ∀ t ∈ certs, verify t.1 t.2.1 t.2.2 = true := by
  intro t ht
  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row00_ok
  · exact row01_ok
  · exact row10_ok
  · exact row11_ok
  · exact row20_ok
  · exact row21_ok
  · exact row30_ok
  · exact row31_ok
  · exact row40_ok
  · exact row41_ok
  · exact row50_ok
  · exact row51_ok
  · exact row60_ok
  · exact row61_ok
  · exact row70_ok
  · exact row71_ok

theorem counts :
    (certs.map (fun t => (candidates t.1).length)).sum = 288 ∧
    (certs.map (fun t => (t.2.2.filter (· != 1)).length)).sum = 254 ∧
    certs.map (fun t => (t.2.2.filter (· == 1)).length) = 4 :: List.replicate 15 2 :=
  by decide +kernel

/-- A split prime check by the three independent residues. -/
def splits (p : Nat) : Bool := [(-2 : Int),3,7].all fun d =>
  (squares p).contains (d % (p : Int))

def points (p : Nat) : Nat :=
  1 + ((List.range p).map fun x =>
      ((List.range p).filter fun y =>
        (y*y) % p == (x*x*x+15*x*x+45*x) % p).length).sum

theorem split_primes : splits 59 = true ∧ splits 83 = true := by decide +kernel

theorem card59 : points 59 = 48 := by decide +kernel
theorem card83 : points 83 = 82 := by decide +kernel

theorem torsion_bound : Nat.gcd (points 59) (points 83) = 2 ∧
    points 59 % 83 ≠ 0 ∧ points 83 % 59 ≠ 0 := by
  rw [card59,card83]; decide

theorem base_point :
    let x : Int := -9
    9^2 = x^3 + 15*x^2 + 45*x ∧ (9 : Int) ≠ 0 := by decide +kernel

end Minima.Example
