import Std

/-!
# The Sturm comparison at level 400

The odd rows refer to y² = x³ + 5x² + 5x. The kernel checks them
once by prime field counts and the Hecke recursion, and again by a
linear combination of representation numbers.
-/
namespace Minima.Theta

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

def oddCoefficients : List Int :=
  [1,2,0,2,1,4,-4,0,0,4,4,-2,0,-4,2,0,8,0,-4,-8,2,-6,0,-6,-3,0,4,0,8,12,
   -10,2,0,14,-4,-8,-8,0,8,-16,-11,2,0,4,6,-8,0,0,-16,4,6,14,0,-10,-6,-8,-16,0,-4,0]

def coeff (n : Nat) : Int :=
  if n % 2 = 0 then 0 else oddCoefficients[n/2]?.getD 0

/-- Digit r counts the y with y² = r modulo p. As p ≤ 120, no digit reaches 256. -/
def squares (p : Nat) : Nat :=
  ((List.range p).map fun y => 256 ^ ((y*y) % p)).sum

def trace (p : Nat) : Int :=
  let count := ((List.range p).map fun x =>
    squares p / 256 ^ ((x*x*x+5*x*x+5*x) % p) % 256).sum
  (p : Int) - count

def recurrence (n : Nat) : Int :=
  if n = 1 then 1 else if n % 2 = 0 ∨ n % 5 = 0 then 0 else
  match (List.range n).find? (fun p => p > 1 && n % p == 0) with
  | none => trace n
  | some p =>
    let m := n/p
    coeff p * coeff m - (if m % p = 0 then (p : Int) * coeff (m/p) else 0)

def mult (n : Nat) : Int := if n = 0 then 1 else 2

/-- Each pair records an exponent and its signed multiplicity.
For the odd part take the difference in which x odd has positive sign. -/
def binary (a b : Nat) (odd : Bool) : List (Nat × Int) :=
  (List.range 11).flatMap fun x =>
    (List.range 11).filterMap fun y =>
      let n := a*x*x+b*y*y
      if n ≤ 120 && ((n%2 == 1) == odd) then
        some (n, if odd && x%2 == 0 then -(mult x * mult y) else mult x * mult y)
      else none

def product (a b c d k : Nat) : Int :=
  ((binary a b true).map fun x =>
    ((binary c d false).map fun y =>
      if x.1 + y.1 = k then x.2*y.2 else 0).sum).sum

def combined (k : Nat) : Int :=
  if k % 2 = 0 then 0 else
  product 1 5 1 5 k + 2 * product 1 25 2 50 k + 2 * product 1 25 10 10 k -
     3 * product 1 25 1 25 k + 5 * product 5 25 5 25 k

theorem bound : 2*400*3*6/(12*2*5) = 120 ∧ 120 < 11*11 ∧
    oddCoefficients.length = 60 := by decide +kernel

theorem elliptic : (List.range 121).all (fun n => coeff n == recurrence n) = true := by
  decide +kernel

theorem diagonal : (List.range 121).all (fun n => combined n == 4 * coeff n) = true := by
  decide +kernel

end Minima.Theta
