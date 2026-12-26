import Minima.Central

/-!
# Sixteen independent character points

All coordinates are supplied as integers. The rank argument uses only
an upper bound for each rational rank, the nontorsion test and additivity.
-/
namespace Minima.Witness

open Minima.Central

structure Entry where
  d : ℤ
  t : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def table : List Entry := [
  ⟨1, 1, 3, 1, 3⟩,
  ⟨105, 5, 15, 1, 45⟩,
  ⟨17, 1, 9, 1, 33⟩,
  ⟨1785, 1, 2349207, 17197, 838255905207⟩,
  ⟨345, 5, 1945, 109, 3134905⟩,
  ⟨161, 5, 13, 1, 179⟩,
  ⟨5865, 5, 67405, 927, 3414095465⟩,
  ⟨2737, 5, 85903451621, 1115841907, 647633593063098821287⟩,
  ⟨185, 1, 28209, 641, 118676667⟩,
  ⟨777, 1, 63, 1, 1827⟩,
  ⟨3145, 1, 123, 1, 6303⟩,
  ⟨13209, 1, 132909, 557, 4253206797⟩,
  ⟨2553, 1, 3343947, 28157, 5486478774453⟩,
  ⟨29785, 5, 4400862114020714365, 24349055989661281, 21168570284737128580478297054552970415⟩,
  ⟨43401, 1, 838888402676763771823041, 1222242530618329983073, 159559460257427273824476713582852017351605123⟩,
  ⟨506345, 1, 1449, 1, 34293⟩]

def point (e : Entry) : Point :=
  ⟨e.d, -e.t*e.u^2, e.t*e.u*e.w, e.v⟩

def test (e : Entry) : Bool :=
  onTwist (point e) && (e.t == 1 || e.t == 5) &&
  (e.t*e.w^2 == -e.t^2*e.u^4 + 15*e.d*e.t*e.u^2*e.v^2 - 45*e.d^2*e.v^4)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem substitution : table.all test = true := by decide +kernel

theorem coverage : table.length = 16 ∧ table.map Entry.d =
    (rows.filter (fun r => r.sign == -1)).map Row.d := by decide +kernel

theorem supply (r : Row) (h : r ∈ rows) (hs : r.sign = -1) :
    ∃ e ∈ table, e.d = r.d ∧ onTwist (point e) = true := by
  have hm : r.d ∈ table.map Entry.d := by
    rw [coverage.2]
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨h,by simp [hs]⟩,rfl⟩
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
  have hz := List.all_eq_true.mp substitution e he
  simp only [test,Bool.and_eq_true] at hz
  exact ⟨e,he,heq,hz.1.1⟩

variable (rank : ℤ → ℕ)
  (upper : ∀ r ∈ rows, rank r.d ≤ degree r)
  (nontorsion : ∀ e ∈ table, onTwist (point e) = true → 0 < rank e.d)
include upper nontorsion

theorem exactRank (r : Row) (hr : r ∈ rows) : rank r.d = degree r := by
  apply Nat.le_antisymm (upper r hr)
  by_cases he : r.sign = 1
  · rw [degree,if_pos he]
    exact Nat.zero_le _
  · have hs := (endpoints r hr).2.2.2.1
    have hn : r.sign = -1 := by
      split at hs
      · exact hs
      · exact (he hs).elim
    obtain ⟨e,hmem,hd,hp⟩ := supply r hr hn
    rw [degree,if_neg he,← hd]
    exact nontorsion e hmem hp

theorem subfield (s : List Row) (h : ∀ r ∈ s, r ∈ rows)
    (m : ℕ) (hm : m = (s.map (fun r => rank r.d)).sum) : m = (s.map degree).sum := by
  have hmap : (s.map (fun r => rank r.d)) = s.map degree :=
    List.map_congr_left fun r hr => exactRank rank upper nontorsion r (h r hr)
  exact hm.trans (congrArg List.sum hmap)

theorem total (m : ℕ) (hm : m = (rows.map fun r => rank r.d).sum) : m = 16 :=
  (subfield rank upper nontorsion rows (fun _ h => h) m hm).trans factors.2.2.1

end Minima.Witness
