import Minima.Example
import Minima.Planes
import Mathlib.Data.Nat.Prime.Basic

/-!
# From row checks to the integral point group

The arithmetic interface exposes the two isogeny Selmer groups, their exact
sequence inequality, prime-to-residue torsion reduction and the rational
Kummer lifting criterion. The numerical exclusions themselves occur in
Minima.Example and are evaluated by the kernel.
-/
open Finset
open scoped Classical
namespace Minima.Example

theorem row_exists {d A : Int} (hd : d ∈ params) (ha : A = 15 ∨ A = -30) :
    ∃ ms, verify d A ms = true := by
  have h : (d,A) ∈ certs.map (fun t => (t.1,t.2.1)) := by
    rw [complete]
    exact List.mem_flatMap.mpr ⟨d, hd, by simpa using ha⟩
  obtain ⟨⟨x,a,ms⟩,hm,e⟩ := List.mem_map.mp h
  change (x,a) = (d,A) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨ms, checked _ hm⟩

theorem zip_cover {α β : Type} (s : List α) (t : List β)
    (he : s.length = t.length) {a : α} (ha : a ∈ s) :
    ∃ b, (a,b) ∈ s.zip t := by
  induction s generalizing t with
  | nil => simp at ha
  | cons x s ih =>
    cases t with
    | nil => simp at he
    | cons y t =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨y, by simp⟩
      obtain ⟨b,hb⟩ := ih t he h
      exact ⟨b, by simp [hb]⟩

theorem survivor {d A t : Int} (hd : d ∈ params) (ha : A = 15 ∨ A = -30)
    (ht : t ∈ candidates d)
    (hl : ∀ m, obstruct t (A*d) (45*d*d/t) m = false) :
    t = 1 ∨ t = 5 ∨ (d = 1 ∧ A = 15 ∧ (t = -1 ∨ t = -5)) := by
  obtain ⟨ms,h⟩ := row_exists hd ha
  unfold verify at h
  obtain ⟨hsize,hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨m,hm⟩ := zip_cover _ _ (beq_iff_eq.mp hsize) ht
  have r := List.all_eq_true.mp hall (t,m) hm
  by_cases hr : retained d A t = true
  · simpa [retained, or_assoc, and_assoc] using hr
  · simp [hr,hl] at r

/-- A two-isogeny descent over the rationals for each listed twist. -/
structure IsogenyData where
  image : Int → Int → Finset Int
  support : ∀ d ∈ params, ∀ A t, t ∈ image d A → t ∈ candidates d
  localPoint : ∀ d ∈ params, ∀ A t, t ∈ image d A →
    ∀ m, obstruct t (A*d) (45*d*d/t) m = false
  sel : Int → ℕ
  corank : Int → ℕ
  mw : Int → ℕ
  isogeny : ∀ d ∈ params, 2 * sel d ≤ (image d 15).card * (image d (-30)).card
  kummer : ∀ d ∈ params, 2 ^ (1 + corank d) ≤ sel d
  compare : ∀ d ∈ params, mw d ≤ corank d

variable (S : IsogenyData)

theorem IsogenyData.limited {d A t : Int} (hd : d ∈ params) (ha : A = 15 ∨ A = -30)
    (ht : t ∈ S.image d A) :
    t = 1 ∨ t = 5 ∨ (d = 1 ∧ A = 15 ∧ (t = -1 ∨ t = -5)) :=
  survivor hd ha (S.support d hd A t ht) (S.localPoint d hd A t ht)

theorem base_mem : (1 : Int) ∈ params := by decide

theorem IsogenyData.dual {d : Int} (hd : d ∈ params) :
    S.image d (-30) ⊆ {1,5} := by
  intro t ht
  simpa using S.limited hd (.inr rfl) ht

theorem IsogenyData.size {d : Int} (hd : d ∈ params) :
    S.sel d ≤ if d = 1 then 4 else 2 := by
  have bound : (S.image d (-30)).card ≤ 2 :=
    (card_le_card (S.dual hd)).trans (by decide)
  have h := (S.isogeny d hd).trans (Nat.mul_le_mul_left _ bound)
  split
  next =>
    have sub : S.image d 15 ⊆ {1,5,-1,-5} := by
      intro t ht
      simp only [mem_insert,mem_singleton]
      rcases S.limited hd (.inl rfl) ht with h' | h' | ⟨_,_,h'⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    have hb : (S.image d 15).card ≤ 4 := (card_le_card sub).trans (by decide)
    omega
  next hn =>
    have sub : S.image d 15 ⊆ {1,5} := by
      intro t ht
      simpa [hn] using S.limited hd (.inl rfl) ht
    have hb : (S.image d 15).card ≤ 2 := (card_le_card sub).trans (by decide)
    omega

theorem IsogenyData.upper {d : Int} (hd : d ∈ params) :
    S.corank d ≤ if d = 1 then 1 else 0 := by
  have h := (S.kummer d hd).trans (S.size hd)
  split at h <;> rename_i hd1
  · rw [if_pos hd1]
    by_contra! bad
    have h' : 2^3 ≤ (2:ℕ)^(1+S.corank d) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [if_neg hd1]
    by_contra! bad
    have h' : 2^2 ≤ (2:ℕ)^(1+S.corank d) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem IsogenyData.nontrivial {d : Int} (hd : d ∈ params) (hn : d ≠ 1) :
    S.mw d = 0 ∧ S.corank d = 0 := by
  have := S.upper hd
  rw [if_neg hn] at this
  have := S.compare d hd
  omega

theorem torsion_size {n a b : ℕ} (hs : n ∣ points 59 * 59^a)
    (ht : n ∣ points 83 * 83^b) : n ∣ 2 := by
  rw [card59] at hs
  rw [card83] at ht
  have h59 : Nat.Coprime n 59 := Nat.Coprime.coprime_dvd_left ht
    ((by decide : Nat.Coprime 82 59).mul_left ((by decide : Nat.Coprime 83 59).pow_left b))
  have h83 : Nat.Coprime n 83 := Nat.Coprime.coprime_dvd_left hs
    ((by decide : Nat.Coprime 48 83).mul_left ((by decide : Nat.Coprime 59 83).pow_left a))
  have h := Nat.dvd_gcd ((h59.pow_right a).dvd_of_dvd_mul_right hs)
    ((h83.pow_right b).dvd_of_dvd_mul_right ht)
  exact h

variable {M N G : Type} [AddCommGroup M] [AddCommGroup N]

/-- Here M and N are the groups over the octic field. G indexes its
automorphisms. Rationality means fixedness, and every rational lift
has a rational kernel. -/
structure Octic (S : IsogenyData) (M N G : Type) [AddCommGroup M] [AddCommGroup N] where
  act : G → M → M
  act' : G → N → N
  phi : M →+ N
  equivariant : ∀ g P, phi (act g P) = act' g (phi P)
  tors : Finset M
  origin : 0 ∈ tors
  T : M
  Tne : T ≠ 0
  Tmem : T ∈ tors
  twoT : T+T = 0
  mapT : phi T = 0
  reduction : ∀ p : ℕ, p = 59 ∨ p = 83 → splits p = true →
    ∃ a, tors.card ∣ points p * p^a
  rationalPoint : (let x : Int := -9
      9^2 = x^3+15*x^2+45*x ∧ (9 : Int) ≠ 0) →
    ∃ P, (∀ g, act g P = P) ∧ P+P ≠ 0
  positive : ∀ P, (∀ g, act g P = P) → P ∉ tors → 0 < S.mw 1
  difference : (∀ d ∈ params, d ≠ 1 → S.mw d = 0) → ∀ g P, act g P - P ∈ tors
  delta : N → Int
  kummerImage : ∀ Q, (∀ g, act' g Q = Q) → delta Q ∈ S.image 1 (-30)
  trivialOverK : ∀ P, (∀ g, act' g (phi P) = phi P) → delta (phi P) ∈ params
  rationalLift : ∀ Q, (∀ g, act' g Q = Q) → delta Q = 1 →
    ∃ R, (∀ g, act g R = R) ∧ phi R = Q
  kernel : ∀ P R, (∀ g, act g R = R) → phi R = phi P → ∀ g, act g P = P

variable {S : IsogenyData} (L : Octic S M N G)

theorem Octic.torsion : L.tors = {0,L.T} := by
  classical
  obtain ⟨a,ha⟩ := L.reduction 59 (.inl rfl) split_primes.1
  obtain ⟨b,hb⟩ := L.reduction 83 (.inr rfl) split_primes.2
  have h := Nat.le_of_dvd (by decide : 0 < 2) (torsion_size ha hb)
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset L.origin (singleton_subset_iff.mpr L.Tmem)
  · rwa [card_insert_of_notMem (by simpa using Ne.symm L.Tne : (0:M) ∉ ({L.T}:Finset M)),
      card_singleton]

include L in
theorem Octic.rank : S.mw 1 = 1 ∧ S.corank 1 = 1 := by
  obtain ⟨P,hp,h2⟩ := L.rationalPoint base_point
  have hn : P ∉ L.tors := by
    rw [L.torsion]
    intro h
    rcases mem_insert.mp h with e | e
    · apply h2; rw [e,zero_add]
    · apply h2; rw [mem_singleton.mp e,L.twoT]
  have h := L.positive P hp hn
  have c := S.compare 1 base_mem
  have h0 := S.upper base_mem
  rw [if_pos rfl] at h0
  omega

theorem Octic.descend : ∀ P g, L.act g P = P := by
  classical
  intro P
  have hfix : ∀ g, L.act' g (L.phi P) = L.phi P := by
    intro g
    have h := L.difference (fun _ hd hn => (S.nontrivial hd hn).1) g P
    have hz : L.phi (L.act g P - P) = 0 := by
      rw [L.torsion] at h
      rcases mem_insert.mp h with e | e
      · rw [e,map_zero]
      · rw [mem_singleton.mp e,L.mapT]
    rwa [map_sub,L.equivariant,sub_eq_zero] at hz
  have hs := S.dual base_mem (L.kummerImage _ hfix)
  have hd : L.delta (L.phi P) = 1 := by
    rcases mem_insert.mp hs with h | h
    · exact h
    · have h5 := L.trivialOverK P hfix
      rw [mem_singleton.mp h] at h5
      exact (by decide : (5:Int) ∉ params) h5 |>.elim
  obtain ⟨R,hr,eq⟩ := L.rationalLift _ hfix hd
  exact L.kernel P R hr eq

theorem Octic.stability :
    S.mw 1 = 1 ∧ S.corank 1 = 1 ∧
    (∀ d ∈ params, d ≠ 1 → S.mw d = 0 ∧ S.corank d = 0) ∧
    ∀ P g, L.act g P = P :=
  ⟨L.rank.1,L.rank.2,fun _ hd hn => S.nontrivial hd hn,L.descend⟩

end Minima.Example
