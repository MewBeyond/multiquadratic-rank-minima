import Minima.Quadratic

/-!
# Determining the unrestricted single-curve index

The first component is the real sign. The other components are the
dyadic group and the direct product of all odd local groups.
-/

open Finset
open scoped Classical
namespace Minima.Tables
noncomputable section

variable {X : Type} [AddCommGroup X] [Binary X] [Fintype X]

def neg (a : X → Bit) (p : Bit × X) : Prop := 1 + p.1 + a p.2 ≠ 0

theorem lift_two {a : X → Bit} (hz : a 0 = 0) {T : Finset (Bit × X)}
    (hm : Optimal (neg a) univ T) : 2 ≤ T.card := by
  let u : Bit × X := (1,0)
  have hn : u ∉ ({0} : Finset (Bit × X)) := by simp [u]
  have ha : Avoid (neg a) (grow {0} u) := by
    refine ⟨origin.grow_closed _, ?_⟩
    intro x hx h
    rcases in_grow.mp hx with he | ⟨y,hy,rfl⟩
    · exact mem_singleton.mp he
    · rw [mem_singleton.mp hy, add_zero] at h
      simp [neg,u,hz] at h
  have hb := hm.bound _ (subset_univ _) ha
  rwa [card_grow origin hn,card_singleton,mul_one] at hb

theorem lift_four {a : X → Bit} (hz : a 0 = 0) (hn : ¬ Linear a)
    {T : Finset (Bit × X)} (hm : Optimal (neg a) univ T) : 4 ≤ T.card := by
  unfold Linear at hn
  push_neg at hn
  obtain ⟨u,v,h⟩ := hn
  have hu : u ≠ 0 := by intro e; subst u; simp [hz] at h
  have hv : v ≠ 0 := by intro e; subst v; simp [hz] at h
  have he : u ≠ v := by intro e; subst v; simp [hz] at h
  let p : Bit × X := (1+a u,u)
  let q : Bit × X := (1+a v,v)
  have hp : p ∉ ({0} : Finset (Bit × X)) := by simp [p, hu]
  have hq : q ∉ grow {0} p := by
    simp [in_grow, p, q, hv, he]
  have f : ∀ x y z : Bit, z ≠ x+y → 1+((1+y)+(1+x))+z = 0 := by decide
  have ha : Avoid (neg a) (grow (grow {0} p) q) := by
    refine ⟨(origin.grow_closed _).grow_closed _,?_⟩
    intro x hx hneg
    simp only [in_grow, mem_singleton, exists_eq_left, add_zero] at hx
    rcases hx with (h0 | h1) | ⟨y,hy,rfl⟩
    · exact h0
    · rw [← h1] at hneg
      exact (hneg (by change 1+(1+a u)+a u=0; simp)).elim
    · rcases hy with rfl | rfl
      · rw [add_zero] at hneg
        exact (hneg (by change 1+(1+a v)+a v=0; simp)).elim
      · exact (hneg (by
          change 1+((1+a v)+(1+a u))+a (v+u)=0
          rw [add_comm v u]
          exact f _ _ _ h)).elim
  have hb := hm.bound _ (subset_univ _) ha
  rwa [card_grow (origin.grow_closed _) hq,card_grow origin hp,card_singleton] at hb

theorem index_two {a : X → Bit} (hz : a 0 = 0)
    {T : Finset (Bit × X)} (hm : Optimal (neg a) univ T) :
    T.card = 2 ↔ Linear a := by
  constructor
  · intro hc
    by_contra hn
    have := lift_four hz hn hm
    omega
  intro ha
  refine le_antisymm ?_ (lift_two hz hm)
  by_contra! h
  let φ : (Bit × X) →+ Bit :=
    { toFun := fun p => p.1 + a p.2
      map_zero' := by simp [hz]
      map_add' := by
        intro p q
        exact (congrArg (p.1 + q.1 + ·) (ha p.2 q.2)).trans (add_add_add_comm ..) }
  have hs := local_pair φ (fun t => 1+t) (k := 2)
    (by rw [ZMod.card]) hm.avoid.1 h
  rw [sum_eq_single_of_mem 0 hm.avoid.1.zero] at hs
  · simp at hs
  · intro x hx hn
    by_contra hne
    exact hn (hm.avoid.2 _ hx (by
      change 1+x.1+a x.2 ≠ 0
      rw [add_assoc]; exact hne))

def extra (g : Dy → Bit) (h : X → Bit) (p : Dy × X) := g p.1 + h p.2

omit [Fintype X] [Binary X] in
theorem split_linear {g : Dy → Bit} {h : X → Bit} (hg : g 0 = 0) (hh : h 0 = 0) :
    Linear (extra g h) ↔ Linear g ∧ Linear h := by
  constructor
  · intro ha
    constructor
    · intro x y
      simpa [extra, hh] using ha (x,0) (y,0)
    · intro x y
      simpa [extra, hg] using ha (0,x) (0,y)
  · rintro ⟨ha,hb⟩ x y
    simp only [extra, Prod.fst_add, Prod.snd_add]
    rw [ha _ _, hb _ _, add_add_add_comm]

def j (y : Dy) : Bit := if y = 0 then 0 else 1

def residual (g : Dy → Bit) (y : Dy) := g y + j y

theorem dy_card : Fintype.card Dy = 8 := by
  simp [Dy, Fintype.card_prod, Bit, ZMod.card]

theorem residual_even {g : Dy → Bit} (hw : ∑ y, g y = 1) :
    ∑ y, residual g y = 0 := by
  have hj : ∑ y, j y = 1 := by rw [sum_dyadic]; decide
  unfold residual
  rw [sum_add_distrib,hw,hj,Binary.twice]

omit [Fintype X] in
theorem realize {g : Dy → Bit} {h : X → Bit} (hg : g 0 = 0) (hh : h 0 = 0)
    (hw : ∑ y, g y = 1) (hl : Linear (residual g) ∨ ¬ Linear h) :
    ∃ t : Dy →+ Bit, ∃ z : Dy →+ X, ∀ y, residual g y = t y + h (z y) := by
  rcases hl with hl | hn
  · exact ⟨asHom hl, 0, fun y => by change _ = residual g y + h 0; rw [hh, add_zero]⟩
  obtain ⟨a,b,hab⟩ := from_nonlinear h hh hn
  obtain ⟨u,v,l,he⟩ := decompose (residual g) (by simp [residual,j,hg]) (residual_even hw)
  let z := (direction a).comp u + (direction b).comp v
  let t : Dy →+ Bit :=
    { toFun := fun y => l y - (h a * u y + h b * v y)
      map_zero' := by simp
      map_add' := by intros; simp only [map_add]; ring }
  refine ⟨t,z,?_⟩
  intro y
  change _ = l y - (h a*u y + h b*v y) + h (direction a (u y) + direction b (v y))
  rw [hab, he]
  ring

abbrev Domain (X : Type) := Bit × Dy × X

def dyad : Domain X →+ Dy where
  toFun w := w.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def odds : Domain X →+ X where
  toFun w := w.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

def realBit : Domain X →+ Bit where
  toFun w := w.1
  map_zero' := rfl
  map_add' _ _ := rfl

def EvenOnEight (h : X → Bit) :=
  ∀ W : Finset (Domain X), Plane W → W.card = 8 → ∑ w ∈ W, h (odds w) = 0

omit [Fintype X] in
/-- The product of the odd local groups can be arbitrarily large. -/
theorem odd_tables {I : Type} (s : Finset I) (π : I → X →+ Two)
    (k : I → Two → Bit) : EvenOnEight (fun x => ∑ i ∈ s, k i (π i x)) := by
  intro W hw he
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro i _
  exact local_pair ((π i).comp odds) (k i) (k := 4)
    (by simp [Two, Fintype.card_prod, Bit, ZMod.card]) hw (by omega)

omit [Fintype X] in
theorem necessary {g : Dy → Bit} {h : X → Bit} (hg : g 0 = 0) (hh : h 0 = 0)
    (ho : EvenOnEight h) {W : Finset (Domain X)}
    (hw : Avoid (neg (extra g h)) W) (hc : W.card = 8) :
    (∑ y, g y = 1) ∧ (Linear (residual g) ∨ ¬ Linear h) := by
  have hs : ∑ w ∈ W, (1 + realBit w + (g (dyad w) + h (odds w))) = 1 := by
    rw [sum_eq_single_of_mem 0 hw.1.zero]
    · simp [hg,hh]
    · intro w h' hn
      by_contra he
      exact hn (hw.2 _ h' he)
  have hr := local_pair realBit (fun x => 1 + x) (k := 2)
    (by rw [ZMod.card]) hw.1 (by omega)
  rw [sum_add_distrib,hr,sum_add_distrib,ho W hw.1 hc,zero_add,add_zero] at hs
  have hi : Set.InjOn (dyad (X := X)) (↑W : Set (Domain X)) := by
    intro x hx y hy e
    by_contra hn
    exact zero_ne_one ((cancel_collision dyad g hw.1 hx hy hn e).symm.trans hs)
  have hf : W.image dyad = univ := eq_univ_of_card _ <| by
    rw [card_image_iff.mpr hi,hc,dy_card]
  constructor
  · rw [← hf,sum_image hi,hs]
  by_cases hlin : Linear h
  · left
    have lift : ∀ y : Dy, ∃ w ∈ W, dyad w = y := by
      intro y
      exact mem_image.mp (by rw [hf]; exact mem_univ _)
    have eq : ∀ w ∈ W, residual g (dyad w) = realBit w + h (odds w) := by
      intro w h'
      by_cases hw0 : dyad w = 0
      · have h0 := hi h' hw.1.zero (hw0.trans (map_zero dyad).symm)
        rw [h0]
        simp [residual, j, hg, hh]
      have e : 1+realBit w+(g (dyad w)+h (odds w)) = 0 :=
        Classical.byContradiction fun hn => hw0 (by rw [hw.2 w h' hn, map_zero])
      have aux : ∀ x y z : Bit, 1+x+(y+z) = 0 → y+1 = x+z := by decide
      rw [residual,j,if_neg hw0]
      exact aux _ _ _ e
    intro x y
    obtain ⟨u,hu,rfl⟩ := lift x
    obtain ⟨v,hv,rfl⟩ := lift y
    rw [← map_add,eq _ (hw.1.add hu hv),eq _ hu,eq _ hv,
       map_add,map_add,hlin _ _, add_add_add_comm]
  · exact .inr hlin

omit [Fintype X] in
theorem sufficient {g : Dy → Bit} {h : X → Bit} (hg : g 0 = 0) (hh : h 0 = 0)
    (hw : ∑ y, g y = 1) (hl : Linear (residual g) ∨ ¬ Linear h) :
    ∃ W : Finset (Domain X), Avoid (neg (extra g h)) W ∧ W.card = 8 := by
  obtain ⟨t,z,he⟩ := realize hg hh hw hl
  let graph : Dy →+ Domain X :=
    { toFun := fun y => (t y, y, z y)
      map_zero' := by simp
      map_add' := by intro x y; simp [Prod.mk_add_mk] }
  have hi : Function.Injective graph := fun _ _ e => congrArg dyad e
  have hp : Plane (univ : Finset Dy) := ⟨mem_univ _, fun _ _ => mem_univ _⟩
  refine ⟨univ.image graph,⟨hp.image _,?_⟩,?_⟩
  · intro w ha hn
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    by_cases hy : y = 0
    · rw [hy,map_zero]
    have e := he y
    rw [residual,j,if_neg hy] at e
    have aux : ∀ a b c : Bit, a+1=b+c → 1+b+(a+c)=0 := by decide
    exact (hn (aux _ _ _ e)).elim
  · rw [card_image_of_injective _ hi,card_univ,dy_card]

theorem index_eight {g : Dy → Bit} {h : X → Bit} (hg : g 0 = 0) (hh : h 0 = 0)
    (ho : EvenOnEight h) {T : Finset (Domain X)}
    (hm : Optimal (neg (extra g h)) univ T) (hb : T.card ≤ 8) :
    T.card = 8 ↔ (∑ y, g y = 1) ∧ (Linear (residual g) ∨ ¬ Linear h) := by
  refine ⟨necessary hg hh ho hm.avoid, ?_⟩
  rintro ⟨hw,hl⟩
  obtain ⟨W,ha,hc⟩ := sufficient hg hh hw hl
  exact le_antisymm hb (hc ▸ hm.bound W (subset_univ _) ha)

end
end Minima.Tables
