import Minima.Coordinates

/-!
# A family indexed by the edges of a finite graph

The distinguished curve has positive sign at zero. The edge signs have
a shared linear part plus a difference of valuation bits.
-/

open Finset
open scoped Classical
namespace Minima.Colour
noncomputable section

variable {D B X E : Type} [AddCommGroup D] [AddCommGroup B]
    {L : Places D B} {V : Finset D} {n : ℕ}

def Ground (C : Cost L) (V : Finset D) := total C.r V = C.r 0

def Minimum (C : Cost L) (V : Finset D) :=
  2 * (total C.r V + 1) = 2 * C.r 0 + V.card

theorem quiet {C : Cost L} {τ : B →+ Bit} (hv : Plane V)
    (hs : ∀ b, C.hit b ↔ τ b ≠ 0) (hg : Ground C V) : Silent L V τ := by
  intro x hx
  by_contra hn
  have hr := C.odd ((hs _).mpr hn)
  have hne : x ≠ 0 := fun h => hn (by rw [h, map_zero, map_zero])
  have hle := single_le_sum (f := C.r) (s := V.erase 0)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hx⟩)
  have eq := add_sum_erase V C.r hv.zero
  unfold Ground total at hg
  omega

theorem quiet_converse {C : Cost L} {τ : B →+ Bit} (hv : Plane V)
    (hs : ∀ b, C.hit b ↔ τ b ≠ 0) (h : Silent L V τ)
    (hl : ∀ d ∈ V, d ≠ 0 → C.r d ≤ 1) : Ground C V := by
  refine even_cost hv C.r ?_
  intro x hx hn
  rw [C.small_value (hl x hx hn), if_neg (fun he => (hs _).mp he (h x hx))]

variable [Binary D]

theorem zeros (hv : Plane V) (f : B →+ Bit) :
    2 * (zeroFibre (f.comp L.loc) V).card =
      V.card + if Silent L V f then V.card else 0 := by
  let g := f.comp L.loc
  have he := fibre_size g hv
  by_cases hs : Silent L V f
  · have e : V.image g = {0} := by
      ext x
      rw [mem_singleton]
      constructor
      · rintro hx
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
        exact hs d hd
      · rintro rfl
        exact mem_image.mpr ⟨0,hv.zero,map_zero _⟩
    rw [e,card_singleton] at he
    rw [if_pos hs]
    change 2 * (zeroFibre g V).card = _
    omega
  · have h : ∃ d ∈ V, g d ≠ 0 := by
      by_contra! hx
      exact hs hx
    obtain ⟨d,hd,hg⟩ := h
    have e : V.image g = univ := by
      apply eq_univ_of_forall
      intro b
      rcases (show ∀ x y : Bit, y ≠ 0 → x = 0 ∨ x = y by decide) b (g d) hg with rfl | rfl
      · exact mem_image.mpr ⟨0,hv.zero,map_zero _⟩
      · exact mem_image_of_mem _ hd
    rw [e,card_univ,ZMod.card] at he
    rw [if_neg hs]
    change 2 * (zeroFibre g V).card = _
    omega

theorem edge_bound {C : Cost L} {f : B →+ Bit} (hv : Plane V)
    (hs : ∀ b, C.hit b ↔ f b = 0) :
    2 * C.r 0 + V.card + (if Silent L V f then V.card else 0) ≤
      2 * (total C.r V + 1) := by
  have he := cost_base hv (p := fun d => (f.comp L.loc) d = 0) (map_zero _) C.r
    (fun _ _ h => C.odd ((hs _).mpr h))
  have hz := zeros (L := L) hv f
  unfold total
  unfold zeroFibre at hz
  omega

theorem edge_equal {C : Cost L} {f : B →+ Bit} (hv : Plane V)
    (hs : ∀ b, C.hit b ↔ f b = 0)
    (hl : ∀ d ∈ V, d ≠ 0 → C.r d ≤ 1) :
    2 * (total C.r V + 1) =
      2 * C.r 0 + V.card + (if Silent L V f then V.card else 0) := by
  have he := exact_cost hv (p := fun d => (f.comp L.loc) d = 0) (map_zero _) C.r
    (fun d hd hn => by
      rw [C.small_value (hl d hd hn)]
      by_cases he : f (L.loc d) = 0 <;> simp [hs,he])
  have hz := zeros (L := L) hv f
  unfold total
  unfold zeroFibre at hz
  omega

/-- Vertex set X, edge set F with endpoint maps a and b. -/
structure Model (L : Places D B) (C : Option E → Cost L)
    (F : Finset E) (a b : E → X) where
  τ : B →+ Bit
  v : X → B →+ Bit
  base : ∀ y, (C none).hit y ↔ τ y ≠ 0
  edge : ∀ e ∈ F, ∀ y, (C (some e)).hit y ↔ (τ + v (a e) - v (b e)) y = 0
  free : ∀ c : X → Bit, ∃ y, τ y = 0 ∧ ∀ x, v x y = c x

variable {C : Option E → Cost L} {F : Finset E} {a b : E → X}

def Proper (F : Finset E) (a b : E → X) (c : X → Fin n → Bit) :=
  ∀ e ∈ F, c (a e) ≠ c (b e)

def Joint (C : Option E → Cost L) (F : Finset E) (V : Finset D) :=
  Ground (C none) V ∧ ∀ e ∈ F, Minimum (C (some e)) V

omit [Binary D] in
theorem same (G : Model L C F a b) {z : Fin n → B} (ht : Tests L V z)
    (h : Silent L V G.τ) (e : E) :
    Silent L V (G.τ + G.v (a e) - G.v (b e)) ↔
      (fun i => G.v (a e) (z i)) = (fun i => G.v (b e) (z i)) := by
  rw [ht _,funext_iff]
  have hz := (ht G.τ).mp h
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,hz,zero_add,sub_eq_zero]

theorem necessary (G : Model L C F a b) (hv : Plane V) (hc : V.card = 2^n)
    (h : Joint C F V) : ∃ c : X → Fin n → Bit, Proper F a b c := by
  obtain ⟨z,ht⟩ := read_columns L hv hc
  have hq := quiet hv G.base h.1
  refine ⟨fun x i => G.v x (z i),?_⟩
  intro e he eq
  have hle := edge_bound hv (G.edge e he)
  rw [if_pos ((same G ht hq e).mpr eq)] at hle
  have hm := h.2 e he
  have hp := hv.pos
  unfold Minimum at hm
  omega

theorem sufficient (G : Model L C F a b) (H : Inputs L (allLow C))
    {c : X → Fin n → Bit} (hp : Proper F a b c) :
    ∃ V : Finset D, Plane V ∧ V.card = 2^n ∧ Joint C F V ∧ ∃ j, Marked L V j := by
  classical
  choose z hz hvz using (fun i : Fin n => G.free (fun x => c x i))
  let S := insert none (F.image some)
  obtain ⟨V,hv,hc,ht,hl,hm⟩ := write_columns H S z
  have hq := (ht G.τ).mpr hz
  refine ⟨V,hv,hc,⟨quiet_converse hv G.base hq (hl none (mem_insert_self ..)),?_⟩,hm⟩
  intro e he
  have hi : some e ∈ S := mem_insert_of_mem (mem_image_of_mem _ he)
  have hn : ¬ Silent L V (G.τ + G.v (a e) - G.v (b e)) := by
    intro h'
    apply hp e he
    funext i
    exact (hvz i _).symm.trans ((congrFun ((same G ht hq e).mp h') i).trans (hvz i _))
  unfold Minimum
  rw [edge_equal hv (G.edge e he) (hl _ hi),if_neg hn,add_zero]

theorem criterion (G : Model L C F a b) (H : Inputs L (allLow C)) (n : ℕ) :
    (∃ V : Finset D, Plane V ∧ V.card = 2^n ∧ Joint C F V) ↔
      ∃ c : X → Fin n → Bit, Proper F a b c := by
  constructor
  · rintro ⟨_,hv,hc,hj⟩
    exact necessary G hv hc hj
  · rintro ⟨_,hp⟩
    obtain ⟨V,hv,hc,hj,_⟩ := sufficient G H hp
    exact ⟨V,hv,hc,hj⟩

end
end Minima.Colour
