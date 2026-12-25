import Reservations.PathExposedNeighbours

/-!
# Colouring the conflict graph without a polygon embedding

If two adjacent witnesses separate other witnesses, split the problem
along the edge and permute the colours to agree there. Otherwise the
degree bound in the core gives the same bound in the induced graph.
-/

noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1500000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W J : Finset V} {u v z w : V} {d : ℕ}

def Colours (G : SimpleGraph V) (W : Finset V) (d : ℕ) : Prop :=
  ∃ f : V → Fin d, ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → f u ≠ f v

theorem bounded_colours (h : ∀ u ∈ W, (W.filter (G.Adj u)).card ≤ d) :
    Colours G W (d+1) := by
  induction W using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert u W hu ih =>
    obtain ⟨f,hf⟩ := ih fun v hv =>
      (card_le_card (filter_subset_filter _ (subset_insert u W))).trans (h _ (mem_insert_of_mem hv))
    let S := (W.filter (G.Adj u)).image f
    have hs : S.card ≤ d := card_image_le.trans <|
      (card_le_card (filter_subset_filter _ (subset_insert u W))).trans (h _ (mem_insert_self _ _))
    have ha : ¬univ ⊆ S := by
      intro he
      have hh := card_le_card he
      rw [card_univ,Fintype.card_fin] at hh
      omega
    obtain ⟨a,_,ha⟩ := not_subset.mp ha
    have away (v : V) (hv : v ∈ W) (he : G.Adj u v) : a ≠ f v :=
      fun eq => ha (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,eq.symm⟩)
    have vn (v : V) (hv : v ∈ W) : v ≠ u := by rintro rfl; exact hu hv
    refine ⟨fun v => if v = u then a else f v,?_⟩
    intro v hv w hw he
    dsimp only
    rcases mem_insert.mp hv with eq|hm
    · subst v
      have hw' := (mem_insert.mp hw).resolve_left he.ne.symm
      rw [ite_eq_left rfl,ite_eq_right he.ne.symm]
      exact away _ hw' he
    rcases mem_insert.mp hw with eq|hn
    · subst w
      rw [ite_eq_right he.ne,ite_eq_left rfl]
      exact (away _ hm he.symm).symm
    rw [ite_eq_right (vn _ hn),ite_eq_right (vn _ hm)]
    exact hf v hm w hn he

theorem align_pair {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin d), e a = i ∧ e b = j := by
  let p := Equiv.swap a i
  have pa : p a = i := Equiv.swap_apply_left _ _
  have hb : i ≠ p b := pa ▸ (show p a ≠ p b from p.injective.ne hab)
  refine ⟨p.trans (Equiv.swap (p b) j),?_,?_⟩
  · rw [Equiv.trans_apply,pa,Equiv.swap_apply_of_ne_of_ne hb hij]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

def wing (W : Finset V) (u v : V) (P : V → Prop) :=
  W.filter (fun a => a = u ∨ a = v ∨ P a)

theorem mem_wing {P : V → Prop} :
    z ∈ wing W u v P ↔ z ∈ W ∧ (z = u ∨ z = v ∨ P z) := mem_filter

theorem glue_colours (hu : u ∈ W) (hv : v ∈ W) (he : G.Adj u v) (P : V → Prop)
    (step : ∀ a ∈ (W.erase u).erase v, ∀ b ∈ (W.erase u).erase v, G.Adj a b → P a → P b)
    (hl : Colours G (wing W u v P) d) (hr : Colours G (wing W u v (fun a => ¬ P a)) d) :
    Colours G W d := by
  obtain ⟨f,hf⟩ := hl
  obtain ⟨g,hg⟩ := hr
  have h₁ := hf _ (mem_filter.mpr ⟨hu,.inl rfl⟩) _ (mem_filter.mpr ⟨hv,.inr (.inl rfl)⟩) he
  have h₂ := hg _ (mem_wing.mpr ⟨hu,.inl rfl⟩) _ (mem_wing.mpr ⟨hv,.inr (.inl rfl)⟩) he
  obtain ⟨e,eu,ev⟩ := align_pair h₂ h₁
  let t := fun a => if P a then f a else e (g a)
  have left (a : V) (ha : a ∈ wing W u v P) : t a = f a := by
    rcases (mem_filter.mp ha).2 with rfl|rfl|h
    · exact ite_eq_left_iff.mpr (fun _ => eu)
    · exact ite_eq_left_iff.mpr (fun _ => ev)
    exact ite_eq_left h
  have right (a : V) (ha : a ∈ wing W u v (fun a => ¬ P a)) : t a = e (g a) := by
    rcases (mem_wing.mp ha).2 with rfl|rfl|h
    · exact ite_eq_right_iff.mpr (fun _ => eu.symm)
    · exact ite_eq_right_iff.mpr (fun _ => ev.symm)
    exact ite_eq_right h
  refine ⟨t,?_⟩
  intro a ha b hb hab
  by_cases l : a ∈ wing W u v P ∧ b ∈ wing W u v P
  · rw [left _ l.1,left _ l.2]
    exact hf _ l.1 _ l.2 hab
  have r : a ∈ wing W u v (fun a => ¬ P a) ∧ b ∈ wing W u v (fun a => ¬ P a) := by
    have st (x y : V) (hx : x ∈ W) (hy : y ∈ W) (e' : G.Adj x y)
        (hk : ¬(x ∈ wing W u v P ∧ y ∈ wing W u v P)) :
        x ∈ wing W u v (fun a => ¬ P a) := by
      refine mem_wing.mpr ⟨hx,or_iff_not_imp_left.mpr fun xu =>
        or_iff_not_imp_left.mpr fun xv xp => hk ⟨mem_filter.mpr ⟨hx,.inr (.inr xp)⟩,
          mem_filter.mpr ⟨hy,or_iff_not_imp_left.mpr fun yu => or_iff_not_imp_left.mpr fun yv => ?_⟩⟩⟩
      exact step x (mem_erase.mpr ⟨xv,mem_erase.mpr ⟨xu,hx⟩⟩)
        y (mem_erase.mpr ⟨yv,mem_erase.mpr ⟨yu,hy⟩⟩) e' xp
    exact ⟨st a b ha hb hab l,st b a hb ha hab.symm (mt And.symm l)⟩
  rw [right _ r.1,right _ r.2]
  exact e.injective.ne (hg _ r.1 _ r.2 hab)

end Reservations.Bands.Residual
