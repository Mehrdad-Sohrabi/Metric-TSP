import Reservations.Play

/-!
# Choosing the four positions of a support

The local outcome records the actual sum of gains and the multiset of
fresh edges. Neither is divided by seven until the tours are compared.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ : ℝ} {k : ℕ} {V : Position → Prop}

def Offer (G : Edges n) (W : Finset (Label n)) (P U : Shore n) (c x : Vec n)
    (V : Position → Prop) (value : ℝ) (new : Edges n) : Prop :=
  ∃ m : Position → Move n, ∃ extra : Position → Edges n,
    Traffic G P U m extra ∧
    (∀ p, (m p).hold → V p) ∧
    (∀ p, ∀ Q ⊆ P, (Q ⊆ U ∨ Disjoint Q U) → InducesTreeOn Q W →
      ∀ f ∈ (m p).add, f ∉ internalEdges Q) ∧
    value ≤ ∑ p, (m p).gain c x P U ∧
    (∑ p, extra p) = new

theorem Offer.mono {r z : ℝ} {new : Edges n}
    (h : Offer G W P U c x V z new) (le : r ≤ z) :
    Offer G W P U c x V r new := by
  obtain ⟨m,extra,ht,ho,hp,hg,he⟩ := h
  exact ⟨m,extra,ht,ho,hp,le.trans hg,he⟩

theorem Offer.zero (e : Label n) (base : Spans G P) :
    Offer G W P U c x V 0 0 := by
  let m : Move n := ⟨0,0,e,false⟩
  refine ⟨fun _ => m,fun _ => 0,⟨fun p => ?_,?_⟩,by simp [m],by simp [m],
    by simp [m,Move.gain,Move.held,cost],by simp⟩
  · refine ⟨by simp [m],by simp [m],by simp [m],by simp [m],
      by simp [m],by simp [m],?_⟩
    simpa [m,Move.held] using base
  · exact fun _ _ => ⟨[],.none,fun _ => rfl,by simp [m,repairParity,Loss.lost,count,bit]⟩

theorem complete_frame {p q : Position} (hpq : p ≠ q) :
    ∃ r u v : Position, p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧ u ≠ v ∧
      ∀ z, Exterior.support r z = true ↔ z = p ∨ z = q ∨ z = u ∨ z = v := by
  obtain ⟨r,hp,hq⟩ := common_support p q
  let D := univ.filter (Exterior.support r · = true)
  have hd : D.card = 4 := by unfold D; cases r <;> decide
  have hi : p ∈ D := mem_filter.mpr ⟨mem_univ _,hp⟩
  have hj : q ∈ D.erase p := mem_erase.mpr ⟨hpq.symm,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  have ht : ((D.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,hd]
  obtain ⟨u,v,huv,eq⟩ := card_eq_two.mp ht
  have hw (z) : (z ≠ q ∧ z ≠ p ∧ Exterior.support r z = true) ↔ z = u ∨ z = v := by
    have hh := Finset.ext_iff.mp eq z
    simpa [D] using hh
  have hu := (hw u).mpr (Or.inl rfl)
  have hv := (hw v).mpr (Or.inr rfl)
  refine ⟨r,u,v,hu.2.1.symm,hv.2.1.symm,hu.1.symm,hv.1.symm,huv,?_⟩
  intro z
  by_cases h : z = p
  · subst z; simp [hp]
  by_cases h' : z = q
  · subst z; simp [hq]
  simpa [h,h'] using hw z

namespace Panel
variable (t : Panel G W P U c s ρ k)

theorem point_offer {e : Label n} (he : e ∈ t.L) (hu : t.L.card = 1)
    {p : Position} (hp : V p) :
    Offer G W P U c x V ((t.move (.hold e)).gain c x P U) 0 := by
  let a : Position → Play n := fun z => if z = p then .hold e else .idle
  have hg (z) : Play.Good t.L P U (a z) := by
    unfold a; split <;> simp [Play.Good,he]
  have hs : Shape t.A a :=
    .inr ⟨(t.unit hu).1,p,by intro z; by_cases h : z = p <;> simp [h,a,Play.active]⟩
  have hn : Unique a := by
    intro z w f hz
    unfold a at hz; split at hz <;> contradiction
  refine ⟨fun z => t.move (a z),fun z => (a z).fresh,t.traffic hg hs hn,?_,
    fun z _ hq hside ht => t.protected_move (hg z) hq hside ht,?_,?_⟩
  · intro z hz
    by_cases h : z = p
    · rwa [h]
    · simp [a,h,move] at hz
  · rw [sum_eq_single p]
    · simp [a]
    · intro z _ hz; simp [a,hz,move,Move.gain,Move.held,cost]
    · simp
  · exact sum_eq_zero fun z _ => by unfold a; split <;> rfl

theorem four_offer {e f : Label n} (he : e ∈ t.L) (hf : f ∈ t.L)
    {p q : Position} (hpq : p ≠ q) (hp : V p)
    (b d : Play n) (gb : Play.Good t.L P U b) (gd : Play.Good t.L P U d)
    (ab : b.active = true) (ad : d.active = true)
    (nb : ∀ g, b ≠ .keep g) (nd : d ≠ .keep f)
    (hb : (t.move b).hold → V q) (hd : (t.move d).hold = false) :
    Offer G W P U c x V
      ((t.move (.hold e)).gain c x P U + (t.move b).gain c x P U +
        (t.move (.keep f)).gain c x P U + (t.move d).gain c x P U)
      (b.fresh + d.fresh) := by
  obtain ⟨r,u,v,hpu,hpv,hqu,hqv,huv,hr⟩ := complete_frame hpq
  let a : Position → Play n := fun z =>
    if z = p then .hold e else if z = q then b else if z = u then .keep f else
      if z = v then d else .idle
  have ap : a p = .hold e := by simp [a]
  have aq : a q = b := by simp [a,hpq.symm]
  have au : a u = .keep f := by simp [a,hpu.symm,hqu.symm]
  have av : a v = d := by simp [a,hpv.symm,hqv.symm,huv.symm]
  have off (z) (hz : z ∉ ({p,q,u,v} : Finset Position)) : a z = .idle := by
    simp only [mem_insert,mem_singleton,not_or] at hz
    simp [a,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  have good (z) : Play.Good t.L P U (a z) := by
    unfold a
    split_ifs <;> first | exact gb | exact gd | exact he | exact hf | trivial
  have hs : Shape t.A a := by
    refine .inl ⟨r,fun z => Bool.eq_iff_iff.mpr ?_⟩
    rw [hr]
    by_cases hz : z ∈ ({p,q,u,v} : Finset Position)
    · simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [ap,aq,au,av,ab,ad] <;> rfl
    · rw [off z hz]; simpa [Play.active] using hz
  have hu : Unique a := by
    have loc (z : Position) (g : Label n) (hz : a z = .keep g) :
        z = u ∧ f = g ∨ z = v ∧ f ≠ g := by
      by_cases hx : z ∈ ({p,q,u,v} : Finset Position)
      · simp only [mem_insert,mem_singleton] at hx
        rcases hx with h|h|h|h <;> subst z
        · rw [ap] at hz; contradiction
        · rw [aq] at hz; exact (nb g hz).elim
        · rw [au] at hz; exact .inl ⟨rfl,Play.keep.inj hz⟩
        · rw [av] at hz; exact .inr ⟨rfl,fun h => nd (h.symm ▸ hz)⟩
      · rw [off z hx] at hz; contradiction
    intro z w g hz hw
    rcases loc z g hz with ⟨hz,h1⟩|⟨hz,h1⟩ <;>
      rcases loc w g hw with ⟨hw,h2⟩|⟨hw,h2⟩ <;>
        first | exact hz.trans hw.symm | contradiction
  have four {M : Type} [AddCommMonoid M] (F : Play n → M) (h : F .idle = 0) :
      ∑ z, F (a z) = F (.hold e) + F b + F (.keep f) + F d := by
    rw [← sum_subset (subset_univ ({p,q,u,v} : Finset Position))
      (fun z _ hz => by rw [off z hz,h])]
    rw [sum_insert (by simp [hpq,hpu,hpv]),sum_insert (by simp [hqu,hqv]),
      sum_pair huv,ap,aq,au,av]
    simp only [add_assoc]
  refine ⟨fun z => t.move (a z),fun z => (a z).fresh,t.traffic good hs hu,?_,
    fun z _ hq hside ht => t.protected_move (good z) hq hside ht,?_,?_⟩
  · intro z hz
    by_cases hx : z ∈ ({p,q,u,v} : Finset Position)
    · simp only [mem_insert,mem_singleton] at hx
      rcases hx with h|h|h|h <;> subst z
      · exact hp
      · apply hb; simpa only [aq] using hz
      · simp [au,move] at hz
      · simp [av,hd] at hz
    · simp [off z hx,move] at hz
  · exact (four (fun a => (t.move a).gain c x P U)
      (by simp [move,Move.gain,Move.held,cost])).symm.le
  · simpa only [show Play.fresh (Play.hold e) = 0 from rfl,
      show Play.fresh (Play.keep f) = 0 from rfl,zero_add,add_zero] using
      four Play.fresh rfl

end Panel
end Reservations.Exterior.Exchange
