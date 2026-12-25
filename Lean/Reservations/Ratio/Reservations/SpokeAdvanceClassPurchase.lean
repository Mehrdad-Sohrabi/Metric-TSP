import Reservations.SpokeAdvanceClassChoice

/-! Buy a cheapest nonprincipal attachment to each of the other
classes. Its low count is exactly the number of cheap other classes. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {W : Realized L T} {G : Grouping L i} {D : Slot L i}
  {C E U V : Piece n} {e : Label n} {t : ℝ}

def sides (G : Grouping L i) (D : Slot L i) := G.pieces.erase D.C

structure Purchase (W : Realized L T) (G : Grouping L i) (D : Slot L i) (Y : Labels n)
    : Prop extends Best W G D where
  extra : ∀ f ∈ Y, ∃ C ∈ sides G D, f ∈ links L i C
  owns : ∀ C ∈ sides G D, ∃ f ∈ Y, f ∈ links L i C ∧ ∀ e ∈ links L i C, c f ≤ c e
  count : Y.card = (sides G D).card

variable [NeZero n]

theorem purchase_exists (W : Realized L T) (G : Grouping L i) :
    ∃ D : Slot L i, ∃ Y, Purchase W G D Y := by
  obtain ⟨D,p⟩ := best_exists W G
  choose! q hit cheap using fun C (hc : C ∈ sides G D) =>
    exists_min_image _ c (G.touches C (mem_of_mem_erase hc))
  have inj : Set.InjOn q (sides G D) := by
    intro C hC E hE eq
    exact G.separate C (mem_of_mem_erase hC) E (mem_of_mem_erase hE) _ (hit C hC)
      (eq.symm ▸ hit E hE)
  refine ⟨D,(sides G D).image q,p,?_,?_,card_image_iff.mpr inj⟩
  · intro e he
    obtain ⟨C,hC,rfl⟩ := mem_image.mp he
    exact ⟨C,hC,hit _ hC⟩
  exact fun C hC => ⟨q C,mem_image_of_mem q hC,hit _ hC,cheap _ hC⟩

omit [NeZero n] in
theorem not_mate {U : Piece n} (_hu : U ∈ (L.step i).ends) (inside : C ⊆ L.rest i)
    (he : e ∈ ports L i U C) : e ∉ betweenEdges (L.U i) (L.V i) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp (mem_inter.mp he).1).2
  intro hit
  rcases mem_betweenEdges_pair.mp hit with p|p
  · exact disjoint_left.mp (end_rest (show L.V i ∈ (L.step i).ends from
      mem_insert_of_mem (mem_singleton_self _))) p.2 (inside hb)
  exact disjoint_left.mp (end_rest (show L.U i ∈ (L.step i).ends from mem_insert_self ..)) p.1 (inside hb)

def bought (D : Slot L i) (Y : Labels n) := insert D.mate (insert D.link Y)

namespace Purchase
variable {Y : Labels n} (P : Purchase W G D Y)
include P
omit [NeZero n]

theorem no_pair (he : e ∈ Y) : e ≠ D.mate := by
  obtain ⟨C,hC,m⟩ := P.extra e he
  have sub := G.inside C (mem_of_mem_erase hC)
  have off := (mem_union.mp m).elim (not_mate (mem_insert_self ..) sub)
    (not_mate (mem_insert_of_mem (mem_singleton_self _)) sub)
  rintro rfl
  rw [P.mate] at off
  exact off (Slot.original W i).pair

theorem no_link (he : e ∈ Y) : e ≠ D.link := by
  obtain ⟨C,hC,m⟩ := P.extra e he
  rintro rfl
  exact (mem_erase.mp hC).1 (G.separate C (mem_of_mem_erase hC) _ P.piece _ m
    (linked D.ends.mem.2 P.link))

theorem pair_first : D.mate ≠ D.link := by
  intro eq
  have no := not_mate D.ends.mem.2 D.localClass P.link
  rw [←eq,P.mate] at no
  exact no (Slot.original W i).pair

theorem no_current : D.mate ∉ insert D.link Y := fun h =>
  (mem_insert.mp h).elim P.pair_first (fun m => P.no_pair m rfl)

theorem count_all : (bought D Y).card = G.pieces.card + 1 := by
  have off : D.link ∉ Y := fun h => P.no_link h rfl
  rw [bought,card_insert_of_notMem P.no_current,card_insert_of_notMem off,P.count,
    sides,card_erase_add_one P.piece]

theorem valid : bought D Y ⊆ L.allBills i := by
  intro e he
  rcases mem_insert.mp he with rfl|m
  · rw [P.mate]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,W.plan.no_loop i (.inl rfl)⟩,(W.mate i).1⟩
  rcases mem_insert.mp m with rfl|h
  · exact port_all D.ends.mem.2 D.localClass P.link
  obtain ⟨C,hC,m⟩ := P.extra e h
  exact link_all (G.inside C (mem_of_mem_erase hC)) m

theorem counted (t : ℝ) :
    (if c D.mate < t then 1 else 0) + (if c D.link < t then 1 else 0) +
      (Y.filter fun e => c e < t).card ≤ ((bought D Y).filter (fun e => c e < t)).card := by
  have off : D.link ∉ Y := fun h => P.no_link h rfl
  have left : D.mate ∉ (insert D.link Y).filter (fun e => c e < t) :=
    fun h => P.no_current (mem_filter.mp h).1
  have right : D.link ∉ Y.filter (fun e => c e < t) := fun h => off (mem_filter.mp h).1
  by_cases a : c D.mate < t
  · rw [bought,filter_insert,ite_eq_left a,ite_eq_left a,card_insert_of_notMem left,filter_insert]
    by_cases b : c D.link < t <;> simp only [b,↓reduceIte,card_insert_of_notMem right] <;> omega
  rw [bought,filter_insert,ite_eq_right a,ite_eq_right a,filter_insert]
  by_cases b : c D.link < t <;> simp only [b,↓reduceIte,card_insert_of_notMem right] <;> omega

end Purchase
end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.purchase_exists
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Purchase.counted
