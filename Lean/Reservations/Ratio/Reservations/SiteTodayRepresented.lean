import Reservations.SiteTodayRestore
/-!
# Representation is invariant under spoke switches (§11)

Every site with an available cheap spoke is already represented by
a retained edge of at most that price. In particular both choices at
a later exchange avoid either member of any ordinary, unrepresented
step at the same level.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
section Graph
open SimpleGraph
variable {ι κ τ : Type*} {part : ι → κ} {site : ι → τ} {D F : Finset ι} {p : ι → ℝ}

theorem at_site {b : τ} {a : κ ⊕ τ} (h : (forestGraph part site F).Adj (.inr b) a) :
    ∃ e ∈ F, site e = b := by
  induction F using Finset.induction_on with
  | empty => simp [forestGraph] at h
  | @insert e F he ih =>
    rw [insert_forest,sup_adj] at h
    rcases h with h|h
    · obtain ⟨f,hf,id⟩ := ih h
      exact ⟨f,mem_insert_of_mem hf,id⟩
    simp only [spoke,edge_adj,Sum.inr.injEq,reduceCtorEq,false_and,false_or] at h
    exact ⟨e,mem_insert_self _ _,h.1.1.symm⟩

theorem retained_at_site (tree : Kruskal part site p D F) {e : ι} (he : e ∈ D) :
    ∃ f ∈ F, p f ≤ p e ∧ site f = site e := by
  obtain ⟨r⟩ := (tree.covers e he).symm
  cases r with
  | cons a _ =>
    obtain ⟨f,hf,eq⟩ := at_site a
    exact ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2,eq⟩
end Graph

variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => row J A hh hc hT

def usedAt (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :=
  ((A.data hh).forest.image Prod.fst)

def used (J : Finset ℤ) (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :=
  J.biUnion (fun j => usedAt (A j) hh)

omit [NeZero n] in
theorem used_iff {i : Fin L.m} : i ∈ usedAt (A j) hh ↔
    ∃ e ∈ (A j).P.contacts, (A j).premium e < h ∧ e.1 = i := by
  constructor
  · intro hi
    obtain ⟨e,he,eq⟩ := mem_image.mp hi
    have mem := mem_filter.mp (((A j).data hh).kruskal.sub he)
    exact ⟨e,mem.1,mem.2,eq⟩
  rintro ⟨e,he,cheap,rfl⟩
  obtain ⟨f,hf,_,eq⟩ :=
    retained_at_site ((A j).data hh).kruskal (mem_filter.mpr ⟨he,cheap⟩)
  exact mem_image.mpr ⟨f,hf,eq⟩

omit [NeZero n] in
theorem used_level {i : Fin L.m} (hi : i ∈ usedAt (A j) hh) : (L.site i).level = j := by
  obtain ⟨e,he,_,rfl⟩ := (used_iff A hh).mp hi
  exact (A j).level _ ((A j).P.mem_contacts.mp he).1

omit [NeZero n] in
theorem used_card : (used J A hh).card = ∑ j ∈ J, (A j).represented hh := by
  refine card_biUnion ?_
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ ha hb =>
    ne ((used_level A hh ha).symm.trans (used_level A hh hb))

theorem ordinary_avoided (r : (ℱ).Index) {a : Label n}
    (ha : a ∈ (ℛ r).spokes) {i : Fin L.m} (off : i ∉ used J A hh)
    (lev : r.1.val ≤ (L.site i).level) (member : V ∈ (L.step i).ends) :
    a ∉ cutEdges V := by
  have cell := ((L.site i).mem_children.mp (L.removal_parent i member)).1
  rcases lev.eq_or_lt with eq|lt
  · rw [←eq] at cell
    obtain ⟨e,he,rfl⟩ := Board.decode (A:=A r.1) (hh:=hh) (K:=r.2.val) ha
    have act := Board.among he
    have endpoint := ((A r.1).P.ends _ ((A r.1).P.mem_contacts.mp act).1).mem.2
    have id : e.1 ∈ used J A hh := by
      refine mem_biUnion.mpr ⟨r.1,r.1.property,(used_iff A hh).mpr ⟨e,act,?_,rfl⟩⟩
      exact (mem_filter.mp he).2.trans_lt (Board.trigger (called J A hh hc hT r)).2.1
    have out₁ := cell.separate ((A r.1).cell act)
      (fun z => final_away ((A r.1).stays _ act) i (z ▸ member))
    have out₂ := cell.separate ((A r.1).end_cell ((A r.1).P.mem_contacts.mp act).1)
      (fun z => off (L.no_repeat endpoint (z ▸ member) ▸ id))
    obtain ⟨l,r,_⟩ := (A r.1).point_spec act
    intro cut
    rcases mem_cutEdges_pair.mp cut with hm|hm
    · exact disjoint_left.mp out₁ hm.1 l
    exact disjoint_left.mp out₂ hm.1 r
  exact cell.no_cut ((interval J A hh hc hT r ha).trans_lt (d.strict_price lt))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.ordinary_avoided
#print axioms Reservations.Assembly.Discount.Cutoff.used_card
