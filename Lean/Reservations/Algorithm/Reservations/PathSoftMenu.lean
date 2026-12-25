import Reservations.CloudJointChooser
import Reservations.PathSoftRelease

/-! # Section 6.3, exact menus and cheapest backups on the actual metric -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace HardChoice
variable (a : q.HardChoice H J) (F : Finset (Piece n))

def forbidden (U : Piece n) := (q.neighbors U).filter fun V => a.Own U V

theorem forbidden_one (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    (a.forbidden U).card ≤ 1 :=
  card_le_one.mpr fun _ hv _ hw => a.owns_once tree hu
    (mem_filter.mp hv).2 (mem_filter.mp hw).2

theorem one_excluded (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (hu : U ∈ a.selected) (hv : V ∈ a.selected) (he : R.graph.Adj U V) :
    (V ∈ a.forbidden U ∧ U ∉ a.forbidden V) ∨ (U ∈ a.forbidden V ∧ V ∉ a.forbidden U) := by
  have h₁ : V ∈ q.neighbors U := mem_filter.mpr ⟨q.ordinary_final (a.ordinary _ hv),he⟩
  have h₂ : U ∈ q.neighbors V := mem_filter.mpr ⟨q.ordinary_final (a.ordinary _ hu),he.symm⟩
  rcases Soft.owner (mem_filter.mp hj).2 (q.indexed_le tree.sub) tree.connect
    (q.indexed_forest tree.forest.acyclic) a.system a.free hu hv he with h|h
  · exact .inl ⟨mem_filter.mpr ⟨h₁,h⟩,fun hm => Soft.exclusive h (mem_filter.mp hm).2⟩
  exact .inr ⟨mem_filter.mpr ⟨h₂,h⟩,fun hm => Soft.exclusive h (mem_filter.mp hm).2⟩

def labels (V : Piece n) := offers V (a.allowed F V)

theorem omitted (hx : x ∈ subtourLP n) (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    (∑ e ∈ cutEdges U \ a.labels F U, x e) ≤
      1 - q.prize H J U + (∑ V ∈ F, q.bond q.F U V) +
        ∑ V ∈ a.forbidden U, pairSum x U V := by
  have ho := a.ordinary _ hu
  have hf := q.ordinary_final ho
  have ht := a.system.interior _ hu
  have hp : a.before U ∈ q.neighbors U := mem_filter.mpr
    ⟨q.blocks.sub _ tree.member (mem_erase.mp ht.flip.right.1).2,ht.flip.right.2⟩
  have h : ∀ V ∈ q.neighbors U,
      (if V ∈ q.neighbors U \ a.allowed F U then pairSum x U V else 0) ≤
        (if V = a.before U then pairSum x U V else 0) +
        (if V ∈ F then q.bond q.F U V else 0) +
        (if a.Own U V then pairSum x U V else 0) := by
    intro V hv
    have hz := pairSum_nonneg hx.1 U V
    rw [q.trim_ne hf (q.neighbors_mem hv).1 (q.neighbors_mem hv).2]
    by_cases hn : V = a.before U
    · split_ifs <;> linarith only [hz]
    have ht : Soft.Target R.graph J a.before U V :=
      ⟨q.witness_neighbors tree.member (a.member hu) ho hv,(q.neighbors_mem hv).2,hn⟩
    by_cases hm : V ∈ F
    · split_ifs <;> linarith only [hz]
    by_cases hw : a.Own U V
    · split_ifs <;> linarith only [hz]
    have hs : V ∈ a.allowed F U := mem_filter.mpr ⟨hv,⟨ht,hw⟩,hm⟩
    simp [hn,hm,hw,hs]
  have cost := sum_le_sum h
  have he : (q.neighbors U).filter (fun V => V ∈ q.neighbors U \ a.allowed F U) =
      q.neighbors U \ a.allowed F U := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,he,sum_ite_eq',ite_eq_left hp,
    ← sum_filter,← sum_filter] at cost
  have hb : (∑ V ∈ (q.neighbors U).filter (fun V => V ∈ F), q.bond q.F U V) ≤
      ∑ V ∈ F, q.bond q.F U V :=
    sum_le_sum_of_subset_of_nonneg (fun _ hv => (mem_filter.mp hv).2)
      (fun _ _ _ => q.bond_nn hx ..)
  rw [labels,q.offers_value hf (show a.allowed F U ⊆ q.neighbors U from filter_subset _ _),a.exactCredit _ hu,testCredit,forbidden]
  linarith only [cost,hb]

namespace Release
variable {a} (r : a.Release)

def repair (l : Label q.final.card → Label n) (U : Piece n) : Label n :=
  Assembly.Discount.Cutoff.Quotient.Listing.cheapest c (a.labels F U) (l (r.take U))

def rule (l : Label q.final.card → Label n) (U : Piece n) : Rule n :=
  ⟨U,a.labels F U,r.repair F l U⟩

theorem backup (tree : q.OnTree H J l) (hu : U ∈ a.selected)
    (hn : a.after U ∉ F) :
    r.repair F l U ∈ a.labels F U ∧ ∀ e ∈ a.labels F U, c (r.repair F l U) ≤ c e := by
  have h : (a.labels F U).Nonempty := ⟨l (r.take U),mem_offers.mpr
    ⟨_,a.admits_next tree hu hn,tree.label_pair (r.link _ hu).1 (r.link _ hu).2⟩⟩
  exact Assembly.Discount.Cutoff.Quotient.Listing.cheapest_spec c h (l (r.take U))

theorem safe (tree : q.OnTree H J l) (hu : U ∈ a.selected) (hn : a.after U ∉ F) :
    ¬(r.rule F l U).backup.IsDiag := by
  obtain ⟨V,hv,he⟩ := mem_offers.mp (r.backup F tree hu hn).1
  have hh := q.neighbors_mem (mem_filter.mp hv).1
  exact apart_edge (R.children_disjoint (q.final_sub (q.ordinary_final (a.ordinary _ hu)))
    (q.final_sub hh.1) hh.2.ne) he

theorem target {A : Piece n} (tree : q.OnTree H J l) (hu : U ∈ a.selected)
    (hn : a.after U ∉ F) (ha : Whole A J) (hit : Rule.held A (r.rule F l U)) :
    ∃ V ∈ J, R.graph.Adj U V ∧ V ≠ a.before U ∧ a.Admit U V ∧ V ∉ F ∧ See A U = See A V := by
  obtain ⟨e,he,hc⟩ := Rule.obtains _ hit (r.backup F tree hu hn).1
  obtain ⟨V,hv,hV,adj,h⟩ := q.see_offer tree.member (a.member hu)
    (a.ordinary _ hu) ha (a.allowed F U) (filter_subset _ _) he hc
  have hm := (mem_filter.mp hv).2
  exact ⟨_,hV,adj,hm.1.1.2.2,hm.1,hm.2,h⟩

end Release
end HardChoice
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HardChoice.omitted
#print axioms Reservations.Bands.Region.Schedule.HardChoice.one_excluded
