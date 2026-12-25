import Reservations.PathStepContacts

/-!
# Claim (path:token), the opening forest after contracting final components

Count the removed children met by the carriers and contract every final
component. Each unmarked opening link contributes one to the rank, in
addition to one for each active component of the region before removal.
The ordinary incidence bound counts only the actual ordinary side contacts.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Schedule Residual Route
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {s : Step n}
  {q : Schedule R R.children} {X Y : Finset (Piece n)} {E M E' M' : Edges n}

structure RankData (q : Schedule R R.children) (p : Schedule R Y)
    (E M : Edges n) : Prop where
  sub : M ≤ E
  size : E.card ≤ p.steps.card + ∑ s ∈ p.steps, s.increase R
  ordinary : ordinaryHits q (E-M) + M.card ≤ p.steps.card +
    ∑ s ∈ p.steps, (SiteWitnesses.ordinarySides q s).card
  rank : ∀ X, CoversEnds R (E-M) X →
    (hits R Y X).card + (E-M).card ≤ (hits R p.final X).card + ((Y \ p.final) ∩ X).card

theorem active_split (a : s.Available R) (h : Y ⊆ s.rest) (X) :
    ((s.live \ Y) ∩ X).card = (s.ends ∩ X).card + ((s.rest \ Y) ∩ X).card := by
  have he : s.live = s.ends ∪ s.rest := by
    ext U
    rw [mem_union,rest_iff]
    exact ⟨fun hu => or_iff_not_imp_left.mpr (fun hh => ⟨hu,hh⟩),
      fun hu => hu.elim (fun hm => ends_sub a hm) And.left⟩
  have hd : Disjoint s.ends Y := s.disjoint_ends.mono_right h
  have hx : (s.live \ Y) ∩ X = (s.ends ∩ X) ∪ ((s.rest \ Y) ∩ X) := by
    rw [he,union_sdiff_distrib,sdiff_eq_self_of_disjoint hd]
    ext U
    simp only [mem_union,mem_inter,or_and_right]
  rw [hx,card_union_of_disjoint]
  exact s.disjoint_ends.mono inter_subset_left (inter_subset_left.trans sdiff_subset)

theorem RankData.restore {p : Schedule R s.live} {u : Schedule R s.rest}
    (hs : s ∈ p.steps) (hq : s ∈ q.steps)
    (hf : u.final = p.final) (he : u.steps = p.steps.erase s)
    (w : Pattern R s E M) (g : RankData q u E' M') :
    RankData q p (E+E') (M+M') := by
  have h := (q.selected _ hq).toAvailable
  have sub := add_le_add w.sub g.sub
  have sep : E+E'-(M+M') = (E-M)+(E'-M') := by
    apply (tsub_eq_iff_eq_add_of_le sub).mpr
    rw [add_add_add_comm (E-M) (E'-M'),tsub_add_cancel_of_le w.sub,tsub_add_cancel_of_le g.sub]
  have hsize : p.steps.card = u.steps.card+1 := by rw [he,card_erase_add_one hs]
  refine ⟨sub,?_,?_,?_⟩
  · rw [Multiset.card_add,← add_sum_erase p.steps _ hs,← he]
    have hc := g.size
    have hw := w.size
    have ha := h.side_count
    omega
  · rw [sep,hits_add,Multiset.card_add,← add_sum_erase p.steps _ hs,← he]
    have hc := g.ordinary
    have hw := w.ordinary_bound hq
    omega
  intro X hX
  rw [sep] at hX ⊢
  have h₁ := w.rank h (hX.of_le le_self_add)
  have h₂ := g.rank X (hX.of_le le_add_self)
  rw [Multiset.card_add,← hf,active_split h u.final_sub]
  omega

theorem RankData.nil (p : Schedule R Y) (he : p.steps = ∅) (hf : p.final = Y) :
    RankData q p 0 0 := by
  refine ⟨le_rfl,by simp,?_,?_⟩
  · simp [he,hits_zero]
  intro X _
  simp [hf]

end Reservations.Bands.Region.Step
