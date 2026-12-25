import Reservations.PathStepCarriers

/-!
# Claim (path:token), contacts with ordinary final children

The pair endpoints are never final. Thus an untracked principal
link can reach at most one ordinary child. Each side link can reach
one only if its actual side is counted by the ordinary-contact credit.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Schedule Residual Route
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {s : Step n}
  {q : Schedule R R.children} {U V : Piece n} {e : Label n} {E M : Edges n}

def ordinaryHits (q : Schedule R R.children) (E : Edges n) :=
  ∑ U ∈ q.ordinary, crossings U E

theorem hits_add (q : Schedule R R.children) (E M : Edges n) :
    ordinaryHits q (E+M) = ordinaryHits q E + ordinaryHits q M := by
  simp only [ordinaryHits,Route.crossed,sum_add_distrib]

theorem hits_zero (q : Schedule R R.children) : ordinaryHits q 0 = 0 := by
  simp [ordinaryHits,crossings]

theorem at_side (hs : s ∈ q.steps) (hu : U ∈ s.ends)
    (hv : V ∈ R.children) (he : e ∈ betweenEdges U V) :
    ordinaryHits q {e} ≤ if V ∈ q.ordinary then 1 else 0 := by
  have h := (q.selected _ hs).toAvailable
  have hn := q.end_not_final hs hu
  have hx : U ∈ R.children := h.sub (ends_sub h hu)
  have hh (W) (hw : W ∈ q.ordinary) (ne : W ≠ V) : crossings W {e} = 0 := by
    have hm := q.ordinary_final hw
    have ha := q.final_sub hm
    refine Route.quiet fun i hi => ?_
    rw [Multiset.mem_singleton.mp hi]
    exact absent (R.children_disjoint ha hx (fun eq => hn (eq ▸ hm)))
      (R.children_disjoint ha hv ne) he
  rw [ordinaryHits]
  split
  next hv' =>
    rw [sum_eq_single_of_mem V hv' (fun W hw hn => hh W hw hn)]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
  next hv' =>
    exact (sum_eq_zero (fun W hw => hh W hw (fun eq => hv' (eq ▸ hw)))).le

theorem at_principal (hs : s ∈ q.steps) (he : e ∈ s.principalSet) :
    ordinaryHits q {e} ≤ 1 := by
  have h := (q.selected _ hs).toAvailable
  rcases mem_union.mp he with h₁|h₁
  · exact (at_side hs s.on_left (h.sub h.right) h₁).trans (by split <;> omega)
  obtain ⟨V,hv,h₁⟩ := mem_offers.mp h₁
  exact (at_side hs s.on_right (h.sub (s.rest_sub (h.C_sub hv))) h₁).trans (by split <;> omega)

theorem hits_copies {ι : Type*} (q : Schedule R R.children) (A : Finset ι) (l : ι → Label n) :
    ordinaryHits q (copies A l) = ∑ i ∈ A, ordinaryHits q {l i} := by
  induction A using Finset.induction_on with
  | empty => simp [copies,ordinaryHits,crossings]
  | @insert i Y hi ih =>
    have eq : copies (insert i Y) l = {l i} + copies Y l := by
      simp [copies,hi]
    rw [eq,hits_add,ih,sum_insert hi]

theorem SideLinks.ordinary_bound (v : SideLinks R s) (hs : s ∈ q.steps) :
    ordinaryHits q v.kept ≤ (SiteWitnesses.ordinarySides q s).card := by
  have h := (q.selected _ hs).toAvailable
  rw [SideLinks.kept,hits_copies,show (SiteWitnesses.ordinarySides q s).card = ∑ _D ∈ SiteWitnesses.ordinarySides q s, (1:ℕ) by simp,SiteWitnesses.ordinarySides,sum_filter]
  refine sum_le_sum fun D hd => ?_
  obtain ⟨U,hu,V,hv,hadj,he⟩ := v.joins D hd
  have hh := at_side hs hu (h.sub (s.rest_sub (in_rest (side_iff.mp hd).2.1 hv))) he
  exact hh.trans (by
    split
    next ho => exact le_of_eq (ite_eq_left (show ∃ W ∈ D, W ∈ q.ordinary ∧
      ∃ V ∈ s.ends, R.graph.Adj V W from ⟨V,hv,ho,U,hu,hadj⟩)).symm
    exact Nat.zero_le _)

theorem Pattern.ordinary_bound (p : Pattern R s E M) (hs : s ∈ q.steps) :
    ordinaryHits q (E-M) + M.card ≤ 1 + (SiteWitnesses.ordinarySides q s).card := by
  have h := p.out.ordinary_bound hs
  have h' := at_principal hs p.member
  rcases p.cases_mark with he|he
  · rw [he,tsub_zero,p.retained,hits_add,Multiset.card_zero]
    omega
  have hj : E-M = p.out.kept := (congrArg₂ (· - ·) p.retained he).trans (add_tsub_cancel_right _ _)
  rw [hj,congrArg Multiset.card he,Multiset.card_singleton]
  omega

end Reservations.Bands.Region.Step
