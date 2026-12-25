import Reservations.PairPurchases

/-!
# Local mass at an active price
The two excesses, optimality for one unordered pair, and the distinct
nonprincipal purchases imply all six cases of the low mass estimate.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

set_option maxHeartbeats 1200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i : Fin P.m} {e : Label n}
  {D E : Finset (Piece n)} {A B : Piece n} {t : ℝ} {T : Labels n}

def cap (i : Fin P.m) (A : Piece n) := 1 + (P.trial i).z + (cutSum x A - 2)
def sent (t : ℝ) (i : Fin P.m) (A : Piece n) := ∑ e ∈ P.bills t i A, x e

theorem uv (i : Fin P.m) :
    betweenEdges (P.U i) (P.V i) = cutEdges (P.U i) ∩ cutEdges (P.V i) :=
  (P.avail i).between_eq

theorem mate_mass (i : Fin P.m) :
    (∑ e ∈ betweenEdges (P.U i) (P.V i), x e) = (P.trial i).x :=
  sum_betweenEdges x (Region.Step.disjoint_uv (P.avail i))

theorem nonnegative (i : Fin P.m) :
    0 ≤ (P.trial i).z ∧ 0 ≤ (P.trial i).x ∧ 0 ≤ (P.trial i).b ∧ (P.trial i).b ≤ 1/2 := by
  have h := (P.selected i).eligible
  refine ⟨Incidence.paperPolicy.nonneg.trans ((Incidence.paperPolicy.threshold_min _).trans h.2.2),
    (P.step i).z_nonneg hx |>.trans_eq (P.mate_mass i),?_,h.2.1.trans ?_⟩
  · have hs := (P.avail i).forbidden_sub
    have hpos := sum_nonneg (s := (P.step i).forbidden \ betweenEdges (P.U i) (P.V i))
      (f := x) (fun e _ => hx.1 e)
    have hu : betweenEdges (P.U i) (P.C i) ⊆ cutEdges (P.U i) := by
      intro e he
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
      exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp (P.avail i).leftC.symm hv⟩)
    have heq : betweenEdges (P.U i) (P.V i) ⊆ (P.step i).forbidden := hs
    rw [sum_sdiff_eq_sub heq,P.mate_mass] at hpos
    change 0 ≤ (∑ e ∈ cutEdges (P.U i) \ betweenEdges (P.U i) (P.C i), x e) -
      (P.trial i).x at hpos
    rw [sum_sdiff_eq_sub hu,sum_betweenEdges x (show Disjoint (P.U i) (P.C i) from (P.primary i).left)] at hpos
    change 0 ≤ Incidence.outsideMass x (P.U i) (P.V i) (P.C i)
    change 0 ≤ cutSum x (P.U i) - pairSum x (P.U i) (P.C i) -
      pairSum x (P.U i) (P.V i) at hpos
    unfold Incidence.outsideMass
    linarith only [hpos]
  · norm_num [Incidence.paperPolicy,Column.theta]

theorem cap_min (ha : A ∈ (P.step i).ends) : 1 ≤ P.cap i A := by
  have h := (P.site i).child_excess hx ((P.avail i).sub (Region.Step.ends_sub (P.avail i) ha))
  unfold cap
  linarith only [h,(P.nonnegative i).1]

theorem sent_bound (t : ℝ) (ha : A ∈ (P.step i).ends) :
    P.sent t i A ≤ P.cap i A + (P.trial i).b := by
  have h : betweenEdges (P.U i) (P.V i) ⊆ cutEdges A := by
    rw [P.uv]
    rw [Region.Step.ends,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have hm := mass_sub hx (show P.bills t i A ⊆
    cutEdges A \ betweenEdges (P.U i) (P.V i) from inter_subset_right)
  rw [sum_sdiff_eq_sub h,P.mate_mass] at hm
  change P.sent t i A ≤ cutSum x A - (P.trial i).x at hm
  unfold cap Incidence.Trial.z
  linarith only [hm]

theorem cap_principal (i : Fin P.m) :
    (∑ e ∈ betweenEdges (P.U i) (P.C i), x e) ≤ P.cap i (P.U i) ∧
    (∑ e ∈ betweenEdges (P.V i) (P.C i), x e) ≤ P.cap i (P.V i) :=
  (P.primary i).cap (P.avail i).touchU (P.avail i).touchV

theorem bill_cost (he : e ∈ P.bills t i A) : c e < t :=
  (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2

theorem bill_stage (he : e ∈ P.bills t i A) : P.stage e = i.val+1 :=
  (mem_filter.mp (mem_inter.mp he).1).2

theorem sent_none (h : ∀ e ∈ P.bills t i A, False) : P.sent t i A = 0 :=
  sum_eq_zero fun e he => (h e he).elim

variable {P} (Q : Realized P T)

namespace Realized

theorem total_low (i : Fin P.m) (t : ℝ) :
    (∑ e ∈ P.billing t i, x e) ≤
    (if c (Q.plan.a i) < t then (P.trial i).x else 0) +
      (P.sent t i (P.U i) + P.sent t i (P.V i)) := by
  let M := P.billing t i ∩ betweenEdges (P.U i) (P.V i)
  have cover : P.billing t i ⊆ M ∪ (P.bills t i (P.U i) ∪ P.bills t i (P.V i)) := by
    intro e he
    by_cases hm : e ∈ betweenEdges (P.U i) (P.V i)
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨he,hm⟩))
    refine mem_union.mpr (.inr (mem_union.mpr ?_))
    exact (mem_union.mp (P.stage_spec (mem_filter.mp he).2).1.2).imp
      (fun h => mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨h,hm⟩⟩)
      (fun h => mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨h,hm⟩⟩)
  refine (mass_sub hx cover).trans ((union_mass hx _ _).trans (add_le_add ?_ (union_mass hx _ _)))
  split
  · exact (mass_sub hx (show M ⊆ betweenEdges (P.U i) (P.V i) from inter_subset_right)).trans_eq
      (P.mate_mass i)
  · rename_i h
    refine le_of_eq (sum_eq_zero fun e he => ?_)
    obtain ⟨hl,hm⟩ := mem_inter.mp he
    exact (h (((Q.mate i).2.2 e hm).trans_lt (mem_filter.mp (mem_filter.mp hl).1).2)).elim

theorem no_secondary (hT : Greedy P.priorityKey T)
    (hm : (P.extras T t i).card = 0) :
    P.sent t i (P.U i) + P.sent t i (P.V i) ≤
      (if c (Q.plan.alt i) < t then P.cap i (P.U i) else 0) +
      (if c (Q.plan.b i) < t then P.cap i (P.V i) else 0) := by
  have hu := primary_only hT hm (show P.U i ∈ (P.step i).ends from mem_insert_self _ _)
  have hv := primary_only hT hm (show P.V i ∈ (P.step i).ends from
    mem_insert_of_mem (mem_singleton_self _))
  apply add_le_add
  · split
    · exact (mass_sub hx hu).trans (P.cap_principal i).1
    · rename_i h
      exact le_of_eq (P.sent_none fun e he => h (((Q.repair i).2.2 _ (hu he)).trans_lt (P.bill_cost he)))
  · split
    · exact (mass_sub hx hv).trans (P.cap_principal i).2
    · rename_i h
      exact le_of_eq (P.sent_none fun e he => h (((Q.second i).2.2 _ (hv he)).trans_lt (P.bill_cost he)))

/-- With at most one secondary purchase and no low W-to-principal edge,
either the secondary component touches both ends or U sends only to the
principal one. A high alternative removes the last possible overcharge. -/
theorem one_secondary (hT : Greedy P.priorityKey T)
    (hm : (P.extras T t i).card ≤ 1) (hb : t ≤ c (Q.plan.b i)) :
    P.sent t i (P.U i) + P.sent t i (P.V i) ≤
      P.cap i (P.U i) + P.cap i (P.V i) +
      (if c (Q.plan.alt i) < t then (P.trial i).b else 0) := by
  have hu : P.U i ∈ (P.step i).ends := mem_insert_self _ _
  have hv : P.V i ∈ (P.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have hu' := P.sent_bound t hu
  have hv' := P.sent_bound t hv
  have hbu := (P.nonnegative i).2.2.2.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (P.cap_min hu))
  have hbv := (P.nonnegative i).2.2.2.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (P.cap_min hv))
  have hn := (P.nonnegative i).2.2.1
  by_cases ne : (P.bills t i (P.V i)).Nonempty
  · obtain ⟨e,he⟩ := ne
    have nh (f) (hf : f ∈ P.bills t i (P.V i)) (h : f ∈ betweenEdges (P.V i) (P.C i)) :
        False := ((Q.second i).2.2 f h).not_gt ((P.bill_cost hf).trans_le hb)
    obtain ⟨D,k,hD⟩ := P.locate hv he
    have hd : D ≠ (P.step i).C := by
      rintro rfl
      exact nh e he hD
    have hsub (A) (ha : A ∈ (P.step i).ends) (f) (hf : f ∈ P.bills t i A) :=
      k.only hT hd (mem_inter.mp he).1 (k.crosses hv hD) hm ha hf
    have hvD : P.bills t i (P.V i) ⊆ betweenEdges (P.V i) (D.biUnion id) :=
      fun f hf => (hsub _ hv f hf).resolve_left (nh f hf)
    by_cases hh : ∃ f ∈ P.bills t i (P.U i), f ∈ betweenEdges (P.U i) (D.biUnion id)
    · obtain ⟨f,hf,hfD⟩ := hh
      have hcap := k.cap (k.touch (P.bill_stage hf) hu hfD) (k.touch (P.bill_stage he) hv hD)
      have hv'' : P.sent t i (P.V i) ≤ P.cap i (P.V i) := (mass_sub hx hvD).trans hcap.2
      split
      · linarith only [hv'',hu']
      · rename_i h
        have huD : P.bills t i (P.U i) ⊆ betweenEdges (P.U i) (D.biUnion id) :=
          fun g hg => (hsub _ hu g hg).resolve_left fun h' =>
            h (((Q.repair i).2.2 _ h').trans_lt (P.bill_cost hg))
        have hu'' : P.sent t i (P.U i) ≤ P.cap i (P.U i) := (mass_sub hx huD).trans hcap.1
        linarith only [hu'',hv'']
    · have hp : P.bills t i (P.U i) ⊆ betweenEdges (P.U i) (P.C i) :=
        fun g hg => (hsub _ hu g hg).resolve_right fun h' => hh ⟨g,hg,h'⟩
      split
      · have hu'' : P.sent t i (P.U i) ≤ P.cap i (P.U i) :=
          (mass_sub hx hp).trans (P.cap_principal i).1
        linarith only [hu'',hv']
      · rename_i h
        have heq : P.sent t i (P.U i) = 0 :=
          P.sent_none fun g hg => h (((Q.repair i).2.2 _ (hp hg)).trans_lt (P.bill_cost hg))
        linarith only [heq,hv',hbu]
  · have heq : P.sent t i (P.V i) = 0 := P.sent_none fun e he => ne ⟨e,he⟩
    split <;> linarith only [heq,hu',hbv,hn]

end Realized
end Reservations.Bands.Schedules
