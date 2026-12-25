import RecursiveTSP.OddCounts
import RecursiveTSP.PartnerSlots

/-!
# Charging a marked part at its paying partner

The zero event and the three upper tails select a single slot for
the entire marked part. A nonfarthest partner has the tighter mass
bound from (27), allowing the reversed test to use the smaller budget.
-/
noncomputable section
namespace RecursiveTSP.Retention.ActivePart
open TSPGap Finset Exterior Geometry CleanLabels
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R T J : Labels n}
    {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {links : ∀ h : ↥B.family, Link x r h.val}
    {p : Pairing x r R} (a : ActivePart links p)

theorem reverse_budget (hx : x ∈ subtourLP n) (hf : ¬ p.farthest) :
    (∑ e ∈ betweenEdges p.S (a.U \ p.S), x e) - 1 + (cutSum x a.U-2)/2 ≤
      (0.003+3*0.00025)/2 := by
  let l := links a.h
  have hd : Disjoint a.U a.V ∧ cutSum x a.U ≤ 2.003 ∧ p.g ∈ betweenEdges a.U a.V := by
    rcases a.orient with ⟨_,hu,hv⟩ | ⟨_,hu,hv⟩
    · rw [hu,hv]
      exact ⟨l.sep,l.left.bound l.marked,l.extremal_bundle a.edge⟩
    rw [hu,hv,LaminarTree.between_swap]
    exact ⟨l.sep.symm,l.right.bound l.marked.flip,l.extremal_bundle a.edge⟩
  have hsub := (p.correspondence a.middle a.sub.1 hd.1 a.fullU a.fullV hd.2.2).1
  have h := (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)).trans
    (p.nearer_mass a.middle hf hx)
  linarith only [h,hd.2.1]

theorem covered (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (hT : μ.prob T ≠ 0) (ho : Odd (cutEdges p.S ∩ T).card) (hj : J ⊆ a.h.val) :
    CoveredPart links laws hx p T J := by
  classical
  let l := links a.h
  constructor
  · refine (sum_le_sum_of_subset_of_nonneg
      (inter_subset_left.trans (hj.trans l.extremal_bundle)) (fun e _ _ => hx.1 e)).trans ?_
    rw [sum_betweenEdges x l.sep]
    exact extremal_mass_upper hx l.marked l.left l.right
  intro e he hz
  rw [TerminalReference.clean_label links laws hx a.h T (hj he)] at hz ⊢
  have hn : l.cleanChance (laws a.h) hx T ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨hc,ha⟩ := l.cleanChance_ne (laws a.h) hx hn
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num [beta]) (hx.1 e))
  apply (l.cleanChance_bounds (laws a.h) hx T).2.trans
  rcases p.odd_counts a.middle l (laws a.h) hx hT ha hc a.small a.orient a.sub a.mass
      a.fullU a.fullV a.edge ho with ⟨hz',hnot⟩ | ⟨ht,hm,hne⟩
  · rw [Pairing.slotEvent,show p.slot T = (p.g,1) by simp [Pairing.slot,hz']]
    change _ ≤ (actualTests links laws hx R p.flip.f).event hx 1 T
    rw [zero_fires links laws hx p.flip (a.zero.resolve_right hnot) hz']
    exact (((laws a.h).plan hx).chance_bounds hx T).2
  exact p.slot_tail laws hx a.middle a.h a.edge (a.orient.imp (fun h => h.2.1) (fun h => h.2.1))
    a.sub a.budget (a.reverse_budget hx) hne ht hm

end RecursiveTSP.Retention.ActivePart
