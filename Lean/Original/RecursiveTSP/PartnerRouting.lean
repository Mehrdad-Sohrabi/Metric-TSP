import RecursiveTSP.PartnerCover
import RecursiveTSP.Classification
import RecursiveTSP.TerminalLabels
import RecursiveTSP.RoutingReduction

/-!
# Combining the terminal groups with the geometric partner tests

All constructions are for root-free shores. This file transfers them to the
actual cut packing, including the case when both orientations of a cut have
positive price. The top receives no clean discount.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price Retention Exterior CleanLabels
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
    {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {S : Shore n} {T R : Labels n}

namespace Classification
variable (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)

def Deferred (S : Shore n) : Prop :=
  ∃ h, (S = (links h).U ∨ S = (links h).V) ∧
    μ.expect (TerminalReference.charge links laws hx S (cutEdges S)) ≤ beta * 0.115 * 0.03

def Paid (S : Shore n) : Prop :=
  (∃ P, Terminal d r links S P) ∨ Deferred links laws hx S

def Remaining (S : Shore n) : Prop :=
  Small x r S ∧ ¬ Paid d links laws hx S

end Classification
open Classification

structure TerminalRouting (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) where
  markedPair : Labels n → ShorePair n
  retainedPair : Sym2 (Fin n) → Labels n → ShorePair n
  localMarked : ∀ h ∈ B.family, ∃ z, TerminalEstimate z ∧
    μ.expect (markedPair h).peak ≤ beta*0.115*z
  localUnmarked : ∀ e ∈ edgeFinset n \ B.marked, ∀ R, ν.prob R ≠ 0 → e ∈ R →
    ∃ z, UnmarkedEstimate z ∧ μ.expect (retainedPair e R).peak ≤ beta*0.115*z
  terminalBill : ∀ T, μ.prob T ≠ 0 → ∀ S, Small x r S → Paid d links laws hx S →
    TerminalReference.charge links laws hx S (cutEdges S) T ≤
      (∑ h ∈ B.family, (markedPair h).bill h T S) +
      (∑ e ∈ edgeFinset n \ B.marked,
        ν.expect fun R => if e ∈ R then (retainedPair e R).bill {e} T S else 0) +
      directResidual B S

structure PartnerRouting (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) where
  witnesses : ∀ S, Remaining d links laws hx S → Witnesses x r S
  tests : ∀ _R : Labels n, ∀ e, PartnerTests B r μ e
  cover : ∀ R, ν.prob R ≠ 0 → ∀ T, μ.prob T ≠ 0 → ∀ S,
    ∀ hs : Remaining d links laws hx S, Odd (cutEdges S ∩ T).card → (witnesses S hs).retain R →
    Nonempty (PartnerCover (tests R) hx S R T (cleanDiscount links laws hx T))

variable {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
    {laws : ∀ h, BoundaryLaw μ (links h).data} {hx : x ∈ subtourLP n}
    {ν : TreeDist n (referencePoint r x)}

theorem ShorePair.bill_compl (g : ShorePair n) (h T : Labels n) (S : Shore n) :
    g.bill h T Sᶜ = g.bill h T S := by
  simp only [ShorePair.bill, cutEdges_compl,compl_compl,or_comm]

theorem directResidual_compl (B : Bundles c x) (S : Shore n) :
    directResidual B Sᶜ = directResidual B S := by simp [directResidual,cutEdges_compl]

theorem CleanLabels.top_zero (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) (T : Labels n) :
    cutSum (cleanDiscount links laws hx T) (top r) = 0 := by
  refine sum_eq_zero fun e he => ?_
  have hn : e ∉ B.marked := by
    intro hm
    obtain ⟨h,hh,heh⟩ := mem_biUnion.mp hm
    let j : ↥B.family := ⟨h,hh⟩
    have hj : e ∈ betweenEdges (links j).A (links j).B := (links j).label ▸ heh
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hj).2
    have hs := sub_top.mpr (links j).avoid
    have h1 := hs (mem_union_left _ ((links j).left.inside hu))
    have h2 := hs (mem_union_right _ ((links j).right.inside hv))
    exact (mem_cutEdges_pair.mp he).elim (fun h => h.2 h2) (fun h => h.2 h1)
  simp [cleanDiscount,Acceptance.discount,failedDiscount,hn]

namespace PartnerRouting
variable (q : PartnerRouting d links laws hx ν)

open Classical in
def kind (S : Shore n) : RouteKind x r S :=
  if hs : Remaining d links laws hx S then .direct (q.witnesses S hs)
  else if hs : Remaining d links laws hx Sᶜ then .reverse (q.witnesses Sᶜ hs)
  else .terminal

def event (i : Fin 5) (R : Labels n) (e : Sym2 (Fin n)) := (q.tests R e).event hx i

theorem rootfree {S : Shore n} (hR : ν.prob R ≠ 0) (hT : μ.prob T ≠ 0)
    (hs : Remaining d links laws hx S) (ho : Odd (cutEdges S ∩ T).card)
    (hk : (q.witnesses S hs).retain R) :
    cutSum (cleanDiscount links laws hx T) S ≤
      ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then eventCost q.event R e T else 0 := by
  obtain ⟨w⟩ := q.cover R hR T hT S hs ho hk
  exact w.bound (fun e => le_trans (sub_le_self _ (CleanLabels.nonnegative links laws hx T e).1)
    ((acceptance links laws hx).discount_le hx T e)) ho q.event (fun _ _ => rfl)

theorem witnessBill (hR : ν.prob R ≠ 0) (hT : μ.prob T ≠ 0)
    (ho : Odd (cutEdges S ∩ T).card) (ht : (q.kind S).isTest) (hk : (q.kind S).keep R) :
    cutSum (cleanDiscount links laws hx T) S ≤
      ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then eventCost q.event R e T else 0 := by
  classical
  by_cases hs : Remaining d links laws hx S
  · exact q.rootfree hR hT hs ho (by simpa [kind,hs,RouteKind.keep] using hk)
  by_cases hc : Remaining d links laws hx Sᶜ
  · have hk' : (q.witnesses Sᶜ hc).retain R := by
      simpa [kind,hs,hc,RouteKind.keep] using hk
    simpa [cutSum_compl,cutEdges_compl] using q.rootfree hR hT hc
      (by rwa [cutEdges_compl]) hk'
  simp [kind,hs,hc,RouteKind.isTest] at ht

/-- Combine the two types of charges and orient every relevant cut. -/
def combine (g : TerminalRouting d links laws hx ν) (hμ : IsMaxEntropyLimit μ)
    (h₀ : c r.edge = 0) (p : Labels n → Shore n → ℝ)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) :
    CleanRouting B links laws hx ν p where
  kind := q.kind
  event := q.event
  event_nn i R e T := (q.tests R e).event_nn hx i T
  markedPair := g.markedPair
  retainedPair := g.retainedPair
  localMarked := g.localMarked
  localUnmarked := g.localUnmarked
  localRate R _ e _ _ i := (q.tests R e).localRate hx hμ i
  witnessBill := by
    intro R hR T hT S hS
    exact q.witnessBill hR hT (odd_cutEdges_inter_of_odd_inter_oddVerts
      (μ.support_spanningTree T hT).1 ((hp T hT).odd S hS))
  terminalBill := by
    classical
    intro T hT S hS hs hk
    have htree := μ.support_spanningTree T hT
    have ho := odd_cutEdges_inter_of_odd_inter_oddVerts htree.1 ((hp T hT).odd S hS)
    have hnot : ¬ Remaining d links laws hx S ∧ ¬ Remaining d links laws hx Sᶜ := by
      constructor
      · intro h
        simp [kind,h,RouteKind.isTest] at hk
      intro h
      by_cases h' : Remaining d links laws hx S <;> simp [kind,h,h',RouteKind.isTest] at hk
    obtain ⟨D,hd,hn,ha⟩ := orient (hp T hT) h₀ (even_card_oddVerts T htree.1) hS
    have he : cutEdges D = cutEdges S := hd.elim (fun h => by rw [h])
      (fun h => by rw [h,cutEdges_compl])
    by_cases htop : D = top r
    · have hz := top_zero links laws hx T
      rw [← htop,cutSum,he] at hz
      rw [cutSum,hz]
      exact add_nonneg (add_nonneg
        (sum_nonneg fun h _ => (g.markedPair h).bill_nn _ _ _)
        (sum_nonneg fun e _ => sum_nonneg fun R _ => mul_nonneg (ν.prob_nonneg R)
          (ite_nonneg ((g.retainedPair e R).bill_nn _ _ _) le_rfl)))
        (sum_nonneg fun e _ =>
          ite_nonneg (mul_nonneg (by norm_num [residualRate,beta]) (hx.1 e)) le_rfl)
    have hsmall : Small x r D :=
      ⟨hn,ha,htop,by rw [cutSum,he]; exact hs⟩
    have hpaid : Paid d links laws hx D := by
      by_contra hp'
      have h : Remaining d links laws hx D := ⟨hsmall,hp'⟩
      exact hd.elim (fun h' => hnot.1 (h' ▸ h)) (fun h' => hnot.2 (h' ▸ h))
    have hcharge := g.terminalBill T hT D hsmall hpaid
    have hodd : Odd (T ∩ cutEdges D).card := by rwa [he,inter_comm]
    rw [TerminalReference.charge,ite_eq_left hodd,he] at hcharge
    rcases hd with h | h
    · rw [h] at hcharge
      exact hcharge
    simp only [h,ShorePair.bill_compl,directResidual_compl] at hcharge
    exact hcharge

end PartnerRouting
end RecursiveTSP
