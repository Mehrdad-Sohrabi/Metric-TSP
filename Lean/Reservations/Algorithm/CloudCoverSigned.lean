import CloudCoverPrinted
import CloudCoverGuarantee
import Reservations.LinkOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pricing the returned packets at a retention threshold. This
extracts the geometric signed system of these packets. It makes no
choice of a binary projection or a tour. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Laminar Multi Wall Purchase Purchase.Offer Purchase.Offer.Diagram
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 9300

variable {n m : ℕ} {c x : Vec n} {least : Fin m → Edge n} {budget : ℝ} {out : Display}

theorem PrintedCover.signed (h : PrintedCover c least budget out)
    (hmin : ∑ i, c (least i) ≤ mu) {bound : ℝ} (le : budget ≤ bound) :
    Nonempty (SignedCoverInput c bound) := by
  obtain ⟨D,all,ok,lam,est,size,_,delivery⟩ := h
  obtain ⟨xs,a,y,hy,hd,take,M,_,_,_,_,hl,m,span,paid⟩ := delivery
  refine D.buyFirst ok lam (by simpa using size) all hy hd M m span ?_ (paid.trans le) est
  change ∑ i, c (M.least i) ≤ mu
  rw [hl]
  exact hmin

variable {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}
  {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}

def packetBound (a : Grid.CommonLinks L K₀) (tab : Retention.Table) (z : ℝ) :=
  ceiling a tab z + (2-3*p)*(∑ i, c (a.least i))

def linkPrice (a : Grid.CommonLinks L K₀) (tab : Retention.Table) (z : ℝ) :=
  Retention.term (Retention.net a.ledger.F (Grid.mergeGap c x K₀ B.u) a.ledger.fix tab.value) z

theorem packetBound_le (norm : lpCost c x = 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    packetBound a tab z ≤ linkPrice a tab z := by
  have he : p = (Column.p:ℝ) := by norm_num [p,Column.p]
  have hb : (2-3*p) = (Column.b:ℝ) := by simp [Column.b,he]
  unfold packetBound linkPrice
  rw [hb,Retention.term_eq hz a.ledger.F (Grid.mergeGap c x K₀ B.u) a.ledger.fix
    (tab.value z) 0 0 0 0 0 tab.value (by ring)]
  apply Completion.assemble (a.ledger.common norm)
  simp only [ceiling,add_zero,sub_zero,mul_zero,le_refl]

theorem PrintedCover.at_price (h : PrintedCover c a.least (packetBound a tab z) out)
    (hc : IsMetric c) (norm : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Nonempty (SignedCoverInput c (linkPrice a tab z)) :=
  h.signed (a.ledger.upper hc norm ht) (packetBound_le norm hz)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.PrintedCover.at_price
