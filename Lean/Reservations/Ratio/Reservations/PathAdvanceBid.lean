import Reservations.PathAdvanceAssembly
import Reservations.PathAdvanceConnection
import Reservations.PathAdvanceTerminalCuts
import Reservations.PathSoftStrategy
import Reservations.PathSoftResidual
import Reservations.PathSparseBridges

/-!
# §6. Choosing the response after all higher incidences are fixed

For every block try a replacement paying the positive charge beyond
the available covering deficiency. All successful changes and all
unchanged choices are assembled in one pass. The extra amount lowers
the signed gap by exactly its nominal value.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def softMargin (J) := max 0 (P.offset J - P.softGap A G J)

theorem softMargin_nn (J) : 0 ≤ P.softMargin A G J := le_max_left _ _

def requested (J : Finset (Piece n)) :=
  (if J ∈ q.cyclic ∧ q.active J then
    R.price*(Column.v:ℝ)*(P.localGap A G J - q.cutDeficit J)
  else 0) - R.price*(P.rebateAt J + P.softMargin A G J)

def request (J) := max 0 (P.requested A G J)

theorem request_nn (J) : 0 ≤ P.request A G J := le_max_left _ _

def shortfall (J) :=
  P.requested A G J - P.extraBid A G J (P.request A G J)

theorem shortfall_tree (no : ¬(J ∩ A.edits G).Nonempty)
    {H : Labels q.final.card} {l : Label q.final.card → Label n} (tree : q.OnTree H J l) :
    P.shortfall A G J ≤ P.requested A G J - P.treeSaving A G J (H,l) :=
  sub_le_sub le_rfl ((P.cash_ge A G no tree).trans (P.extraBid_cash A G J _))

theorem shortfall_paid (ok : P.accepts A G J (P.request A G J)) :
    P.shortfall A G J ≤ 0 := by
  rw [shortfall,extraBid,ite_eq_left ok]
  exact sub_nonpos.mpr ((le_max_right _ _).trans (le_max_right _ _))

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 5100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  (a : Played P W)

def bidAt (R) := ∑ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).extraBid (a.dirs R) (a.pairs.earlier R) J
    ((P.search R).request (a.dirs R) (a.pairs.earlier R) J)

theorem bidAt_nn (R) : 0 ≤ a.bidAt R :=
  sum_nonneg fun _ _ => (P.search R).extraBid_nn _ _ _ _

namespace Tracking
variable {a} (t : a.Tracking)

structure BidStrategy : Prop extends t.Strategy where
  paid : ∀ R, R.price * (∑ J ∈ (L.localPlan R).blocks.blocks,
    (P.search R).bestOffer (a.dirs R) (a.pairs.earlier R) J) +
    R.price*(Column.B:ℝ)*t.byEnds R + a.bidAt R ≤ t.net R

theorem BidStrategy.soft {t : a.Tracking} (h : t.BidStrategy) : t.SoftStrategy :=
  ⟨h.toStrategy,fun R => (le_add_of_nonneg_right (a.bidAt_nn R)).trans (h.paid R)⟩

theorem bidStrategy_for (P : PriceFamily L (L.quoted (paperChords L)))
    (W : Schedules.Realized L T) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ a : Played P W, ∃ t : a.Tracking, t.BidStrategy := by
  let i : Fin n := ⟨0,by omega⟩
  let : Nonempty (Label n) := ⟨s(i,i)⟩
  choose A hf hs ha hp using fun R => (P.search R).reserve hx (full R)
  choose ans h using fun R G => (P.search R).assemble_bids (A R) G
    ((P.search R).request (A R) G) hc hx (full R) (ha R)
  let F : Reply L := ⟨fun R G => (ans R G).kit,fun R G => (ans R G).final⟩
  obtain ⟨H,b,hb,hc',hr⟩ := PairRun.ranked F hc W
  let a : Played P W := ⟨H,b,F,A,hc',hb,hf⟩
  let z := fun R => ans R (b.earlier R)
  have paid (R) : (z R).keep ≤ (a.reply.kit R (a.pairs.earlier R)).1 := by
    change (z R).keep ≤ (z R).kit.1
    rw [(z R).split]
    exact le_self_add
  let t : a.Tracking := ⟨fun R => (z R).keep,paid⟩
  have eq (R) : t.pending R = copies (z R).edges (z R).index := by
    change (z R).kit.1 - (z R).keep = _
    rw [(z R).split,add_tsub_cancel_left]
  have ready : P.Ready W a t := by
    refine ⟨hr,?_⟩
    intro R
    exact ⟨(z R).edges,(z R).index,(z R).sub,(z R).acyclic,eq R,(z R).belongs,
      fun U hu => by rw [eq]; exact (z R).covered U hu,(z R).source,(z R).fromEdit,(z R).once⟩
  refine ⟨a,t,⟨⟨⟨⟨ready,?_⟩,hs,ha⟩,?_⟩,hp⟩,?_⟩
  · exact fun R => (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      ((P.search R).base_le_improved (a.dirs R) (a.pairs.earlier R) J)
      (d.positive R.level).le).trans (h R (b.earlier R)).1
  · intro R
    rw [postGain,mul_sum]
    exact (h R (b.earlier R)).1
  intro R
  rw [byEnds,eq R]
  exact (h R (b.earlier R)).2

theorem bidStrategy (L : d.Schedules hx) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (W : Schedules.Realized L T) :
    ∃ P : PriceFamily L (L.quoted (paperChords L)), (∀ R, (P.search R).Bound) ∧
      ∃ (a : Played P W) (t : a.Tracking), t.BidStrategy := by
  obtain ⟨P,hP⟩ := exists_bound (L.quoted (paperChords L)) full
  exact ⟨P,hP,bidStrategy_for P W hn hc full⟩

theorem bidStrategy_region (h : t.BidStrategy) (R : d.Region) :
    let C := a.dirs R
    let G := a.pairs.earlier R
    let g := C.regionBill G
    ζ*(R.price*g.unblocked - R.price*g.dPlus) + (Column.B:ℝ)*(R.price*t.events R) + a.bidAt R ≤
      t.net R + R.price*(P.search R).previous C G +
      ζ*(R.price*∑ U ∈ a.centers R, (cutSum x U - 2)) +
      R.price*∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).softGap C G J := by
  intro C G g
  have hs : C.edits G ⊆ (L.localPlan R).ordinary := a.centers_ordinary R
  have he : ((edited a R).card:ℝ) = ((C.edits G).card:ℝ) :=
    congrArg Nat.cast (a.center_count R).symm
  unfold events
  rw [he,a.centers_eq R]
  simp only [PriceRun.softGap,PriceRun.sparseGap,PriceRun.pendingGap,sub_add_cancel,PriceRun.reduced,RegionalDirections.editExcess,sum_sub_distrib,
    sum_add_distrib,← mul_sum,← Nat.cast_sum,(L.localPlan R).ord_count hs,
    (L.localPlan R).ord_sum hs,TestBill.unblocked,
    g,RegionalDirections.regionBill,TestBill.total,PriceRun.previous,
    RegionalDirections.preSaving,PriceRun.prior]
  dsimp only [C,G]
  linarith only [h.paid R]

theorem after_bids (h : t.BidStrategy) :
    t.signedGap + ∑ R, a.bidAt R ≤ ζ*a.editCost + a.afterSoft := by
  have hs := sum_le_sum (s := univ) fun R _ => t.bidStrategy_region h R
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at hs
  rw [signedGap,a.plan.unblocked_eq,sub_add_eq_add_sub]
  exact sub_le_iff_le_add'.mpr (by rw [← add_assoc,editCost]; simp only [sum_sub_distrib]; exact hs)

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.bidStrategy
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.after_bids
