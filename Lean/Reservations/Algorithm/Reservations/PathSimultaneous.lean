import Reservations.PathDecisionJoin
import Reservations.PathDecisionExists
import Reservations.PathTrackingLedger

/-!
# Sections 6.3 and 6.4, simultaneous reservations on the actual trees

Block choices are made in response to the earlier multiset. The propagation
starts with the ranked pair openings, so each test sees exactly the edges
that are present when its cut is measured. Charges are in original units.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} (W : Schedules.Realized L T)
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  (P : PriceFamily L (L.quoted chords))

structure Ready (a : Played P W) (t : a.Tracking) : Prop where
  rank : a.pairs.Ranked
  unmarked : ∀ R, Nonempty (t.Skeleton R)

variable (A : P.Directions) (hp : P.admissible A)
  (w : d.Region → Edges n → Finset (Piece n) → ℝ)

include hp in
theorem simultaneous (hn : 3 ≤ n) (hc : IsMetric c)
    (choice : ∀ R G J, J ∈ (L.localPlan R).blocks.blocks →
      ∃ D : (P.search R).Decision (A R) G J, w R G J ≤ (P.search R).credit J D.kit) :
    ∃ a : Played P W, ∃ t : a.Tracking, a.dirs = A ∧ P.Ready W a t ∧
      ∀ R, (∑ J ∈ (L.localPlan R).blocks.blocks, w R (a.pairs.earlier R) J) ≤ t.net R := by
  let i : Fin n := ⟨0,by omega⟩
  letI : Nonempty (Label n) := ⟨s(i,i)⟩
  choose ans h using fun R G => (P.search R).assemble (A R) G (w R G) (choice R G)
  let F : Reply L := ⟨fun R G => (ans R G).kit,fun R G => (ans R G).final⟩
  obtain ⟨H,b,hb,hc',hr⟩ := PairRun.ranked F hc W
  let a : Played P W := ⟨H,b,F,A,hc',hb,hp⟩
  let z := fun R => ans R (b.earlier R)
  have paid (R) : (z R).keep ≤ (a.reply.kit R (a.pairs.earlier R)).1 := by
    change (z R).keep ≤ (z R).kit.1
    rw [(z R).split]
    exact le_self_add
  let t : a.Tracking := ⟨fun R => (z R).keep,paid⟩
  refine ⟨a,t,rfl,⟨hr,?_⟩,fun R => h R (b.earlier R)⟩
  intro R
  have eq : t.pending R = copies (z R).edges (z R).index := by
    change (z R).kit.1 - (z R).keep = _
    rw [(z R).split,add_tsub_cancel_left]
  exact ⟨(z R).edges,(z R).index,(z R).sub,(z R).acyclic,eq,(z R).belongs,
    fun U hu => by rw [eq]; exact (z R).covered U hu,(z R).source,(z R).fromEdit,(z R).once⟩

def floorAt (R : d.Region) (G : Edges n) (J : Finset (Piece n)) :=
  R.price * (P.search R).allowance (A R) G J

include hp in
theorem simultaneous_floor (hn : 3 ≤ n) (hc : IsMetric c) :
    ∃ a : Played P W, ∃ t : a.Tracking, a.dirs = A ∧ P.Ready W a t ∧
      ∀ R, (∑ J ∈ (L.localPlan R).blocks.blocks,
        P.floorAt A R (a.pairs.earlier R) J) ≤ t.net R :=
  P.simultaneous W A hp (P.floorAt A) hn hc
    (fun R G _ hj => (P.search R).propose (A R) G hx hj)

theorem ready (hn : 3 ≤ n) (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) :
    ∃ a : Played P W, ∃ t : a.Tracking, P.Ready W a t ∧
      ∀ R, (∑ J ∈ (L.localPlan R).blocks.blocks,
        P.floorAt a.dirs R (a.pairs.earlier R) J) ≤ t.net R := by
  obtain ⟨A,hp⟩ := P.exists_assignment full
  obtain ⟨a,t,rfl,h⟩ := P.simultaneous_floor W A hp hn hc
  exact ⟨a,t,h⟩

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.ready
