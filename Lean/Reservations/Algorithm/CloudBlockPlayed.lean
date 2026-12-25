import CloudBlockStream
import CloudBlockSchedule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Execute the opening and the final reservation program on the same
history, in order. Only correctness on actual city lists is required. -/
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Paper.Cable
open Reservations.Route Bands Region.Schedule Schedules Grid Grid.PriceFamily Paths.Global
set_option maxHeartbeats 5700000
set_option maxRecDepth 12000

variable {α : Type} (first last : α → Rows → Slip)

def serve (t : α) (es : Rows) : Slip :=
  let a := first t es
  a.join (last t (es ++ a.1))

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} (task : d.Region → α)
    {T : Labels n} (W : Realized L T)
    (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions)

def Opens (L : d.Schedules hx) (task : d.Region → α) : Prop :=
  ∀ R G es, ∃ (K : Kit n) (D : Edges n), MarkedOpening (L.localPlan R) G K D ∧
    Region.Step.RankData (L.localPlan R) (L.localPlan R) K.1 D ∧
    Charge c c x K + L.markBalance R D ≤ ∑ s ∈ (L.localPlan R).steps, L.stepAllowance R s ∧
    (Copies G es → Codes K (first (task R) es))

def Bids (task : d.Region → α) (P : PriceFamily L (L.quoted (paperChords L)))
    (A : P.Directions) : Prop :=
  ∀ R G es, ∃ a : (P.search R).Answer (A R) G,
    (∑ J ∈ (L.localPlan R).blocks.blocks, R.price*(P.search R).improved (A R) G J) ≤ a.gain ∧
    R.price*(∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).bestOffer (A R) G J) +
      R.price*(Column.B:ℝ)*(A R).endCharge G (copies a.edges a.index) +
      (∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).extraBid (A R) G J
        ((P.search R).request (A R) G J)) ≤ a.gain ∧
    (Copies G es → Codes a.kit (last (task R) es))

theorem delivered (h₁ : Opens first L task) (h₂ : Bids last task P A)
    (hf : P.admissible A) (hs : ∀ R, (A R).Saturated)
    (ha : ∀ R, (A R).AllShares) (hp : ∀ R, (A R).Parallel)
    (rs : List d.Region) (nd : rs.Nodup) (eq : rs.toFinset = univ)
    (sorted : rs.Pairwise (fun R S => R.level ≤ S.level))
    {free : Rows} (zero : Copies (freeKit c).1 free) :
    ∃ (a : Played P W) (t : a.Tracking), t.BidStrategy ∧
      Codes (a.pairs.actualKit a.reply)
        ((stream (serve first last) (rs.reverse.map task)).join (free,[])) := by
  unfold Opens at h₁
  unfold Bids at h₂
  choose K D hm hr hcost hfirst using h₁
  choose ans hg hb hlast using h₂
  let tail := fun R es => es ++ (first (task R) es).1
  let fn := fun R G es => Dispatch.mk G (K R G es)
    (ans R (G + (K R G es).1) (tail R es)).kit
  have ok : ∀ R G es, (L.localPlan R).Routed G (fn R G es).opening (fn R G es).forest :=
    fun R G es => ⟨(hm R G es).opened,(ans R _ _).final⟩
  have out : ∀ R G es, Copies G es → Codes (fn R G es).packet (serve first last (task R) es) := by
    intro R G es he
    have hw := hfirst R G es he
    exact hw.join (hlast R _ _ (he.append hw.edges))
  obtain ⟨H,E,tr,odd,wire⟩ := stream_sound (serve first last) L task fn ok (fun _ _ _ => rfl)
    out rs nd sorted
  rw [eq] at tr odd wire
  let F : Reply L := ⟨fun R G => (ans R G (tail R (E R))).kit,fun R G => (ans R G _).final⟩
  let b : PairRun L H := ⟨fun R => K R (H R) (E R),fun R => D R (H R) (E R),
    fun R => hm R (H R) (E R)⟩
  have bound : b.Bound W := by
    rw [PairRun.Bound,← pair_total W,PairRun.paid,PairRun.count,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun R _ => ?_
    dsimp only [b]
    rw [add_sub_assoc,← mul_assoc]
    exact hcost R (H R) (E R)
  let a : Played P W := ⟨H,b,F,A,⟨fun R => tr R (mem_univ _),odd⟩,bound,hf⟩
  let z := fun R => ans R (b.earlier R) (tail R (E R))
  have paid (R) : (z R).keep ≤ (a.reply.kit R (a.pairs.earlier R)).1 := by
    change (z R).keep ≤ (z R).kit.1
    rw [(z R).split]
    exact le_self_add
  let t : a.Tracking := ⟨fun R => (z R).keep,paid⟩
  have split (R) : t.pending R = copies (z R).edges (z R).index := by
    change (z R).kit.1 - (z R).keep = _
    rw [(z R).split,add_tsub_cancel_left]
  have ready : P.Ready W a t := by
    refine ⟨fun R => hr R (H R) (E R),?_⟩
    intro R
    exact ⟨(z R).edges,(z R).index,(z R).sub,(z R).acyclic,split R,(z R).belongs,
      fun U hu => by rw [split]; exact (z R).covered U hu,(z R).source,(z R).fromEdit,(z R).once⟩
  have freeWire : Codes (freeKit c) (free,[]) := ⟨zero,.nil⟩
  refine ⟨a,t,⟨⟨⟨⟨⟨ready,?_⟩,hs,ha⟩,?_⟩,hp⟩,?_⟩,wire.join freeWire⟩
  · exact fun R => (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      ((P.search R).base_le_improved (a.dirs R) (a.pairs.earlier R) J)
      (d.positive R.level).le).trans (hg R (b.earlier R) (tail R (E R)))
  · intro R
    rw [Played.postGain,mul_sum]
    exact hg R (b.earlier R) (tail R (E R))
  intro R
  rw [Played.Tracking.byEnds,split R]
  exact hb R (b.earlier R) (tail R (E R))

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.delivered
