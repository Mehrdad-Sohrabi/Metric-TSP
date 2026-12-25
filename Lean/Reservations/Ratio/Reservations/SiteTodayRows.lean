import Reservations.SiteTodayTrigger
import Reservations.SiteTodayReserve
import Reservations.AnchoredSpokes
/-!
# A physical row for every scheduled exchange (§11)

The good contact stays fixed even if earlier exchanges change the
far branch. Its whole shore is tested. The omitted edge is chosen
from actual low links between the shore and the rest of this piece.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Board
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence.Plan.Interleaved
set_option maxHeartbeats 3300000
set_option maxRecDepth 7900
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {A : Board L j}
  {K V : Piece n} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  (call : K ∈ A.due hh)

def physical : SpokeRow n where
  piece := K
  spokes := A.batch hh K
  foot := A.read (fun e => (A.point e).1)
  tip := A.read (fun e => (A.point e).2)
  contact := A.mark
  ends := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := decode ha
    rw [A.read_label _ (among he),A.read_label _ (among he)]
    rfl
  inside := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := decode ha
    rw [A.read_label _ (among he)]
    exact within he
  outside := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := decode ha
    rw [A.read_label _ (among he)]
    exact outside he
  d := (A.kept hh K).card
  pos := (trigger call).2.2.1
  tree := fun i => A.label ((A.kept hh K).equivFin.symm i)
  anchor := fun i => mem_image_of_mem _ (kept_sub ((A.kept hh K).equivFin.symm i).property)
  good := fun v => ((at_location call).chart (window d j hh)).Good (vertex d j v)
  w := A.read A.amount
  L := A.loss (window d j hh) K
  nonneg := A.loss_nn _ K (at_piece call)
  weights := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := decode ha
    rw [A.read_label _ (among he)]
    exact A.weight_nn (among he)
  cap := per_child call
  bad := fun _ sub off => bad_set call sub off
  schedule := by rw [through_sum];exact (trigger call).2.2.2

def pinCell := vertex d j ((physical call).contact (physical call).pin)

theorem pin_spec :
    ∃ e ∈ A.available hh K, A.label e = (physical call).pin ∧ pinCell call = e.2 := by
  obtain ⟨e,he,eq⟩ := decode (A:=A) (hh:=hh) (K:=K) (physical call).pin_mem
  refine ⟨e,he,eq,?_⟩
  change vertex d j (A.mark (physical call).pin) = _
  rw [← eq,A.mark_label (among he)]

theorem pin_test {a : Label n} (ha : a ∈ (physical call).spokes) :
    a ∈ cutEdges (pinCell call) ↔
      (physical call).contact a = (physical call).contact (physical call).pin := by
  obtain ⟨e,he,rfl⟩ := decode (A:=A) (hh:=hh) (K:=K) ha
  obtain ⟨f,hf,eq,hv⟩ := pin_spec call
  rw [hv,←eq]
  exact A.crosses (among he) (among hf)

theorem pin_reserve (hc : IsMetric c) : Reserve d j h K (pinCell call) := by
  obtain ⟨e,he,_,eq⟩ := pin_spec call
  apply (at_location call).reserve hc hh
  · rw [eq];exact child_of he
  · exact (physical call).pin_good
  rw [eq]
  exact A.excess _ (among he)

theorem pin_anchor {e : Edge L} (he : e ∈ A.kept hh K) :
    ∃ i : Fin (physical call).d, (physical call).tree i = A.label e := by
  refine ⟨(A.kept hh K).equivFin ⟨e,he⟩,?_⟩
  simp only [physical,Equiv.symm_apply_apply]

theorem avoid_piece {K' : Piece n} (z : Located L j (ceiling d j h) K') (ne : K ≠ K')
    {a : Label n} (ha : a ∈ (physical call).spokes) :
    ∀ v ∈ a, v ∉ K' := by
  have dis : Disjoint K K' := by
    obtain ⟨u,hk⟩ := (at_location call).root
    obtain ⟨v,hk'⟩ := z.root
    rw [hk,hk']
    exact disjoint_left.mpr fun w hx hy =>
      ne (hk.trans ((congrArg compVerts ((mem_compVerts.mp hx).symm.trans (mem_compVerts.mp hy))).trans hk'.symm))
  obtain ⟨e,he,rfl⟩ := decode (A:=A) (hh:=hh) (K:=K) ha
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · exact disjoint_left.mp dis (within he)
  exact disjoint_left.mp (A.away (window d j hh) z (A.P.mem_contacts.mp (among he)).1)
    (A.point_spec (among he)).2.1

end Reservations.Assembly.Discount.Cutoff.Board
#print axioms Reservations.Assembly.Discount.Cutoff.Board.pin_reserve
#print axioms Reservations.Assembly.Discount.Cutoff.Board.pin_test
