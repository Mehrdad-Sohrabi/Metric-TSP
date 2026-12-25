import Reservations.SoftTodayAssigned
import Reservations.PathOrientedPremium

/-!
# Positive assigned tests

The selected test account contains precisely one positive predecessor
credit at each positive site. Its prescribed label has the same
orientation as the witness, with no assignment assumption on other sites.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual SimpleGraph
open Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {T H K : Labels q.final.card} {l : Label q.final.card → Label n}
  {B : q.BlockTrees} {stop : ℝ} {V : Piece n}
  (b : q.OrientedBlock J H T) (G : Edges n) (I : q.Indexing) (Q : Book q.F q.U)

theorem paid_test (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (h : 0 < b.dirs.weight G V) :
    Even (crossings V G) ∧ V ∈ q.ordinary ∧ b.dirs.weight G V = q.prize T J V ∧
    ∃ y ∈ q.options T J V, b.dirs.weight G V = q.testCredit V y ∧ I.key V y ∈ H ∧
      b.dirs.owner (I.key V y) = V ∧ b.predecessorWeight G (I.key V y) = b.dirs.weight G V := by
  have he : Even (crossings V G) := by
    by_contra hn
    rw [HeavyDirections.weight,ite_eq_right hn] at h
    exact lt_irrefl _ h
  have pos : ∃ y ∈ b.dirs.tests V, 0 < q.testCredit V y := by
    by_contra! hm
    rw [HeavyDirections.weight,ite_eq_left he] at h
    exact h.not_ge (sum_nonpos fun y hy => max_le le_rfl (hm y hy))
  obtain ⟨y,htest,hpos⟩ := pos
  have hv := b.dirs.tests_sub _ htest
  obtain ⟨hy,ho,t,a,_⟩ := q.options_mem.mp hv
  have eq : b.dirs.weight G V = q.testCredit V y := by
    rw [HeavyDirections.weight,ite_eq_left he,q.selected_positive hx hj
      (b.dirs.tests_sub V) htest hpos]
  obtain ⟨e,hef,o,pe⟩ := b.dirs.held_mem.mp (mem_inter.mp htest).1
  have link := b.dirs.actual e hef
  rw [o,pe] at link
  have key := I.key_of (q.ordinary_final ho) (q.blocks.sub _ (mem_filter.mp hj).1 hy) link
  refine ⟨he,ho,eq.trans (q.credit_unique hx (mem_filter.mp hj).1 hv hpos).symm,y,hv,eq,?_⟩
  rw [key]
  refine ⟨hef,o,?_⟩
  rw [predecessorWeight,o,pe,ite_eq_left (And.intro he htest),max_eq_right hpos.le,eq]

def live := (J ∩ q.ordinary).filter fun i => 0 < b.dirs.weight G i

theorem live_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (b.bill G).unblocked = ∑ i ∈ b.live G, b.dirs.weight G i := by
  rw [b.weight_total G hx hj,live,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact rfl
  next hn => exact le_antisymm (le_of_not_gt hn) (b.dirs.weight_nn G i)

theorem assigned_selection (b : q.OrientedBlock J (B.heavy J) T)
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (tree : q.OnTree T J l) (hj : J ∈ q.cyclic) (keeps : B.heavy J ⊆ T)
    (known : B.heavy J ⊆ K)
    (w : Piece n → ℝ) (h : ∀ i ∈ W, 0 < w i ∧ w i ≤ b.dirs.weight G i)
    {track : Vec n} {hn : ∀ e, 0 ≤ track e}
    (quote : Q = q.quotations ((q.F \ q.heavyEdges).filter
      (fun e => ∀ i ∈ e, q.U i ∈ q.ordinary)) track hn)
    (g : Prices q.F (Q.rate K stop) stop) :
    ∃ p t, Candidates R.graph (q.indexed T) J W p t ∧
      (∀ i ∈ W, i ∈ q.ordinary ∧ q.prize T J i = q.testCredit i (p i)) ∧
    ∃ D ⊆ W, Sparse (q.indexed T) D ∧ ∀ r, Indexing.survives (q:=q) T J W D p r →
      ζ*(∑ i ∈ W, w i) ≤ b.preSaving G Q l +
        α*(∑ e ∈ B.heavy J ∩ q.insideLinks J, (1-q.cap e)*(ρ-min ρ (Q.premium (l e)))) +
        (∑ e ∈ q.portion (q.F \ q.prescribedPool) J,
          Incidence.mass x q.U e * Q.discount g e) +
        (∑ i ∈ D, I.earned Q T J D p t w l r i) := by
  apply I.assigned Q hx hq tree hj keeps known b.dirs.owner (b.predecessorWeight G)
    (fun _ _ => ite_nonneg (le_max_left _ _) le_rfl) w _ quote g
  intro i hi
  obtain ⟨pos,sm⟩ := h i hi
  obtain ⟨y,hy,eq,mem,own,val⟩ := (b.paid_test G I hx hj (pos.trans_le sm)).2.2.2
  exact ⟨y,hy,pos,sm.trans_eq eq,mem,own,sm.trans_eq val.symm⟩

end Reservations.Bands.Region.Schedule.OrientedBlock
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.assigned_selection
