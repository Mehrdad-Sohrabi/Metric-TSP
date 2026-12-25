import Reservations.SoftTodayPhysical
import Reservations.PathOptions

/-!
# Restricting the soft comparison to assigned predecessor tests

Each positive weight is charged to one of the labels whose orientation
belongs to that witness. The estimate permits lowering a weight, which
is needed when a neighbor of the blocked center loses available mass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Indexing
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {T K : Labels q.final.card} {l : Label q.final.card → Label n}
  {B : q.BlockTrees} {p t : Piece n → Piece n} {stop : ℝ}
  (I : q.Indexing) (Q : Book q.F q.U)

def recorded (T : Labels q.final.card) (J W : Finset (Piece n))
    (E : Labels q.final.card) (owner : Label q.final.card → Piece n)
    (rate : Label q.final.card → ℝ) (w : Piece n → ℝ) :=
  ∀ i ∈ W, ∃ y ∈ q.options T J i, 0 < w i ∧ w i ≤ q.testCredit i y ∧
    I.key i y ∈ E ∧ owner (I.key i y) = i ∧ w i ≤ rate (I.key i y)

theorem assigned (hx : x ∈ subtourLP n) (hq : q.Full)
    (tree : q.OnTree T J l) (hj : J ∈ q.cyclic) (keeps : B.heavy J ⊆ T)
    (known : B.heavy J ⊆ K)
    (owner : Label q.final.card → Piece n) (rate : Label q.final.card → ℝ)
    (nn : ∀ e ∈ B.heavy J, 0 ≤ rate e)
    (w : Piece n → ℝ) (record : I.recorded T J W (B.heavy J) owner rate w)
    {track : Vec n} {hn : ∀ b, 0 ≤ track b}
    (quote : Q = q.quotations ((q.F \ q.heavyEdges).filter
      (fun e => ∀ i ∈ e, q.U i ∈ q.ordinary)) track hn)
    (g : Prices q.F (Q.rate K stop) stop) :
    ∃ p t, Candidates R.graph (q.indexed T) J W p t ∧
      (∀ i ∈ W, i ∈ q.ordinary ∧ q.prize T J i = q.testCredit i (p i)) ∧
    ∃ D ⊆ W, Sparse (q.indexed T) D ∧ ∀ r, survives (q:=q) T J W D p r →
      ζ*(∑ i ∈ W, w i) ≤
        (∑ e ∈ B.heavy J, rate e * (ρ-min ρ (Q.premium (l e)))) +
        α*(∑ e ∈ B.heavy J ∩ q.insideLinks J, (1-q.cap e)*(ρ-min ρ (Q.premium (l e)))) +
        (∑ e ∈ q.portion (q.F \ q.prescribedPool) J,
          Incidence.mass x q.U e * Q.discount g e) +
        (∑ i ∈ D, I.earned Q T J D p t w l r i) := by
  unfold recorded at record
  choose! p hp using record
  have options (i) (hi : i ∈ W) := (hp i hi).1
  have ex (i) (hi : i ∈ W) :
      ∃ t, Interior R.graph (q.indexed T) J i (p i) t ∧
        Testable R.graph (q.indexed T) J i (p i) t :=
    (q.options_mem.mp (options i hi)).2.2
  choose! t ht using ex
  let a : Candidates R.graph (q.indexed T) J W p t :=
    ⟨fun i hi => (ht i hi).1,fun i hi => (ht i hi).2⟩
  have ord (i) (hi : i ∈ W) : i ∈ q.ordinary := (q.options_mem.mp (options i hi)).2.1
  have direct (i) (hi : i ∈ W) (j) (hj' : j ∈ W) (eq : i = p j) : j ≠ p i := by
    intro rev
    have u := (hp i hi).2.2.2.2.1
    have v := (hp j hj').2.2.2.2.1
    rw [← rev,I.swap,eq] at u
    have e : i = j := by
      rw [eq]
      exact u.symm.trans v
    exact (a.adj_before hj' tree.connect).ne (e.symm.trans eq)
  have cover (i) (hi : i ∈ W) : 0 ≤ w i ∧ w i ≤ 1-q.loss i-pairSum x i (p i) :=
    ⟨(hp i hi).2.1.le,(hp i hi).2.2.1⟩
  obtain ⟨D,sub,sp,score⟩ := I.physical Q hx hq a tree hj keeps known ord w cover direct quote g
  refine ⟨p,t,a,fun i hi => ⟨ord i hi,q.credit_unique hx tree.member (options _ hi)
    ((hp i hi).2.1.trans_le (hp i hi).2.2.1)⟩,D,sub,sp,?_⟩
  intro r h
  refine (score r h).trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  let key := fun i => I.key i (p i)
  have inj : Set.InjOn key W :=
    fun _ hi _ hj' e => ((hp _ hi).2.2.2.2.1).symm.trans
      ((congrArg owner e).trans (hp _ hj').2.2.2.2.1)
  have small : W.image key ⊆ B.heavy J := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (hp _ hi).2.2.2.1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg small (fun e he _ =>
    mul_nonneg (nn _ he) (sub_nonneg.mpr (min_le_left _ _))))
  rw [sum_image inj]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp _ hi).2.2.2.2.2
    (sub_nonneg.mpr (min_le_left _ _))

end Reservations.Bands.Region.Schedule.Indexing
#print axioms Reservations.Bands.Region.Schedule.Indexing.assigned
