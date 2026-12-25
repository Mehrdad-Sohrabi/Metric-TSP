import Reservations.SoftTodayPools

/-!
# Selection on the actual labeled tree of a cyclic block

The assigned witness set may already incorporate an edit. The bound
keeps the actual predecessor tags, all LP discounts and the ordinary
middle allowance. It applies to every admissible repair menu.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Indexing
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 4400000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {T K : Labels q.final.card} {l : Label q.final.card → Label n}
  {B : q.BlockTrees} {p t : Piece n → Piece n} {stop : ℝ}
  (I : q.Indexing) (Q : Book q.F q.U)

def omitted (T : Labels q.final.card) (J D : Finset (Piece n)) (p : Piece n → Piece n)
    (i : Piece n) :=
  D.filter (Candidates.liable R.graph (q.indexed T) J p i)

def survives (T : Labels q.final.card) (J W D : Finset (Piece n)) (p : Piece n → Piece n)
    (r : Piece n → Label n) :=
  ∀ i ∈ D, ∀ j ∈ W, R.graph.Adj i j → ¬(q.indexed T).Adj i j →
    j ∉ omitted (q:=q) T J D p i → ∀ e ∈ betweenEdges i j, c (r i) ≤ c e

def earned (T : Labels q.final.card) (J D : Finset (Piece n))
    (p t : Piece n → Piece n) (w : Piece n → ℝ) (l : Label q.final.card → Label n)
    (r : Piece n → Label n) (i : Piece n) :=
  test (w i) (I.tag Q l i (t i)) (max 0 (1+I.tag Q l i (t i)-c (r i)/R.price)) -
    μ*(∑ j ∈ omitted (q:=q) T J D p i, pairSum x i j)

theorem physical (hx : x ∈ subtourLP n) (hq : q.Full)
    (a : Candidates R.graph (q.indexed T) J W p t)
    (tree : q.OnTree T J l) (hj : J ∈ q.cyclic) (keeps : B.heavy J ⊆ T)
    (known : B.heavy J ⊆ K)
    (ord : ∀ i ∈ W, i ∈ q.ordinary) (w : Piece n → ℝ)
    (live : ∀ i ∈ W, 0 ≤ w i ∧ w i ≤ 1 - q.loss i - pairSum x i (p i))
    (directed : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i)
    {track : Vec n} {hn : ∀ b, 0 ≤ track b}
    (quote : Q = q.quotations ((q.F \ q.heavyEdges).filter
      (fun e => ∀ i ∈ e, q.U i ∈ q.ordinary)) track hn)
    (g : Prices q.F (Q.rate K stop) stop) :
    ∃ D ⊆ W, Sparse (q.indexed T) D ∧ ∀ r, survives (q:=q) T J W D p r →
      ζ*(∑ i ∈ W, w i) ≤ (∑ i ∈ W, w i * (ρ-I.tag Q l i (p i))) +
        α*(∑ e ∈ B.heavy J ∩ q.insideLinks J, (1-q.cap e)*(ρ-min ρ (Q.premium (l e)))) +
        (∑ e ∈ q.portion (q.F \ q.prescribedPool) J,
          Incidence.mass x q.U e * Q.discount g e) +
        (∑ i ∈ D, I.earned Q T J D p t w l r i) := by
  let A := I.localPrices Q a tree (mem_filter.mp hj).2 ord w live directed
    (fun i hi j hj' e => known (I.fixed a tree hj ord keeps hi hj' e)) g
  have inc (i) (hi : i ∈ W) (j) (hj' : j ∈ W) (own : A.own i j) :
      A.I.key i j ∈ q.portion (q.F \ q.prescribedPool) J ∩ A.Q.chord := by
    have light := I.light a tree hj hi hj' own.2.1.2.1 own.1
    refine mem_inter.mpr ⟨light,?_⟩
    change I.key i j ∈ Q.chord
    rw [quote]
    have hm := mem_sdiff.mp (mem_inter.mp light).1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm.1,fun h => hm.2 (mem_union_left _ h)⟩,?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · rw [I.loc _ (q.blocks.sub _ tree.member (a.sub hi))]
      exact ord _ hi
    rw [I.loc _ (q.blocks.sub _ tree.member (a.sub hj'))]
    exact ord _ hj'
  exact A.dispatch hx hq quote (inter_subset_left.trans sdiff_subset) inc
    (fun i hi h => I.retained a tree hj ord keeps hi h)

end Reservations.Bands.Region.Schedule.Indexing
#print axioms Reservations.Bands.Region.Schedule.Indexing.physical
