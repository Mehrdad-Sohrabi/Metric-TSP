import Reservations.SpokeReplacement

/-!
# The simultaneous actual-price replacement budget

Choose one contact child per scheduled piece. The theorem constructs
all replacement trees, and charges their individual differences against
the ordinary price comparison without paying a second global deficit.
The algebra is a sum of local changes. Identifying that sum with the
final multiset cost is a separate obligation of forest restoration.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {K₀ T : Labels n}

structure ContactFamily (P : Schedules d hx) (T : Labels n) where
  levels : Finset ℤ
  h : ℤ → ℝ
  contacts : ℤ → Piece n
  child : ℤ → Piece n → Piece n
  widths : ∀ j ∈ levels, h j ∈ Set.Ioc 0 0.07204
  free : ∀ j ∈ levels, ∀ i ∈ P.active (ceiling d j (h j)), Disjoint (P.U i ∪ P.V i) (contacts j)
  valid : ∀ j ∈ levels, ∀ K ∈ P.reached T (ceiling d j (h j)) (contacts j),
    let A := child j K
    let J := K \ A
    d.Cell j A ∧ A ⊆ K ∧ J.Nonempty ∧
      ∀ a ∈ J, ∀ b ∈ J, (edgeGraph (insideLow c (ceiling d j (h j)) J)).Reachable a b

namespace ContactFamily
variable (F : ContactFamily P T)

def pieces (j : ℤ) := P.reached T (ceiling d j (F.h j)) (F.contacts j)
def old (j : ℤ) := P.reachedTree T (ceiling d j (F.h j))
def childTree (j : ℤ) (K : Piece n) := d.cellTree T j (F.child j K)
def rest (j : ℤ) (K : Piece n) := K \ F.child j K

def validTree (j : ℤ) (K : Piece n) (Z : Labels n) : Prop :=
  Z ⊆ insideLow c (ceiling d j (F.h j)) (F.rest j K) ∧ (edgeGraph Z).IsAcyclic ∧
  (∀ a ∈ F.rest j K, ∀ b ∈ F.rest j K, (edgeGraph Z).Reachable a b) ∧
  ∀ e ∈ F.old j K, c e < d.s j → e ∈ F.childTree j K ∪ Z

/-- After subtracting the allowed excess rise, each scheduled piece
saves one unit, up to the retained width integral in that piece. -/
def change (j : ℤ) (K : Piece n) (Z : Labels n) : ℝ :=
  (∑ e ∈ F.childTree j K, clipped d e) + (∑ e ∈ Z, clipped d e) -
  (∑ e ∈ F.old j K, clipped d e) -
    floorPrice d j * (F.h j/2 * (cutSum x (F.rest j K) - cutSum x K) - 1)

def ordinary (Q : Realized P T) :=
  cost (clipped d) Q.plan.full -
    ∑ i, Incidence.both (Q.plan.rate x i) (clipped d (Q.plan.alt i))
      (clipped d (Q.plan.a i)) (clipped d (Q.plan.b i))

theorem all_replacements (Q : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy P.priorityKey T) :
    ∃ Z : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Z j K)) ∧
      ordinary Q + (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, F.change j K (Z j K)) ≤
        1 + (Grid.metricData hn hc hx unit hK).D d.u -
        (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
        (∑ i, Q.gain i) - Q.bonus := by
  let W := WindowFamily.fromContacts hT F.levels F.h F.contacts F.widths F.free
  have ex (j) (hj : j ∈ F.levels) (K) (hk : K ∈ F.pieces j) :
      ∃ Z, F.validTree j K Z ∧ F.change j K Z ≤
        (∑ e ∈ F.old j K, widthLeft d j (F.h j) e) -
        ∑ e ∈ insideEdges K, widthLeft d j (F.h j) e * x e := by
    obtain ⟨cell,sub,ne,join⟩ := F.valid j hj K hk
    obtain ⟨Z,low,ac,reach,kept,price⟩ := replace_reached hT hc (F.widths j hj)
      (F.contacts j) hk cell sub ne join
    refine ⟨Z,⟨low,ac,reach,kept⟩,?_⟩
    unfold change childTree old rest
    linarith only [price]
  choose! Z valid bound using ex
  have le : (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, F.change j K (Z j K)) ≤ W.earned :=
    sum_le_sum fun j hj => sum_le_sum (bound j hj)
  refine ⟨Z,valid,?_⟩
  have base := W.price Q hn hc unit hK hT
  have eq : ordinary Q = cost (clipped d) Q.plan.full -
      ((∑ i, Q.gain i) + (∑ i, Q.debit i) + (∑ i, Q.unspent i)) := by
    unfold ordinary
    rw [← sum_add_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => (Q.exact_gain i).symm
  rw [eq,Realized.bonus,sum_add_distrib]
  linarith only [le,base]

end ContactFamily
end Reservations.Bands.Schedules
