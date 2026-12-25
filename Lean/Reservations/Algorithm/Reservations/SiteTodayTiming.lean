import Reservations.SiteTodayRows
import Reservations.SpokeS5
/-!
# One simultaneous family at all selected levels (§11)

At a given cutoff the scheduled pieces are exactly the pieces in the
replacement calculation. The represented sites are the actual positive
degree sites in the Kruskal forest.  All levels use the same original
tree. The level weights are independent of the choice of cutoff.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 920000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {K : Piece n} {h : ℝ}
namespace Board
variable (A : Board L j) (hh : h ∈ Set.Ioc 0 0.07204)

/-- Use whole scheduled pieces as seeds. The projected forest then
selects each scheduled component once. -/
def seeds (hh : h ∈ Set.Ioc 0 0.07204) := (A.due hh).biUnion id

theorem free (hh : h ∈ Set.Ioc 0 0.07204) {i : Fin L.m} (hi : i ∈ L.active (ceiling d j h)) :
    Disjoint (L.U i ∪ L.V i) (A.seeds hh) := by
  refine disjoint_left.mpr fun u hu hv => ?_
  obtain ⟨K,hK,hv⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp ((at_location hK).free (window _ _ hh) hi) hu hv

theorem reach_select (hh : h ∈ Set.Ioc 0 0.07204) (hT : Bands.Greedy L.priorityKey T) :
    L.reached T (ceiling d j h) (A.seeds hh) = A.due hh := by
  ext K
  constructor
  · intro hK
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hK
    obtain ⟨Y,hy,hv⟩ := mem_biUnion.mp hu
    rw [(at_location hy).span hT (window _ _ hh) hv]
    exact hy
  intro hK
  obtain ⟨a,ha⟩ := (at_location hK).nonempty
  exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨K,hK,ha⟩,(at_location hK).span hT (window _ _ hh) ha⟩

def represented (hh : h ∈ Set.Ioc 0 0.07204) := ((A.data hh).forest.image Prod.fst).card

theorem represented_le (hh : h ∈ Set.Ioc 0 0.07204) : A.represented hh ≤ A.P.sites.card := by
  apply card_le_card
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact (A.P.mem_contacts.mp (mem_filter.mp ((A.data hh).kruskal.sub he)).1).1

structure Arranged (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (S : Finset (Piece n)) where
  net : Network (Edge L) (Piece n) S.card h
  row : Rows L net (Windows.floorPrice d j)
  index : ↥S ≃ Fin S.card
  scheduled : ∀ k, net.scheduled (index k) = k.val
  time : ∀ k, net.time (index k) = A.instant hh k.val
  timely : net.Timely
  bounded : net.Bounded
  forest : net.forest = (A.data hh).forest
  premium : ∀ e, net.premium e = A.premium e
  sites : row.sites = A.P.sites
  weight : ∀ i, row.weight i = ∑ V ∈ A.P.children i, A.P.wt i V
  loss : net.lost ≤ 1.10*A.burden (window d j hh) + 0.55*A.reserve

theorem timing {ι κ σ : Type} (Q : ContactData ι κ σ h) :
    (∀ k : ↥Q.base.called, Q.network.scheduled (Q.base.line.symm k) = k.val) ∧
    (∀ k : ↥Q.base.called, Q.network.time (Q.base.line.symm k) = Q.base.first k.val) := by
  constructor
  · intro k
    change (Q.base.line (Q.base.line.symm k)).val = _
    rw [Equiv.apply_symm_apply]
  intro k
  change Q.base.first (Q.base.line (Q.base.line.symm k)).val = _
  rw [Equiv.apply_symm_apply]

def primary (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :
    Arranged A hh (A.data hh).base.called where
  net := (A.data hh).network
  row := A.rows hh
  index := (A.data hh).base.line.symm
  scheduled := (timing (A.data hh)).1
  time := (timing (A.data hh)).2
  timely := (A.data hh).timely
  bounded := A.bounded hh
  forest := rfl
  premium := fun _ => rfl
  sites := rfl
  weight := fun _ => rfl
  loss := A.lost hh

def arrange (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (S : Finset (Piece n)) (hs : S = A.due hh) : Arranged A hh S :=
  Eq.mp (congrArg (Arranged A hh) hs.symm) (primary A hh)

variable [NeZero n]
def anchor (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece n) :=
  if call : K ∈ A.due hh then pinCell call else ∅

theorem valid (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hK : K ∈ A.due hh) :
    Reserve d j h K (A.anchor hh K) := by
  rw [anchor,dite_eq_left hK]
  exact pin_reserve hK hc
end Board
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Board.arrange
