import Reservations.Adjacencies

/-! # Deriving a valid common ledger on the prescribed adjacencies -/
noncomputable section
namespace Reservations.Grid.Prescription
open Finset TSPGap RecursiveTSP Column
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (a : Prescription D) (L : D.Schedules hx) {K : Finset (Label n)}

theorem tree (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    (∑ i, (a.link i).price) = ∑ e ∈ K, basePrice D.u (c e) := by
  rw [← D.merger_total hK hc]
  calc
    _ = ∑ i, ∑ R : D.Region, if (a.link i).parent = some R then R.price else 0 := by
      refine sum_congr rfl fun i _ => ?_
      cases a.link i with
      | free => simp [Link.price,Link.parent]
      | paid l => simp [Link.price,Link.parent]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,← a.size R,Nat.add_sub_cancel]

def links (hc : IsMetric c) (hK : IsKruskal (-c) K) : CommonLinks L K where
  count := a.count
  s i := (a.link i).price
  π i := (a.link i).premium
  least i := (a.link i).cheapest
  bundle i := (a.link i).bundle L
  mid := a.mid
  pos i := (a.link i).price_nn
  price i := (a.link i).equation
  cap i := (a.link i).cap
  tree := a.tree hc hK
  members i := by
    cases a.link i with
    | free => exact empty_subset _
    | paid b =>
      exact fun _ h => off_label b.sep (b.selected L h).2
  label i e := by
    cases a.link i with
    | free => simp [Link.bundle]
    | paid b =>
      exact fun h => ⟨b.price_eq hc (b.selected L h).2,b.cheapest.2 _ (b.selected L h).2⟩
  distinct := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun e hi hj => ?_
    change e ∈ (a.link i).bundle L at hi
    change e ∈ (a.link j).bundle L at hj
    cases h : a.link i with
    | free => simp [h,Link.bundle] at hi
    | paid b =>
      cases h' : a.link j with
      | free => simp [h',Link.bundle] at hj
      | paid b' =>
        rw [h] at hi
        rw [h'] at hj
        exact ne (a.distinct i j b b' h h'
          (b.same hc (b.selected L hi).2 (b'.selected L hj).2))
  free i e he j := by
    cases a.link j with
    | free => simp [Link.bundle]
    | paid b => exact b.skip_reserved L hc i he

end Reservations.Grid.Prescription
