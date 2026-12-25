import Reservations.RouteIncoming

/-! # A global tour bound with no hypothesis on incoming parities -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

theorem account (f : d.Region → Dispatch n) (R : d.Region) :
    Charge (L.pairTariff R) c x (f R).opening + Charge (L.pathTariff R) c x (f R).forest =
      Charge c c x (f R).packet + ∑ v, L.received f R v := by
  rw [pairTariff,pathTariff,Mark.charge,Mark.charge,Dispatch.packet,map_add]
  unfold received
  rw [sum_add_distrib]
  ring

theorem Collection.cost_le {L : d.Schedules hx}
    (h : L.Collection L.pathTariff L.pairTariff P univ f) :
    (∑ R, Charge c c x (f R).packet) ≤ ∑ R, P R := by
  have each (R : d.Region) := (L.account f R).symm.le.trans (h.each R (mem_univ R)).paid
  have hh := sum_le_sum (s := univ) (fun R _ => each R)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f := fun R v => L.received f R v)] at hh
  exact le_of_add_le_add_right
    (hh.trans (add_le_add le_rfl h.paid_total))

theorem marked_tour (hn : 3 ≤ n) (hc : IsMetric c)
    (h : ∀ R, (L.localPlan R).CanRoute (L.pathTariff R) (L.pairTariff R) (P R)) :
    TourAt c ((∑ R, P R) + lpCost c x/2) := by
  obtain ⟨f,hf⟩ := L.collect h univ
  exact (hf.all_tour hn hc).mono (add_le_add hf.cost_le le_rfl)

open Paths.Search

def feeAt (R : d.Region) (B : (L.localPlan R).BlockTrees) :=
  (L.localPlan R).reserveBill (L.pairTariff R) +
    (∑ e ∈ B.all, least (L.pathTariff R) (labels (L.localPlan R).U e)) -
    rate*R.price*(L.localPlan R).target B.tree

theorem local_fee (hn : 3 ≤ n) (full : ∀ R, (L.localPlan R).Full)
    (R : d.Region) (B : (L.localPlan R).BlockTrees) :
    (L.localPlan R).CanRoute (L.pathTariff R) (L.pairTariff R) (L.feeAt R B) := by
  let q := L.localPlan R
  let a : Fin n := ⟨0,by omega⟩
  have : Nonempty (Label n) := ⟨s(a,a)⟩
  have ex : ∀ e ∈ B.all, ∃ i ∈ labels q.U e,
      L.pathTariff R i = least (L.pathTariff R) (labels q.U e) := by
    intro e he
    have ne : (labels q.U e).Nonempty := by
      obtain ⟨b,hb,_⟩ := q.label_upper (B.sub he)
      exact ⟨b,hb⟩
    obtain ⟨i,hi,hp⟩ := (labels q.U e).exists_min_image (L.pathTariff R) ne
    exact ⟨i,hi,(least_eq hi hp).symm⟩
  choose! l hl hcost using ex
  have h := B.regional_menu hx (full _) hl (L.path_tag _) (L.pair_tag _)
  rw [sum_congr rfl hcost] at h
  exact h

theorem forest_tour (hn : 3 ≤ n) (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (B : ∀ R, (L.localPlan R).BlockTrees) :
    TourAt c ((∑ R, L.feeAt R (B R)) + lpCost c x/2) :=
  L.marked_tour hn hc (fun R => L.local_fee hn full R (B R))

end Schedules

end Reservations.Bands
