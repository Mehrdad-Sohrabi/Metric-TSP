import Reservations.SiteNextCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Covering the debt by several selections

The union need not be disjoint. A repeated site has a positive bill,
so the overlap can only help. In particular, twelve split selections
or fourteen later-contact selections fit in the common budget.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

variable (W : Realized L T) (rx : RationalData x)
  (H : (fundedRequests L p q t l w).Selection) (a : Fin L.m → ℝ)
  (full : ∀ R, (L.localPlan R).Full)

inductive Packed : Finset (Fin L.m) → ℝ → Prop
  | empty : Packed ∅ 0
  | add {s : Finset (Fin L.m)} {r t : ℝ} (prior : Packed s r)
      (B : Selection W) (pass : B.Passes full) (pay : B.Covers rx H a t) :
      Packed (s ∪ B.sites) (r+t)

variable {W rx H a full}
theorem Packed.bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {s : Finset (Fin L.m)} {r : ℝ} (paid : Packed W rx H a full s r) :
    (∑ i ∈ s, netBill rx H a W i) ≤ r * offerGain W := by
  induction paid with
  | empty => simp
  | @add s r u prior B pass pay ih =>
    have nn : 0 ≤ ∑ i ∈ s ∩ B.sites, netBill rx H a W i :=
      sum_nonneg fun i hi => (pay.2.2 i (mem_inter.mp hi).2).2.1.le
    rw [add_mul]
    exact (le_add_of_nonneg_right nn).trans
      (sum_union_inter.le.trans
        (add_le_add ih (B.paid full hc hT pass pay)))

theorem packed_union {J : Type} (I : Finset J) (B : J → Selection W) (r : J → ℝ)
    (pass : ∀ j ∈ I, (B j).Passes full) (pay : ∀ j ∈ I, (B j).Covers rx H a (r j)) :
    Packed W rx H a full (I.biUnion fun j => (B j).sites) (∑ j ∈ I, r j) := by
  induction I using Finset.induction_on with
  | empty => rw [biUnion_empty,sum_empty]; exact .empty
  | insert j I hj ih =>
    have h := ih (fun k hk => pass k (mem_insert_of_mem hk)) (fun k hk => pay k (mem_insert_of_mem hk))
    rw [biUnion_insert,sum_insert hj,union_comm,add_comm (r j)]
    exact .add h (B j) (pass j (mem_insert_self ..)) (pay j (mem_insert_self ..))

variable (W rx H a full)

def Covered (S : Finset (Fin L.m)) :=
  ∃ r ≤ (14.55:ℝ), Packed W rx H a full S r

theorem best_cover :
    ∃ S, Covered W rx H a full S ∧ ∀ U, Covered W rx H a full U →
       (∑ i ∈ U, netBill rx H a W i) ≤ ∑ i ∈ S, netBill rx H a W i := by
  let I := univ.filter (Covered W rx H a full)
  have ne : I.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,0,by norm_num,.empty⟩⟩
  obtain ⟨S,hS,m⟩ := exists_max_image I (fun S => ∑ i ∈ S, netBill rx H a W i) ne
  exact ⟨S,(mem_filter.mp hS).2,fun U hu => m U (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

def uncovered := (best_cover W rx H a full).chooseᶜ

theorem unpaid_le {S : Finset (Fin L.m)} (h : Covered W rx H a full S) :
    (∑ i ∈ uncovered W rx H a full, netBill rx H a W i) ≤ ∑ i ∈ Sᶜ, netBill rx H a W i := by
  have hi := (best_cover W rx H a full).choose_spec.2 S h
  have sum := sum_add_sum_compl (best_cover W rx H a full).choose (netBill rx H a W)
  rw [uncovered]
  linarith only [hi,sum,sum_add_sum_compl S (netBill rx H a W)]

theorem uncovered_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    (∑ i, netBill rx H a W i) ≤
        (∑ i ∈ uncovered W rx H a full, netBill rx H a W i) + 14.55 * offerGain W := by
  obtain ⟨r,le,h⟩ := (best_cover W rx H a full).choose_spec.1
  have b := (h.bound hc hT).trans (mul_le_mul_of_nonneg_right le (offer_nn W))
  rw [←sum_add_sum_compl (best_cover W rx H a full).choose,add_comm]
  exact add_le_add le_rfl b

theorem ledger_uncovered (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Spokes.Partition events)
    {surviving child : ℝ}
    (bound : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i ∈ uncovered W rx H a full, netBill rx H a W i) + surviving - child +
        spokeCost W hc rx (charge rx full P)
          (due (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0) :
    Ledger W hc rx full hT ((∑ i, finalBill rx H a W i) + surviving - child) := by
  refine net_paid rx H a W hc full hT P fun z hz => ?_
  linarith only [bound z hz,uncovered_bound W rx H a full hc hT]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.ledger_uncovered
