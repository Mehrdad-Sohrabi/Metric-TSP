import Reservations.SiteNextColors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Automatic split and later-threshold payments

For each component take the highest unpaid demands up to the chosen
multiplicity. The second list is computed after removing sites paid
by the first. Both lists are determined by the original input data.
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

variable {H : (fundedRequests L p q t l w).Selection}
  {full : ∀ R, (L.localPlan R).Full}
  {S U : Finset (Fin L.m)} {r u : ℝ}

theorem Packed.merge (s : Packed W rx H a full S r) (t : Packed W rx H a full U u) :
    Packed W rx H a full (S ∪ U) (r+u) := by
  induction t with
  | empty => rwa [union_empty,add_zero]
  | add _ B pass pay ih =>
    rw [←union_assoc,←add_assoc]
    exact .add ih B pass pay

theorem Packed.range {G : ℕ → Finset (Fin L.m)} (f : ∀ j, Packed W rx H a full (G j) r)
    (k : ℕ) : Packed W rx H a full ((Finset.range k).biUnion G) (k*r) := by
  induction k with
  | zero => simp only [range_zero,biUnion_empty,Nat.cast_zero,zero_mul]; exact .empty
  | succ k ih =>
    rw [range_add_one,biUnion_insert,union_comm,Nat.cast_succ,add_mul,one_mul]
    exact ih.merge (f k)

namespace Route

def bin (L : d.Schedules hx) (h : ℝ) (i : Fin L.m) :=
  if p : ∃ Z, Ready L i h Z then p.choose else ∅

theorem at_bin {h : ℝ} (p : ∃ Z, Ready L i h Z) : Ready L i h (bin L h i) := by
  rw [bin,dite_eq_left p]
  exact p.choose_spec

variable (W rx H) (a : Fin L.m → ℝ)
def entries (h : ℝ) (rule : Fin L.m → Prop) :=
  univ.filter fun i => (lowPairUsed L i ∧ 0 < netBill rx H a W i) ∧
    rule i ∧ ∃ Z, Ready L i h Z

def splitSites (b : ℕ) :=
  topRows L (entries W rx H a 0.064 (fun i => (L.localPlan (L.site i)).allocated (L.step i) = 0))
    (bin L 0.064) (netBill rx H a W) b

def laterSites (b k : ℕ) :=
  topRows L (entries W rx H a 0.071 (fun i => HalfAway L i ∧ i ∉ splitSites W rx H a b))
    (bin L 0.071) (netBill rx H a W) k

def served (b k : ℕ) := splitSites W rx H a b ∪ laterSites W rx H a b k

theorem on_row {h : ℝ} {rule : Fin L.m → Prop} (j : ℕ) :
    let S := rows L (entries W rx H a h rule) (bin L h) (netBill rx H a W) j
    Compatible L S h (bin L h) ∧ (∀ i ∈ S, lowPairUsed L i ∧ 0 < netBill rx H a W i) ∧
      (∀ i ∈ S, rule i) := by
  exact ⟨row_compatible (fun _ he => at_bin (mem_filter.mp he).2.2.2) _,
    fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.1,
    fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.2.1⟩

variable (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
include hc hT

theorem split_paid (b : ℕ) :
    Packed W rx H a full (splitSites W rx H a b) (b*1.145) := by
  rw [splitSites,top_eq]
  apply Packed.range
  intro j
  obtain ⟨c,h,off⟩ := on_row W rx H a (h:=0.064)
    (rule:=fun i => (L.localPlan (L.site i)).allocated (L.step i) = 0) j
  exact c.split hc hT full h off

theorem later_paid (b k : ℕ) :
    Packed W rx H a full (laterSites W rx H a b k) (k*1.037) := by
  rw [laterSites,top_eq]
  apply Packed.range
  intro j
  obtain ⟨c,h,half⟩ := on_row W rx H a (h:=0.071)
    (rule:=fun i => HalfAway L i ∧ i ∉ splitSites W rx H a b) j
  exact c.later hc hT full h (fun i hi => (half i hi).1)

theorem served_covered {b k : ℕ} (price : (b:ℝ)*1.145 + k*1.037 ≤ 14.55) :
    Covered W rx H a full (served W rx H a b k) :=
  ⟨_,price,(split_paid W rx H a hc hT full b).merge (later_paid W rx H a hc hT full b k)⟩

theorem remaining_sites {b k : ℕ} (price : (b:ℝ)*1.145 + k*1.037 ≤ 14.55) :
    (∑ i ∈ uncovered W rx H a full, netBill rx H a W i) ≤
      ∑ i ∈ (served W rx H a b k)ᶜ, netBill rx H a W i :=
  unpaid_le W rx H a full (served_covered W rx H a hc hT full price)

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.remaining_sites
