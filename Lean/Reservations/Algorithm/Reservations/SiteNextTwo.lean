import Reservations.SiteNextReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The two charged families on actual greedy components

Use one site per final component at a given level. The pools at
distinct levels are disjoint by price. At a common level their
upper pieces are distinct components of the same prefix.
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
namespace Route
variable {e : Label (n+1)} {h τ : ℝ} {Z A : Piece (n+1)} {u v : Fin (n+1)}

theorem allowed (he : e ∈ retained W i h ∪ eligible W i h Z) : e ∈ W.plan.G := by
  rcases mem_union.mp he with h|h
  · exact Multiset.mem_toFinset.mp (mem_inter.mp h).1
  exact Multiset.mem_toFinset.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp h).1).1).1

theorem internal (he : e ∈ eligible W i h Z) :
    c e < top L i ∧ e ∈ insideEdges Z :=
  ⟨(mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp he).1).1).2).1).2,
    (mem_inter.mp (mem_filter.mp he).1).2⟩

theorem order {k : Fin L.m} (lt : i < k) (hh : h ∈ Set.Ioc 0 0.07204)
    (p : Ready L i h Z) (q : Ready L k h A)
    (sep : (L.site i).level = (L.site k).level → Z ≠ A) :
    Disjoint (retained W i h ∪ eligible W i h Z) (eligible W k h A) := by
  refine disjoint_left.mpr fun e he h' => ?_
  have le := (mem_filter.mp h').2
  rcases L.rank lt with levels|⟨levels,_⟩
  · have below : c e < top L i := by
      rcases mem_union.mp he with he|he
      · exact (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2.trans_le (window _ _ hh).2
      · exact (internal he).1
    have cross : top L i ≤ d.s (L.site k).level := d.monotone (by omega)
    exact le.not_gt ((below.trans_le cross).trans (window _ _ hh).1)
  have eq : splitAt L i h = splitAt L k h := by rw [splitAt,levels];rfl
  rcases mem_union.mp he with he|he
  · have cost : c e < splitAt L i h := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
    exact le.not_gt (cost.trans_eq eq)
  have same : top L i = top L k := by rw [top,levels];rfl
  have z := p.located
  rw [levels,same] at z
  have apart := z.apart q.located (sep levels)
  induction e using Sym2.ind with
  | _ a b =>
    exact disjoint_left.mp apart
      ((mem_insideEdges.mp (internal he).2).2 a (Sym2.mem_mk_left _ _))
      ((mem_insideEdges.mp (internal h').2).2 a (Sym2.mem_mk_left _ _))

variable {S : Finset (Fin L.m)} {F : Fin L.m → Piece (n+1)}

structure Compatible (L : d.Schedules hx) (S : Finset (Fin L.m)) (h : ℝ)
    (F : Fin L.m → Piece (n+1)) : Prop where
  ready : ∀ i ∈ S, Ready L i h (F i)
  separate : ∀ i ∈ S, ∀ j ∈ S, i < j → (L.site i).level = (L.site j).level → F i ≠ F j

def Compatible.batch (p : Compatible L S h F)
    (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (good : ∀ i ∈ S, farClass L i)
    (hh : h ∈ Set.Ioc 0 0.07204) : Batch W S where
  kept := fun i => retained W i h
  pool := fun i => eligible W i h (F i)
  available := fun _ _ _ he => allowed he
  endpoints := fun i hi _ he => (p.ready i hi).endpoints he
  order := fun i hi j hj lt => order lt hh (p.ready i hi) (p.ready j hj) (p.separate i hi j hj lt)
  passage := fun i hi => (p.ready i hi).route W hT (good i hi) (full _) hh

variable {H : (fundedRequests L p q t l w).Selection}
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (openBill : ∀ i ∈ S, lowPairUsed L i ∧ 0 < netBill rx H a W i)
include hc hT openBill

theorem Compatible.split (compatible : Compatible L S 0.064 F)
    (off : ∀ i ∈ S, (L.localPlan (L.site i)).allocated (L.step i) = 0) :
    Packed W rx H a full S 1.145 := by
  have good : ∀ i ∈ S, farClass L i :=
    fun i h => needed_class (pair_positive (openBill i h).1 hc hT (openBill i h).2)
  let B := compatible.batch W hT full good (by constructor <;> norm_num)
  exact B.split_pack hc hT full openBill off (fun _ _ _ h => eligible_price h)

theorem Compatible.later (compatible : Compatible L S 0.071 F)
    (half : ∀ i ∈ S, HalfAway L i) :
    Packed W rx H a full S 1.037 := by
  have good : ∀ i ∈ S, farClass L i :=
    fun i h => needed_class (pair_positive (openBill i h).1 hc hT (openBill i h).2)
  let B := compatible.batch W hT full good (by constructor <;> norm_num)
  exact B.later_pack hc hT full openBill half (fun _ _ _ h => eligible_price h)

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Compatible.split
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Compatible.later
