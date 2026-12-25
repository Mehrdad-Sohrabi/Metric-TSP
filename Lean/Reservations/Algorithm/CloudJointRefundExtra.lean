import CloudJointRefundLocal
import CloudWallStock
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The exact multiset kept before restoration

Protected edges keep their multiplicities. The remaining retained
edges and all secondary attachments are a set, reconstructed in
increasing endpoint order. The spoke occurrences are appended last. -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
open PriorityRefund OldRows


def possible (b : Input) : Rows :=
  mirror (((Due.entries b.1.1).filter fun e => e.2.2.2.1).map fun e => e.1.1.2.2)

def includeExtra (b : Input) (es : Rows) (e : Index) : Bool :=
  (standing b es e || (supplement b).contains e) &&
    (!(decide (e.1 = e.2)) && (!(safe b e) && !((possible b).contains e)))

def extras (b : Input) (es : Rows) :=
  (edgePairs b.1.1.1.1.1.1).filter (includeExtra b es)

def core (b : Input) (es : Rows) :=
  retained b es ++ extras b es ++ b.1.2.map fun y => y.2.2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}

variable {rx : RationalData x} {b : Input}

attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes
  OldRows.sequence OldRows.arranged Due.entries safe supplement rejects renewed mirror
  retained

theorem possible_spec (stock : Due.Stock J A hh (Due.entries b.1.1)) (u v : Fin (n+1)) :
    (u.val,v.val) ∈ possible b ↔ potential J A h s(u,v) := by
  rw [possible,mirror_exists]
  constructor
  · rintro ⟨p,hp,hit⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hy,t⟩ := List.mem_filter.mp hy
    obtain ⟨j,hj,e,he⟩ := stock.sound _ hy
    have name : Names ((A j).label e) y.1.1.2.2 :=
      ⟨_,_,rfl,he.label⟩
    exact ⟨j,hj,e,he.mem,(mem_filter.mp (he.cheap.mp t)).2,((named_iff name u v).mp hit).symm⟩
  rintro ⟨j,hj,e,he,t,eq⟩
  obtain ⟨y,hy,fit⟩ := stock.complete j hj e he
  have name : Names ((A j).label e) y.1.1.2.2 := ⟨_,_,rfl,fit.label⟩
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,fit.cheap.mpr (mem_filter.mpr ⟨he,t⟩)⟩),
    (named_iff name u v).mpr eq.symm⟩

namespace Ready
variable (ok : Ready W rx A hh b)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {Y : ℤ → Piece (n+1) → Labels (n+1)} {es : Rows}
local notation "𝕁" => Assembly.Discount.levels L rx
local notation "ℱ" => family (𝕁) A hh hc hT
local notation "𝔹" => cart (𝕁) A hh W
local notation "ℵ" => Quotient.additions (𝕁) A hh hT W hc Y (𝔹)

include ok

theorem standing_iff (vY : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (ed : Copies ((ℱ).edited Y) es) (u v : Fin (n+1)) :
    standing b es (u.val,v.val) = true ↔
      s(u,v) ∈ Quotient.fixed (𝕁) A hh hT W hc Y := by
  simp only [standing,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,ed.mirror u v,Multiset.mem_toFinset,ok.removed_spec hT u v,
    Quotient.fixed,mem_filter,mem_sdiff,plain_mem]
  by_cases hit : s(u,v) ∈ (ℱ).edited Y
  · have ne := mt Sym2.mk_isDiag_iff.mpr (vY.loopless hT hit)
    simp only [ok.safe_iff hc hT ne,ok.renewed_iff ne,and_assoc]
  simp [hit]

theorem extra_iff (stock : Due.Stock (𝕁) A hh (Due.entries b.1.1))
    (vY : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (ed : Copies ((ℱ).edited Y) es) (u v : Fin (n+1)) :
    includeExtra b es (u.val,v.val) = true ↔
      s(u,v) ∈ (ℵ).filter (fun e => ¬e.IsDiag ∧ ¬localLow (ℱ) e ∧ ¬potential (𝕁) A h e) := by
  simp only [includeExtra,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,ok.standing_iff hc hT vY ed u v,ok.supplement_spec u v,decide_eq_true_eq,
    ← Fin.ext_iff,possible_spec stock u v,mem_filter,Sym2.mk_isDiag_iff,Quotient.additions,mem_union]
  by_cases ne : u = v
  · simp [ne]
  rw [ok.safe_iff hc hT ne]

theorem extras_spec (stock : Due.Stock (𝕁) A hh (Due.entries b.1.1))
    (vY : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (ed : Copies ((ℱ).edited Y) es) :
    Copies (extra (𝕁) A hh hc hT (ℵ).val) (extras b es) := by
  rw [extras,ok.good.count,Assembly.Discount.Cutoff.extra,←filter_val]
  apply Exterior.Code.Ordered.copies
  apply Exterior.Code.ordered_filter
  · intro e
    obtain ⟨u,v,eq,code⟩ := Exterior.Code.names_code e
    rw [code,eq]
    exact ok.extra_iff hc hT stock vY ed u v
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩

theorem core_of_stock (stock : Due.Stock (𝕁) A hh (Due.entries b.1.1))
    (vY : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (ed : Copies ((ℱ).edited Y) es)
    (spokes : Copies (forestEdges (𝕁) A hh) (b.1.2.map fun y => y.2.2)) :
    Copies (initial (𝕁) A hh hc hT Y (ℵ).val) (core b es) :=
  ((ok.retained_spec hc hT vY ed).append (ok.extras_spec hc hT stock vY ed)).append spokes

omit ok in
theorem core_spec (full : ∀ R, (L.localPlan R).Full)
    (ready : Ready W rx (board L rx full) hh b)
    (vY : Assembly.Discount.Cutoff.Valid (family (𝕁) (board L rx full) hh hc hT) Y)
    (ed : Copies ((family (𝕁) (board L rx full) hh hc hT).edited Y) es)
    (spokes : Copies (forestEdges (𝕁) (board L rx full) hh) (b.1.2.map fun y => y.2.2)) :
    let A := board L rx full
    Copies (initial (𝕁) A hh hc hT Y
      (Quotient.additions (𝕁) A hh hT W hc Y (cart (𝕁) A hh W)).val) (core b es) :=
  ready.core_of_stock hc hT (Due.entries_spec ready.good hc full hh ready.sim) vY ed spokes

end Ready
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.core_spec
