import CloudJointMateGroveTime
import CloudJointMateTime
import CloudWallStageTime
import CloudWallTrial
import Reservations.SpokeAdvancePriority
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The exact integer and endpoint priorities for deciding ordinary labels -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
open PriorityRefund OldRows


def price (s : Sample) := s.1.2.1 / Column.mu

def amount (a : Program) (e : Index) :=
  edgeEntry a.1.1.1 a.1.1.2.1 e.1 e.2

def billed (a : Program) (e : Index) (s : Sample) :=
  chargedHere (OldRows.sequence a.2) s (price s) (amount a e) e

def time (a : Program) (e : Index) :=
  (((OldRows.sequence a.2).filter (billed a e)).map (fun s => s.1.1.1+1)).getD 0 0

def firstLabels (a : Program) := mirror ((OldRows.sequence a.2).map fun s => s.2.2.1)
def secondLabels (a : Program) := mirror ((OldRows.sequence a.2).map fun s => s.2.2.2.1)

def rank (a : Program) (e : Index) :=
  3 * time a e + if (firstLabels a).contains e then 0 else
    if (secondLabels a).contains e then 1 else 2

def directed (e : Index) := (min e.1 e.2,max e.1 e.2)

def precedes (a : Program) (e f : Index) :=
  decide (rank a f < rank a e) ||
  (decide (rank a f = rank a e) && (decide ((directed f).1 < (directed e).1) ||
    (decide ((directed f).1 = (directed e).1) && decide ((directed f).2 < (directed e).2))))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}


theorem price_eq (hs : At W (OldRows.code L) i s) : (price s:ℝ) = L.price i := by
  rw [price,Rat.cast_div,hs.price,topPrice,d.upper]
  change _ = d.s (L.site i).level
  exact mul_div_cancel_left₀ _ (by norm_num [Column.mu,Column.rho])

theorem amount_eq (ok : Good W a) (u v : Fin (n+1)) :
    (amount a (u.val,v.val):ℝ) = c s(u,v) := by
  rw [amount,ok.count,← ok.cost,edgeVec_mk]

theorem billed_iff (ok : Good W a) (hs : At W (OldRows.code L) i s)
    (ne : u ≠ v) :
    billed a (u.val,v.val) s = true ↔ L.stage s(u,v) = i.val + 1 := by
  rw [billed,ok.table.listing.charged_iff hs u v ne (price_eq hs) (amount_eq ok u v),
    allBills,mem_filter,and_iff_right]
  simp [TSPGap.edgeFinset,ne]

theorem time_eq (ok : Good W a) (ne : u ≠ v) :
    time a (u.val,v.val) = L.stage s(u,v) := by
  let ks := ((OldRows.sequence a.2).filter (billed a (u.val,v.val))).map (fun s => s.1.1.1+1)
  obtain ⟨g,eq,hg⟩ := ok.table.listing.listing
  have mem (k : ℕ) : k ∈ ks ↔ ∃ i : Fin L.m, L.stage s(u,v) = i.val+1 ∧ i.val+1 = k := by
    rw [show ks = _ from rfl,List.mem_map]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨hit,active⟩ := List.mem_filter.mp hs
      rw [eq] at hit
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
      exact ⟨i,(billed_iff ok (hg i) ne).mp active,by rw [(hg i).rank]⟩
    rintro ⟨i,stage,rfl⟩
    refine ⟨g i,List.mem_filter.mpr ⟨?_,(billed_iff ok (hg i) ne).mpr stage⟩,by rw [(hg i).rank]⟩
    rw [eq]
    exact List.mem_map_of_mem (List.mem_finRange _)
  change ks.getD 0 0 = _
  revert mem
  cases ks with
  | nil =>
    intro mem
    rcases L.stage_cases s(u,v) with h|⟨i,h⟩
    · exact h.symm
    exact absurd ((mem _).mpr ⟨i,h,rfl⟩) (List.not_mem_nil)
  | cons k ks =>
    intro mem
    obtain ⟨i,stage,rfl⟩ := (mem k).mp List.mem_cons_self
    exact stage.symm

theorem mirror_exists (es : Rows) (u v : Fin (n+1)) :
    (u.val,v.val) ∈ mirror es ↔ ∃ p ∈ es, (u.val,v.val) ∈ [p,p.swap] := by
  simp only [mirror,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨?_,?_⟩
  · rintro (h|⟨p,hp,eq⟩)
    · exact ⟨_,h,.inl rfl⟩
    exact ⟨p,hp,.inr eq.symm⟩
  rintro ⟨p,hp,eq|eq⟩
  · exact .inl (eq.symm ▸ hp)
  exact .inr ⟨p,hp,eq.symm⟩

theorem mates_iff (ok : Good W a) (u v : Fin (n+1)) :
    ((u.val,v.val) ∈ firstLabels a ↔ ∃ i, W.plan.a i = s(u,v)) ∧
    ((u.val,v.val) ∈ secondLabels a ↔ ∃ i, W.plan.b i = s(u,v)) := by
  obtain ⟨g,eq,hg⟩ := ok.table.listing.listing
  simp only [firstLabels,secondLabels,mirror_exists,eq,List.map_map,List.mem_map,
    List.mem_finRange,true_and,Function.comp_apply]
  constructor
  · constructor
    · rintro ⟨_,⟨i,rfl⟩,hit⟩
      exact ⟨i,((named_iff (hg i).link u v).mp hit).symm⟩
    rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,(named_iff (hg i).link u v).mpr h.symm⟩
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hit⟩
    exact ⟨i,((named_iff (hg i).mate u v).mp hit).symm⟩
  rintro ⟨i,h⟩
  exact ⟨_,⟨i,rfl⟩,(named_iff (hg i).mate u v).mpr h.symm⟩

theorem rank_eq (ok : Good W a) (ne : u ≠ v) :
    rank a (u.val,v.val) = PriorityRefund.index W s(u,v) := by
  simp only [rank,PriorityRefund.index,time_eq ok ne,List.contains_iff_mem,
    (mates_iff ok u v).1,(mates_iff ok u v).2]

theorem precedes_iff (ok : Good W a) (ne : u ≠ v) {x y : Fin (n+1)} (ne' : x ≠ y) :
    precedes a (u.val,v.val) (x.val,y.val) = true ↔ orderKey W s(x,y) < orderKey W s(u,v) := by
  simp only [precedes,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,rank_eq ok ne,
    rank_eq ok ne',orderKey,Prod.Lex.lt_iff,ofLex_toLex]
  change _ ↔ _ ∨ (_ ∧ (min x y < min u v ∨ (min x y = min u v ∧ max x y < max u v)))
  simp only [Fin.ext_iff,Fin.lt_def,Fin.val_min,Fin.val_max,directed]

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.precedes_iff
