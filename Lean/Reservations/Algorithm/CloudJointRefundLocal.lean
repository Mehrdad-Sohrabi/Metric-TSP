import CloudJointRefundKeep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Filtering the low occurrences and the unrepresented sites -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
open PriorityRefund OldRows


def insideWindow (b : Input) (e : Index) (s : Sample) :=
  hits b.1.1.1 s e && early b s e

def safe (b : Input) (e : Index) :=
  !((sites b.1.1.1).filter (insideWindow b e)).isEmpty

def retained (b : Input) (es : Rows) := es.filter (safe b)

def openSite (Y : Forest) (s : Sample) :=
  !((Y.map fun y => y.2.1).contains s.1.1.1)

def usual (b : Input) :=
  (OldRows.sequence b.1.1.1.2).filter (openSite b.1.2)

def renewed (b : Input) (e : Index) :=
  ((usual b).map (fun s => s.1.1.1+1)).contains (time b.1.1.1 e)

def standing (b : Input) (es : Rows) (e : Index) :=
  ((mirror es).contains e && !(safe b e)) &&
    (!((rejects b).contains e) && !(renewed b e))

def supplement (b : Input) :=
  (usual b).flatMap fun s => mirror (buy b.1.1.1 b.1.2 s).2.2.2.2.2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}

variable {rx : RationalData x} {b : Input}

attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes
  OldRows.sequence current price time Due.limit sites hits early

theorem filter_copies {n : ℕ} {G : Edges n} {es : Rows} (ok : Copies G es)
    (p : Index → Bool) (P : Label n → Prop) [DecidablePred P]
    (spec : ∀ u v : Fin n, s(u,v) ∈ G → (p (u.val,v.val) = true ↔ P s(u,v))) :
    Copies (G.filter P) (es.filter p) := by
  induction ok with
  | nil => exact .nil
  | cons u v _ ih =>
    have rest := ih (fun i j he => spec i j (Multiset.mem_cons_of_mem he))
    have cur := spec u v (Multiset.mem_cons_self ..)
    by_cases hp : P s(u,v)
    · simpa [Multiset.filter_cons,List.filter_cons,cur,hp] using Copies.cons u v rest
    simpa [Multiset.filter_cons,List.filter_cons,cur,hp] using rest

theorem open_iff {Y : Forest} (list : Listed J A hh Y) (hs : At W (OldRows.code L) i s) :
    openSite Y s = true ↔ i ∈ others J A hh := by
  rw [openSite,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,hs.rank,others,mem_compl]
  refine not_congr ?_
  rw [List.mem_map,used,mem_biUnion]
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨j,hj,_,e,he,id,_⟩ := list.sound _ hy
    exact ⟨j,hj,mem_image.mpr ⟨e,he,Fin.ext (id.trans eq)⟩⟩
  rintro ⟨j,hj,m⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp m
  obtain ⟨y,hy,_,id,_⟩ := list.complete j hj e he
  exact ⟨y,hy,id.symm⟩

namespace Ready
variable (ok : Ready W rx A hh b)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {Y : ℤ → Piece (n+1) → Labels (n+1)} {es : Rows}
include ok
local notation "𝕁" => Assembly.Discount.levels L rx
local notation "ℱ" => family (𝕁) A hh hc hT

theorem safe_iff (ne : u ≠ v) :
    safe b (u.val,v.val) = true ↔ localLow (ℱ) s(u,v) := by
  obtain ⟨sound,complete⟩ := sites_spec ok.good rx
  rw [safe,Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
  constructor
  · intro m
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ m
    obtain ⟨hit,early⟩ := List.mem_filter.mp hs
    obtain ⟨i,hj,atS⟩ := sound _ hit
    rw [insideWindow,Bool.and_eq_true,hits_iff ok.good atS,ok.early_iff atS hj ne] at early
    exact ⟨_,hj,early.1,early.2.2,early.2.1⟩
  rintro ⟨j,hj,age,low,z⟩
  obtain ⟨i,s,hs,rfl,atS⟩ := complete _ hj
  apply List.ne_nil_of_mem (a:=s)
  refine List.mem_filter.mpr ⟨hs,?_⟩
  rw [insideWindow,Bool.and_eq_true,hits_iff ok.good atS,ok.early_iff atS hj ne]
  exact ⟨age,z,low⟩

theorem retained_spec (v : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (edited : Copies ((ℱ).edited Y) es) :
    Copies (protectedLabels (ℱ) Y) (retained b es) := by
  exact filter_copies edited _ _ fun _ _ he =>
    ok.safe_iff hc hT (mt Sym2.mk_isDiag_iff.mpr (v.loopless hT he))

theorem usual_spec :
    (∀ s ∈ usual b, ∃ i ∈ others (𝕁) A hh, At W (OldRows.code L) i s) ∧
    (∀ i ∈ others (𝕁) A hh, ∃ s ∈ usual b, At W (OldRows.code L) i s) := by
  obtain ⟨g,eq,hg⟩ := ok.good.table.listing.listing
  constructor
  · intro s hs
    obtain ⟨hit,sel⟩ := List.mem_filter.mp hs
    rw [eq] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact ⟨i,(open_iff ok.listed (hg i)).mp sel,hg i⟩
  intro i hi
  refine ⟨g i,List.mem_filter.mpr ⟨?_,(open_iff ok.listed (hg i)).mpr hi⟩,hg i⟩
  rw [eq]
  exact List.mem_map_of_mem (List.mem_finRange _)

theorem renewed_iff (ne : u ≠ v) :
    renewed b (u.val,v.val) = true ↔ Quotient.renew (𝕁) A hh s(u,v) := by
  rw [renewed,List.contains_iff_mem,List.mem_map,time_eq ok.good ne]
  constructor
  · rintro ⟨s,hs,eq⟩
    obtain ⟨i,hi,atS⟩ := ok.usual_spec.1 _ hs
    exact ⟨i,hi,eq.symm.trans (congrArg (· + 1) atS.rank)⟩
  rintro ⟨i,hi,eq⟩
  obtain ⟨s,hs,atS⟩ := ok.usual_spec.2 _ hi
  exact ⟨s,hs,by rw [eq,atS.rank]⟩

theorem supplement_spec :
    Records ((others (𝕁) A hh).biUnion (cart (𝕁) A hh W).more) (supplement b) := by
  intro u v
  rw [supplement,List.mem_flatMap,mem_biUnion]
  constructor
  · rintro ⟨s,hs,m⟩
    obtain ⟨i,hi,atS⟩ := ok.usual_spec.1 _ hs
    exact ⟨i,hi,((buy_spec ok.good ok.listed atS).extras.treeRecords u v).mp m⟩
  rintro ⟨i,hi,m⟩
  obtain ⟨s,hs,atS⟩ := ok.usual_spec.2 _ hi
  exact ⟨s,hs,((buy_spec ok.good ok.listed atS).extras.treeRecords u v).mpr m⟩

end Ready
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.retained_spec
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.supplement_spec
