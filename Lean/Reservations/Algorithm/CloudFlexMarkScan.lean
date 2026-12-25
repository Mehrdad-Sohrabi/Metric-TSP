import CloudFlexMarkEdge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Selecting fresh path edges

Rows are the global site number, a two-orientation edge list and
the terminal component. Prefer a fresh edge crossing this component.
An arbitrary fresh edge suffices when two paths overlap.
-/
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Marker Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 9700

abbrev Strip := ℕ × Rows × City
abbrev Cache := List Strip

def passed (k : ℕ) (a : Index) (t : Strip) :=
  decide (t.1 < k) && t.2.1.contains a

def allowed (A : Cache) (t : Strip) (a : Index) :=
  t.2.1.contains a && (A.filter (passed t.1 a)).isEmpty

def choices (n : ℕ) (A : Cache) (t : Strip) :=
  (indices n).filter (allowed A t)

def unspent (n : ℕ) (A : Cache) (t : Strip) := !(choices n A t).isEmpty

def selected (n : ℕ) (A : Cache) := (A.filter (unspent n A)).map Prod.fst

def first (t : Strip) (D : Rows) :=
  ((D.filter (hit t.2.2)) ++ D).getD 0 default

def chooseAt (n : ℕ) (A : Cache) (t : Strip) := first t (choices n A t)

def lookup (A : Cache) (k : ℕ) := (A.filter fun t => decide (t.1 = k)).getD 0 default

def winner (n : ℕ) (A : Cache) (k : ℕ) := chooseAt n A (lookup A k)

def displaced (n m : ℕ) (A : Cache) := (List.range m).map (winner n A)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)} {h : ℝ}
  {R : Lifted.Portfolio W S h path} {A : Cache} {t : Strip} {i : Fin L.m}

structure ForSite (R : Lifted.Portfolio W S h path) (i : Fin L.m)
    (hi : i ∈ S) (t : Strip) : Prop where
  rank : t.1 = i.val
  links : Records (path i) t.2.1
  terminal : Side (endCell R i hi) t.2.2

structure Reads (R : Lifted.Portfolio W S h path) (A : Cache) : Prop where
  sound : ∀ t ∈ A, ∃ i, ∃ hi : i ∈ S, ForSite R i hi t
  all : ∀ i, ∀ hi : i ∈ S, ∃ t ∈ A, ForSite R i hi t

def newAt (path : Fin L.m → Labels (n+1)) (S : Finset (Fin L.m)) (i : Fin L.m)
    (e : Label (n+1)) :=
  e ∈ path i ∧ ∀ j ∈ S, j < i → e ∉ path j

namespace Reads
variable (ok : Reads R A)
include ok

theorem fresh_iff {hi : i ∈ S} (row : ForSite R i hi t) (u v : Fin (n+1)) :
    (u.val,v.val) ∈ choices (n+1) A t ↔ newAt path S i s(u,v) := by
  have seen : (u.val,v.val) ∈ indices (n+1) := (indices_iff ..).mpr ⟨u.isLt,v.isLt⟩
  rw [choices,List.mem_filter,and_iff_right seen,allowed,Bool.and_eq_true,
    List.contains_iff_mem,row.links,List.isEmpty_iff,List.filter_eq_nil_iff,newAt]
  apply and_congr_right
  intro _
  constructor
  · intro no j hj lt edge
    obtain ⟨b,hb,f⟩ := ok.all j hj
    apply no b hb
    rw [passed,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
      row.rank,f.rank,f.links]
    exact ⟨lt,edge⟩
  intro no b hb hh
  obtain ⟨j,hj,f⟩ := ok.sound b hb
  rw [passed,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    row.rank,f.rank,f.links] at hh
  exact no j hj hh.1 hh.2

theorem exists_iff {hi : i ∈ S} (row : ForSite R i hi t) :
    unspent (n+1) A t = true ↔ Adds path S i := by
  rw [unspent,Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
  constructor
  · intro ne
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨u,v⟩ := (indices_iff ..).mp (List.mem_filter.mp ha).1
    exact ⟨_,(ok.fresh_iff row ⟨a.1,u⟩ ⟨a.2,v⟩).mp ha⟩
  rintro ⟨e,he,new⟩ nil
  induction e using Sym2.ind with
  | _ u v =>
    have x := (ok.fresh_iff row u v).mpr ⟨he,new⟩
    rw [nil] at x
    exact List.not_mem_nil x

theorem selection (i : Fin L.m) :
    i.val ∈ selected (n+1) A ↔ i ∈ freshSites S path := by
  rw [selected,List.mem_map,freshSites,mem_filter]
  constructor
  · rintro ⟨t,ht,eq⟩
    obtain ⟨ht,yes⟩ := List.mem_filter.mp ht
    obtain ⟨j,hj,f⟩ := ok.sound t ht
    have same : j = i := Fin.ext (f.rank.symm.trans eq)
    exact same ▸ And.intro hj ((ok.exists_iff f).mp yes)
  rintro ⟨hi,add⟩
  obtain ⟨t,ht,f⟩ := ok.all i hi
  exact ⟨t,List.mem_filter.mpr ⟨ht,(ok.exists_iff f).mpr add⟩,f.rank⟩

theorem found (i : Fin L.m) (hi : i ∈ S) : ForSite R i hi (lookup A i.val) := by
  obtain ⟨t,ht,f⟩ := ok.all i hi
  have present : t ∈ A.filter fun b => decide (b.1 = i.val) :=
    List.mem_filter.mpr ⟨ht,decide_eq_true f.rank⟩
  obtain ⟨mem,eq⟩ := List.mem_filter.mp (Receipt.head_mem default _ present)
  obtain ⟨j,hj,g⟩ := ok.sound _ mem
  have same : j = i := Fin.ext (g.rank.symm.trans (of_decide_eq_true eq))
  subst j
  exact g

end Reads
end
end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.Reads.selection

