import CloudFlexWalk
import CloudKeepHistory
import CloudWallReward
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Read the single-exit candidates from a cluster record and the
global list of removed child cells. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Paper.Flex Paper.Flex.Measure Paper.SmallCut RecursiveTSP
open Bands Bands.Residual
open MetricTSP (edgeVec)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def linkedAll (v : Rate) (K : Cells) :=
  (K.filter fun U => !((K.filter fun V => !listedIn v.1.1 (access v K U) V).isEmpty)).isEmpty

def qualifies (v : Rate) (P : Cell) (K : Cells) (U : Cell) :=
  linkedAll v (K.filter (omitListed v.1.1 [U])) &&
    decide (border v.1 U - 2 ≤ Column.y) &&
    decide (Paper.Proposals.crossing v.1.1 v.1.2.2 U (Paper.Proposals.minus v.1.1 P) < 1)

def tested (v : Rate) (removed : Cells) (P : Cell) (K : Cells) :=
  if P.contains (v.1.1-1) then [] else
    (K.filter (omitListed v.1.1 removed)).filter (qualifies v P K)

section Proof
open scoped Classical
variable {n : ℕ} {cs xs : List ℚ} {s : ℚ} {c x : Vec n}
    {d : Bands c x} {R : d.Region} {K : Cells} {P U : Cell}
local notation "M" => members n
local notation "v" => ((n,cs,xs),s)

theorem linkedAll_iff (h : Context R cs xs s) (K : Cells) :
    linkedAll v K = true ↔ connectedOn R.graph (reads n K) := by
  have eq : linkedAll v K = true ↔
      ∀ U ∈ K, ∀ V ∈ K, listedIn n (access v K U) V = true := by
    simp only [linkedAll,List.isEmpty_iff,List.filter_eq_nil_iff,Bool.not_eq_true',
      ← Bool.not_eq_true,not_not]
  rw [eq]
  constructor
  · intro ok A hA B hB
    obtain ⟨U,hu,rfl⟩ := reads_iff.mp hA
    obtain ⟨V,hv,rfl⟩ := reads_iff.mp hB
    exact (h.access_iff hA _).mp (reads_iff.mpr ((listedIn_iff ..).mp (ok U hu V hv)))
  intro ok U hu V hv
  have hU : M U ∈ reads n K := reads_iff.mpr ⟨_,hu,rfl⟩
  have hV : M V ∈ reads n K := reads_iff.mpr ⟨_,hv,rfl⟩
  exact (listedIn_iff ..).mpr (reads_iff.mp ((h.access_iff hU _).mpr (ok _ hU _ hV)))

theorem qualifies_iff (h : Context R cs xs s) (hp : M P = R.P)
    (hk : reads n K = R.children) (U : Cell) :
    qualifies v P K U = true ↔
      connectedOn R.graph (R.children.erase (M U)) ∧
      cutSum x (M U) - 2 ≤ Incidence.paperPolicy.y ∧ R.outer (M U) < 1 := by
  have drop : reads n (K.filter (omitListed n [U])) = R.children.erase (M U) := by
    ext V
    rw [reads,omitListed_spec,mem_erase,← hk,reads]
    simp [ne_eq,and_comm,eq_comm]
  have hx : edgeVec n xs = x := h.solution
  have cap : border (n,cs,xs) U - 2 ≤ Column.y ↔
      cutSum x (M U) - 2 ≤ Incidence.paperPolicy.y := by
    change _ ↔ cutSum x (M U) - 2 ≤ (Column.y:ℝ)
    rw [← border_eq hx cs]
    norm_cast
  have outside : Paper.Proposals.crossing n xs U (Paper.Proposals.minus n P) < 1 ↔
      R.outer (M U) < 1 := by
    rw [← Rat.cast_lt (K:=ℝ),Paper.Proposals.crossing_eq,Paper.Proposals.minus_eq,
      hp,hx,Rat.cast_one]
    rfl
  simp only [qualifies,Bool.and_eq_true,decide_eq_true_eq,linkedAll_iff h,drop,cap,outside,and_assoc]

end Proof
variable {n : ℕ} {cs xs : List ℚ} {s : ℚ} {c x : Vec (n+1)}
    {d : Bands c x} {R : d.Region} {K removed : Cells} {P : Cell}
    {hx : x ∈ subtourLP (n+1)} {H : d.Schedules hx}

open scoped Classical
theorem tested_eq (h : Context R cs xs s) (hp : members (n+1) P = R.P)
    (hk : reads (n+1) K = R.children)
    (hr : ∀ U, (∃ D ∈ removed, members (n+1) D = U) ↔ U ∈ H.removals) :
    reads (n+1) (tested ((n+1,cs,xs),s) removed P K) = H.tested (members (n+1) P) := by
  have off : P.contains (n+1-1) = true ↔ Fin.last n ∈ R.P := by
    rw [←hp,mem_members,List.contains_iff_mem]
    rfl
  rw [hp,tested]
  by_cases yes : Fin.last n ∈ R.P
  · rw [ite_eq_left (off.mpr yes)]
    ext U
    have no : U ∉ H.tested R.P := fun hu => (H.tested_some hu).choose_spec.2.1 yes
    simp [reads,no]
  rw [ite_eq_right (mt off.mp yes),H.tested_eq R yes]
  let J := K.filter (omitListed (n+1) removed)
  have final : reads (n+1) J = (H.localPlan R).final := by
    ext U
    unfold J
    rw [reads,omitListed_spec,hr]
    change U ∈ reads (n+1) K ∧ _ ↔ _
    rw [hk]
    exact ⟨fun hh => Classical.byContradiction fun z => hh.2
      (H.removed_of_not_final hh.1 z),fun hh => ⟨(H.localPlan _).final_sub hh,H.final_not_removed hh⟩⟩
  ext U
  rw [reads_iff,Region.Schedule.candidates,mem_filter,←final]
  constructor
  · rintro ⟨V,hv,rfl⟩
    obtain ⟨hm,ok⟩ := List.mem_filter.mp hv
    exact ⟨reads_iff.mpr ⟨_,hm,rfl⟩,(qualifies_iff h hp hk V).mp ok⟩
  rintro ⟨hU,ok⟩
  obtain ⟨V,hv,rfl⟩ := reads_iff.mp hU
  exact ⟨V,List.mem_filter.mpr ⟨hv,(qualifies_iff h hp hk V).mpr ok⟩,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.tested_eq
