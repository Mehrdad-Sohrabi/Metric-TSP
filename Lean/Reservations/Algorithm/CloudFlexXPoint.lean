import CloudFlexXWitness
import CloudFlexXBranch
import CloudFlexWalkRecords
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading a unique unprotected witness from the history -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Exposure Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

def protects (H : History) (a : Arc) :=
  let v := H.1.1
  let F := H.1.2
  adjacent v a && (protectedAt v F F a &&
    !(sees H.2 (fun p => !(safeStep v a p))))

def securedAt (H : History) (U : Cell) :=
  sees H.1.2 fun A => protects H (U,A)

def recordOf (P : List Location) (g : Evaluation) : History :=
  ((g.1,g.2.2.2),records g.1.1.1 g.2.2.1 P)

def outlying (g : Evaluation) (U : Cell) :=
  listedIn g.1.1.1 g.2.1.2.1 U && outside g.1 g.2.1 U

def lone (g : Evaluation) (U : Cell) :=
  let p := g.2.1
  !(sees (p.2.1.filter (outside g.1 p)) fun V => !(equalCity g.1.1.1 V U))

def lightLoad (g : Evaluation) (U : Cell) :=
  let m := link g.1 (g.2.1.1.1,U) + link g.1 (g.2.1.1.2,U)
  decide (0 < m) && decide (m < 1)

def paidPoint (P : List Location) (g : Evaluation) (U : Cell) :=
  outlying g U && (lone g U && (!(securedAt (recordOf P g) U) && lightLoad g U))

def secondCase (g : Evaluation) :=
  narrow g.1 g.2.1 && !(primary g.1 g.2.1)

def witnessSign (P : List Location) (g : Evaluation) (K : Cells) :=
  tall g && (!(branched g K) && (secondCase g && (decide (difference g ≤ trialRate g) &&
    sees g.2.2.2 (paidPoint P g))))

noncomputable section
open scoped Classical
section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {P : List Location}
    {q : Region.Schedule R R.children} {a : Arc} {U : Cell}
local notation "rate" => ((n,cs,xs),s)
local notation "book" => ((rate,F),P)

theorem Context.protects_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) (hu : members n a.1 ∈ q.final) (ha : members n a.2 ∈ q.final) :
    protects book a = true ↔ q.Safe (members n a.1) (members n a.2) := by
  simp only [protects,Bool.and_eq_true,h.adjacent_iff]
  constructor
  · rintro ⟨e,hs,hl⟩
    have st := (h.protectedAt_iff (K:=F) (T:=F) (hf.symm ▸ ha) e).mp hs
    rw [hf] at st
    exact ⟨hu,ha,e,st,(h.history_iff hp ha e).mp hl⟩
  intro safe
  refine ⟨safe.edge,?_,(h.history_iff hp ha safe.edge).mpr safe.lost⟩
  apply (h.protectedAt_iff (K:=F) (hf.symm ▸ ha) safe.edge).mpr
  rw [hf]
  exact safe.stable

theorem Context.securedAt_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) (hu : members n U ∈ q.final) :
    securedAt book U = true ↔ ∃ A, q.Safe (members n U) A := by
  rw [securedAt,sees_iff]
  constructor
  · rintro ⟨V,hv,he⟩
    have mem : members n V ∈ q.final := hf ▸ (reads_iff.mpr ⟨V,hv,rfl⟩)
    exact ⟨_,(h.protects_iff (a:=(U,V)) hf hp hu mem).mp he⟩
  rintro ⟨A,hs⟩
  have hm := hs.anchor
  rw [← hf,reads_iff] at hm
  obtain ⟨V,hv,rfl⟩ := hm
  exact ⟨V,hv,(h.protects_iff (a:=(U,V)) hf hp hu hs.anchor).mpr hs⟩
end

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {w : Fin L.m → ℝ} {G : List Evaluation}

local notation "𝕢" => L.localPlan (L.site i)
local notation "𝕤" => L.step i
local notation "𝕣" => L.site i

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem outside_iff (U : Cell) :
    outside g.1 g.2.1 U = true ↔ members (n+1) U ∉ (𝕤).C ∧
      ∃ Y ∈ (𝕤).ends, (𝕣).graph.Adj (members (n+1) U) Y := by
  simp only [outside,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,h.inside_iff,
    Bool.or_eq_true,h.arc_adj,h.atStep.first,h.atStep.second,Region.Step.ends,
    mem_insert,mem_singleton]
  simp only [or_and_right,exists_or,exists_eq_left]

theorem outlying_iff (U : Cell) :
    outlying g U = true ↔ beyond (𝕣) (𝕤) (members (n+1) U) := by
  rw [outlying,Bool.and_eq_true,h.outside_iff,h.size,listedIn_iff,beyond,
    ← h.atStep.rest,List.mem_toFinset,List.mem_map]

theorem lone_iff (U : Cell) :
    lone g U = true ↔ ∀ B, beyond (𝕣) (𝕤) B → B = members (n+1) U := by
  change (!(sees (g.2.1.2.1.filter (outside g.1 g.2.1))
    fun V => !(equalCity g.1.1.1 V U))) = true ↔ _
  rw [all_pass]
  simp only [List.mem_filter,h.outside_iff,Bool.not_eq_true',← Bool.not_eq_true,not_not,
    h.size,equalCity_iff]
  constructor
  · rintro test B ⟨hb,ok⟩
    rw [← h.atStep.rest,List.mem_toFinset,List.mem_map] at hb
    obtain ⟨V,hv,rfl⟩ := hb
    exact test V ⟨hv,ok⟩
  rintro ok V ⟨hv,hn⟩
  refine ok _ ⟨?_,hn⟩
  rw [← h.atStep.rest,List.mem_toFinset,List.mem_map]
  exact ⟨V,hv,rfl⟩

theorem lightLoad_iff (U : Cell) :
    lightLoad g U = true ↔ 0 < (𝕣).load (𝕤) (members (n+1) U) ∧
      (𝕣).load (𝕤) (members (n+1) U) < 1 := by
  simp only [lightLoad,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_add,
    h.arc_amount,Rat.cast_zero,Rat.cast_one,h.atStep.first,h.atStep.second,Region.load]

theorem paidPoint_iff (hs : Summaries L G) {U : Cell} (hu : members (n+1) U ∈ (𝕢).final) :
    paidPoint (locations G) g U = true ↔ witnessPoint L i (members (n+1) U) := by
  have sec : securedAt (recordOf (locations G) g) U = true ↔ ∃ A, (𝕢).Safe (members (n+1) U) A := by
    have eq : g.1 = (((n+1),g.1.1.2),g.1.2) :=
      congrArg (fun m => ((m,g.1.1.2),g.1.2)) h.size
    rw [recordOf,h.size,eq]
    exact h.ctx.securedAt_iff h.final (hs.records h.children) hu
  simp only [paidPoint,Bool.and_eq_true,h.outlying_iff,h.lone_iff,h.lightLoad_iff,
    Bool.not_eq_true',← Bool.not_eq_true,sec,witnessPoint,hu,true_and]

theorem sees_point (hs : Summaries L G) :
    sees g.2.2.2 (paidPoint (locations G) g) = true ↔ ∃ U, witnessPoint L i U := by
  rw [sees_iff]
  constructor
  · rintro ⟨U,hu,ok⟩
    have hf : members (n+1) U ∈ (𝕢).final := by
      rw [← h.final,List.mem_toFinset,List.mem_map]
      exact ⟨U,hu,rfl⟩
    exact ⟨_,(h.paidPoint_iff hs hf).mp ok⟩
  rintro ⟨U,ok⟩
  have hf := ok.1
  rw [← h.final,List.mem_toFinset,List.mem_map] at hf
  obtain ⟨W,hw,rfl⟩ := hf
  exact ⟨W,hw,(h.paidPoint_iff hs ok.1).mpr ok⟩

theorem secondCase_iff : secondCase g = true ↔ (𝕤).increase (𝕣) = 1 := by
  have eq : g.1 = (((n+1),g.1.1.2),g.1.2) :=
    congrArg (fun m => ((m,g.1.1.2),g.1.2)) h.size
  rw [secondCase,Bool.and_eq_true,h.narrow_iff,Bool.not_eq_true',← Bool.not_eq_true,eq,
    h.ctx.primary_iff (L.avail i) h.atStep]
  omega

theorem witnessSign_iff (hk : reads (n+1) K = (𝕢).contributes)
    (hs : Summaries L G) (hw : WitnessDirections L w) :
    witnessSign (locations G) g K = true ↔ 0 < w i := by
  simp only [witnessSign,Bool.and_eq_true,h.tall_iff,Bool.not_eq_true',h.branched_eq hk,
    h.secondCase_iff,decide_eq_true_eq,h.near_iff,h.sees_point hs,witness_criterion hw,
    firstSecondary]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨a,b,by omega⟩,c,d,e⟩
  rintro ⟨⟨a,b,_⟩,c,d,e⟩
  exact ⟨a,b,c,d,e⟩
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.witnessSign_iff

