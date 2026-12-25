import CloudWallSeparation
import CloudWallEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Detecting the exceptional third final component -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Assembly
open Bands Bands.Residual Bands.Schedules Flex Flex.Measure SmallCut
open Assembly.Discount.Cutoff Manuscript.Sparse Manuscript.Sparse.Shore
open scoped Classical
set_option maxHeartbeats 1760000
set_option maxRecDepth 9800

def connected (g : Evaluation) (A B : Cell) :=
  listedIn g.1.1.1 (access g.1 g.2.2.2 A) B

def third (g : Evaluation) (a : Arc) (B : Cell) :=
  !(connected g a.1 B) && !(connected g a.2 B)

def unusual (g : Evaluation) (a : Arc) (C : Cells) :=
  sees C (third g a)

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {A B : Cell}
    {a : Arc} {C : Cells}

theorem connected_iff (h : Snapshot L i g)
    (ha : members (n+1) A ∈ (L.localPlan (L.site i)).final)
    (hb : members (n+1) B ∈ (L.localPlan (L.site i)).final) :
    connected g A B = true ↔
      Triangle.finalKey L (L.site i) (members (n+1) A) =
        Triangle.finalKey L (L.site i) (members (n+1) B) := by
  have hg : g.1 = ((n+1,g.1.1.2.1,g.1.1.2.2),g.1.2) :=
    congrArg (fun m => ((m,g.1.1.2),g.1.2)) h.size
  have final : reads (n+1) g.2.2.2 = (L.localPlan (L.site i)).final := h.final
  have inside : members (n+1) A ∈ reads (n+1) g.2.2.2 := final.symm ▸ ha
  rw [connected,h.size,hg,listedIn_iff,← reads_iff,h.ctx.access_iff inside,final]
  constructor
  · intro he
    exact cluster_eq (mem_cluster.mpr ⟨hb,he⟩)
  intro he
  have hm : members (n+1) B ∈ Triangle.finalKey L (L.site i) (members (n+1) A) := by
    rw [he]
    exact cluster_self _ hb
  exact (mem_cluster.mp hm).2

theorem unusual_iff (h : Snapshot L i g)
    (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (left : members (n+1) a.1 = X.A) (right : members (n+1) a.2 = Y.A)
    (data : reads (n+1) C = Triangle.contacts L i) :
    unusual g a C = true ↔ exception L i := by
  have first : members (n+1) a.1 ∈ (L.localPlan (L.site i)).final := by
    rw [left];exact (mem_filter.mp X.final).2
  have second : members (n+1) a.2 ∈ (L.localPlan (L.site i)).final := by
    rw [right];exact (mem_filter.mp Y.final).2
  have cmp (B : Cell) (hb : B ∈ C) :
      third g a B = true ↔
        Triangle.finalKey L (L.site i) X.A ≠ Triangle.finalKey L (L.site i) (members (n+1) B) ∧
        Triangle.finalKey L (L.site i) Y.A ≠ Triangle.finalKey L (L.site i) (members (n+1) B) := by
    have hit : members (n+1) B ∈ Triangle.contacts L i :=
      data ▸ (show members (n+1) B ∈ reads (n+1) C from reads_iff.mpr ⟨B,hb,rfl⟩)
    have last := Triangle.stays hit
    simp only [third,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
      connected_iff h first last,connected_iff h second last,left,right,ne_eq]
  rw [unusual,sees_iff,exception,Triangle.Exceptional,← data]
  constructor
  · rintro ⟨B,hb,yes⟩
    exact ⟨X,Y,_,reads_iff.mpr ⟨B,hb,rfl⟩,(cmp B hb).mp yes⟩
  rintro ⟨U,V,Z,hz,both⟩
  obtain ⟨B,hb,rfl⟩ := reads_iff.mp hz
  rw [same_anchor far full (mem_insert_self ..) U X,
    same_anchor far full (mem_insert_of_mem (mem_singleton_self _)) V Y] at both
  exact ⟨B,hb,(cmp B hb).mpr both⟩
end

section
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encList encPair encNat listedIn access
abbrev pairArg := encPair evaluationCode sidesCode
abbrev queryArg := encPair pairArg nodeCode

theorem connected_poly : ComputableInPolyTime
    (fun p : Evaluation × Arc => connected p.1 p.2.1 p.2.2)
    pairArg encBool := by
  have g := fst evaluationCode sidesCode
  have a := snd evaluationCode sidesCode
  have t := access_poly.comp ((g.fst'.prod g.snd'.snd'.snd').prod a.fst')
  exact listedIn_poly.comp ((g.fst'.fst'.fst'.prod t).prod a.snd')

theorem third_poly : ComputableInPolyTime
    (fun p : (Evaluation × Arc) × Cell => third p.1.1 p.1.2 p.2)
    queryArg encBool := by
  have t := fst pairArg nodeCode
  have u := snd pairArg nodeCode
  have left := connected_poly.comp (t.fst'.prod (t.snd'.fst'.prod u))
  have right := connected_poly.comp (t.fst'.prod (t.snd'.snd'.prod u))
  exact bool_and' (bool_not.comp left) (bool_not.comp right)

theorem unusual_poly : ComputableInPolyTime
    (fun p : (Evaluation × Arc) × Cells => unusual p.1.1 p.1.2 p.2)
    (encPair pairArg nodesCode) encBool :=
  seesWith third_poly (fst pairArg nodesCode) (snd pairArg nodesCode)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.unusual_iff
#print axioms Reservations.Paper.Due.unusual_poly
