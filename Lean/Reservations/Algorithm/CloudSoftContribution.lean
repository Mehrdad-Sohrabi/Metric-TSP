import CloudSoftAdmissions
import CloudJointSoftEdges
import Reservations.PathSoftDecision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact value of one item under its one possible exclusion -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

def predecessor (z : Tender) (T : List Row) (a : Item) :=
  (Cash.keep z (T.filter (Desk.pairTest z.1.1.1.1.1 (a.1,a.2.2)))).2

def contribution (z : Tender) (K : Cells) (T : List Row) (F : Cells) (a : Item) (O : Cells) :=
  let v := z.1.1.1
  let targets := useLabels v K F a O
  let bill := Cash.baseFee z (Desk.backup z a.1 targets)
  predecessor z T a - bill * (1 - assessment z.1 a.1 a.2.1 + surcharge v F a.1 + surcharge v O a.1)

def marginal (z : Tender) (K : Cells) (T : List Row) (F : Cells) (a u : Item) : ℚ :=
  let v := z.1.1.1
  let t := ((v.1.1,Sections.links T),K)
  let base := contribution z K T F a []
  (if equalCity v.1.1 a.1 u.1 then base else 0) +
    if owner v t a u then contribution z K T F a [u.1] - base else 0

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {H : Labels q.final.card}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {cs xs : List ℚ} {s : ℚ} {K F : Cells} {E : List Arc}
    {a u : Item} {W : Cell} {L : List Item}
local notation "v₀" => ((n,cs,xs),s)
local notation "t₀" => ((n,E),K)
local notation "M" => members n

variable {D mask : Cells} {steps : List Location} {G : Edges n} {es : Cable.Rows}
    {U V : Cell}
local notation "p₀" => ((v₀,D),steps)
local notation "r₀" => (p₀,K,E)

variable {T : List Row} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {ledger : Ledger}
    {b₀ : q.HardChoice (q.portion P.tree J) J}
local notation "z₀" => (p₀, ledger)
local notation "links₀" => Sections.links T
local notation "trail₀" => ((n,links₀),K)

theorem predecessor_eq (hi : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ht : Sections.Plan P J T) (pr : Printed b₀ L)
    (r : b₀.Release) (ha : a ∈ L) :
    (predecessor z T a : ℝ) =
      c (P.labels (r.take (M a.1))) + P.surchargeAt (r.take (M a.1)) := by
  let e := r.take (M a.1)
  have name : Sym2.map q.U e = s(M a.1,M a.2.2) := by
    rw [pr.after _ ha]; exact (r.link _ (pr.mem ha)).2
  let test := Desk.pairTest n (a.1,a.2.2)
  have fixed : Cash.Partial P (q.portion P.tree J ∩ {e}) (T.filter test) := by
    refine (Desk.portion ht).filter test (fun i _ w hw => ?_)
    rw [mem_singleton]
    exact (Desk.pairTest_iff hw _).trans ⟨fun h => Sym2.map.injective q.U_inj (h.trans name.symm),
      fun h => h.symm ▸ name⟩
  have eq : q.portion P.tree J ∩ {e} = {e} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr (r.link _ (pr.mem ha)).1)
  rw [eq] at fixed
  rw [predecessor,sz,Cash.keep_total hi sz fixed,sum_singleton]

theorem contribution_eq (hi : Info S p₀ ledger σ)
    (ht : Sections.Plan P J T) (hk : reads n K = J)
    (hj : J ∈ q.blocks.blocks) (sub : reads n F ⊆ q.final)
    (pr : Printed b₀ L) (r : b₀.Release) (ha : a ∈ L)
    (hn : b₀.after (M a.1) ∉ reads n F) :
    (contribution z₀ K T F a (omitted v₀ trail₀ L a) : ℝ) =
      c (P.labels (r.take (M a.1))) -
        c (r.repair (reads n F) P.labels (M a.1)) *
          (1 - q.prize (q.portion P.tree J) J (M a.1) +
            (∑ X ∈ reads n F, q.bond q.F (M a.1) X) +
            ∑ W ∈ b₀.forbidden (M a.1), pairSum x (M a.1) W) +
        P.surchargeAt (r.take (M a.1)) := by
  let tree := P.atTree hj
  have m : Lines n links₀ K (q.indexed (q.portion P.tree J)) J :=
    ⟨ht.presents,hk,tree.connect,q.indexed_forest tree.forest.acyclic⟩
  have hu := pr.mem ha
  have hf := q.ordinary_final (b₀.ordinary _ hu)
  have hj' : M a.2.1 ∈ q.options (q.portion P.tree J) J (M a.1) := by
    rw [pr.before _ ha]
    exact q.options_mem.mpr ⟨(mem_erase.mp (b₀.system.interior _ hu).flip.right.1).2,
      b₀.ordinary _ hu,_,b₀.system.interior _ hu,b₀.system.direction _ hu⟩
  have credit := assessment_eq (steps:=steps) hi.status hi.final hj hj'
  rw [pr.before _ ha,← b₀.exactCredit _ hu] at credit
  have repair := (Desk.backup_eq (z:=z₀) hi rfl tree r hu hn
    (pr.selectedLabels_eq hi.status m tree ha F)).2
  have fee : (surcharge v₀ (omitted v₀ trail₀ L a) a.1 : ℝ) =
      ∑ W ∈ b₀.forbidden (M a.1), pairSum x (M a.1) W := by
    have eq := pr.omitted_eq hi.status m ha
    have sub' : reads n (omitted v₀ trail₀ L a) ⊆ q.final := by
      rw [eq]; exact fun _ hv => (q.neighbors_mem (mem_filter.mp hv).1).1
    rw [surcharge_eq hi.status sub' hf,eq]
    exact sum_congr rfl fun W hW => q.trim_ne hf
      (q.neighbors_mem (mem_filter.mp hW).1).1 (q.neighbors_mem (mem_filter.mp hW).1).2
  change (Cash.baseFee z₀ (Desk.backup z₀ a.1
    (useLabels v₀ K F a (omitted v₀ trail₀ L a))) : ℝ) = _ at repair
  simp only [contribution,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one]
  rw [predecessor_eq (z:=z₀) hi rfl ht pr r ha,repair,credit,surcharge_eq hi.status sub hf,fee]
  ring

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.contribution_eq
