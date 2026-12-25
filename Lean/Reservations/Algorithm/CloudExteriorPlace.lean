import CloudExteriorStage
import CloudExteriorMaxMove
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pay each selected edit with its concrete frame. The extra two-slot
payment is realized by its own pair of tours. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 9100

def writeBundle (n : ℕ) (costs : List ℚ) (book : List Pair) (B : List Bundle)
    (u : Line) (a : Edit) : Bundle :=
  (u,a,replay n costs book B u.2.1 a.2.1)

variable {n : ℕ} {xs costs : List ℚ} {P U : Cell} {K : Cells} {s : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {T : Sample n} {i j : RootLabel n} {A : List Bundle}
  {S : Finset (Shore (n+1))} {nine swap : Bool} {g : Label (n+1)}
local notation "M" => members (n+1)
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "c" => edgeVec (n+1) costs
local notation "xvec" => edgeVec (n+1) xs
local notation "sampleCode" => ((T,i,j) : Outcome n)
local notation "C" => RegionList.proposals L T i j
local notation "bk" => decode n (responses sampleCode)
local notation "line" => ((s,P,K) : Line)
local notation "action" => act U swap (code g)

variable {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
attribute [local irreducible] decode reserve replay
theorem place (h : Snapshot T i j S C costs bk A) (sub : S ⊆ B)
    (hp : M P ∈ B) (newP : M P ∉ S) (hu : M U ∈ C (M P))
    (order : ∀ Q ∈ S, ¬ Q ⊂ M P)
    (d : Lottery G W (M P) (M U) c xvec)
    (eq : Equipped L hx sampleCode P U s bk d)
    (legal : permitted nine (Exchange.count h.run.extras (outer (M P) (M U))) d.t.L.card swap = true)
    (hg : g ∈ Exchange.inner (M P) (M U)) :
    ∃ h' : Snapshot T i j (insert (M P) S) C costs bk
        (writeBundle n costs bk A line action :: A),
      h'.run.extras = h.run.extras + addition swap g ∧
      h.paid xs nine + wages nine n xs costs bk line action ≤ h'.paid xs nine := by
  obtain ⟨e,he,first,lowcost,f,next,other⟩ :=
    choose_labels (cs:=costs) eq.old d.t.positive
  rw [first] at next
  have off : j.val ∉ internalEdges (M P) := by
    obtain ⟨w,hw,_⟩ := L.checked _ hp _ (mem_filter.mp hu).1
    rw [hw]
    exact root_outside _ _
  let V := replay n costs bk A P U
  let m := perform e f g (decide (d.t.L.card = 1)) swap V
  let lineOut := writeBundle n costs bk A line action
  let sites := L.sites T i j
  obtain ⟨traffic,holds,guard,paid,fresh⟩ :=
    layout_paid d legal (h.available_slots (decoded sampleCode) sites sub hp hu) he lowcost other hg
  have one : singleAt bk lineOut = true ↔ d.t.L.card = 1 := by
    simp [singleAt,oldAt,lineOut,writeBundle,act,eq.old.length]
  have bonus : twoPart nine d ≤
      if nine then (if singleAt bk lineOut then c e * Panel.weight xvec (M P) (M U) else 0) else 0 := by
    have hle := mul_le_mul_of_nonneg_right (d.t.floor _ he) d.valid
    simp only [twoPart,Exchange.Bid.pair,one]
    split_ifs <;> first | exact hle | exact le_rfl
  refine h.put sites sub hp newP hu order off lineOut e
    (fun p => d.t.move (m p)) (fun p => (m p).fresh)
    _ (addition swap g) (fresh_eq swap g) traffic ?_ guard ?_ fresh ?_ ?_
  · intro p hold
    exact (h.available_iff (decoded sampleCode) sites sub P U p).mp (holds p hold)
  · rw [wages_eq (o:=sampleCode) d eq.old eq.price eq.rho eq.count]
    exact (sub_le_iff_le_add.mp paid).trans (add_le_add_right bonus _)
  · intro z
    obtain ⟨del,added,hold,edge⟩ :=
      instructions (K:=K) (b:=swap) (g:=g) (V:=V) d eq.old eq.extra first next z
    exact ⟨rfl,rfl,edge,hold,del,added⟩
  · intro isOne
    exact ⟨first,unitSound d.t (one.mp isOne) he⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.place
