import CloudSoftRoster
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The polynomial list of individually admissible directions -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

def assessment (p : History) (U V : Cell) :=
  1 - Measure.loss p.1.1 p.1.2 U - pair p.1.1.1 (U,V)

def amount (z : Sections.Panel) (U : Cell) :=
  let K := z.2.1.filter fun V => Sections.aim (z,U,V)
  ((distinctCells z.1.1.1.1.1 K).map fun V => max 0 (assessment z.1 U V)).sum

def surcharge (v : Rate) (F : Cells) (U : Cell) :=
  ((distinctCells v.1.1 F).map fun V => Measure.charged v (U,V)).sum

def accepted (v : Rate) (F mask : Cells) (es : Cable.Rows) (U : Cell) (w : ℚ) :=
  !(Cable.odd U es) && (F.isEmpty ||
    (!(listedIn v.1.1 mask U) && decide (surcharge v F U < w)))

def available (z : Sections.Panel) (F mask : Cells) (es : Cable.Rows) (a : Item) :=
  let r := (z,a.1,a.2.1)
  let w := assessment z.1 a.1 a.2.1
  Sections.aim r && (Sections.admits r a.2.2 &&
    (decide (amount z a.1 = w) && accepted z.1.1.1 F mask es a.1 w))

def triples (K : Cells) : List Item := K.product (K.product K)

def pool (z : Sections.Panel) (F mask : Cells) (es : Cable.Rows) :=
  (triples z.2.1).filter (available z F mask es)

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

def Admitted (q : Region.Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (G : Edges n) (F mask : Finset (Piece n)) (U : Piece n) :=
  Even (crossings U G) ∧ (F = ∅ ∨ (U ∉ mask ∧
    (∑ V ∈ F, q.bond q.F U V) < q.prize H J U))

theorem assessment_eq (h : Context R cs xs s) (hd : reads n D = q.final)
    (hj : J ∈ q.blocks.blocks) (opt : M V ∈ q.options H J (M U)) :
    (assessment p₀ U V : ℝ) = q.testCredit (M U) (M V) := by
  obtain ⟨hv,ho,w,t,_⟩ := q.options_mem.mp opt
  have hu := q.ordinary_final ho
  have dis := R.children_disjoint (q.final_sub hu)
    (q.final_sub (q.blocks.sub _ hj hv)) t.flip.right.2.ne
  rw [assessment,Rat.cast_sub,Rat.cast_sub,Rat.cast_one,h.loss_eq hd hu,
    pair_eq h.solution _ (p:=(U,V)) dis,testCredit]

theorem amount_eq (h : Context R cs xs s) (hd : reads n D = q.final) (hs : StepsFor q steps)
    (m : Lines n E K (q.indexed H) J) (hj : J ∈ q.cyclic) (hu : M U ∈ J) :
    (amount r₀ U : ℝ) = q.prize H J (M U) := by
  let A := K.filter fun V => Sections.aim (r₀,U,V)
  have eq : reads n A = q.options H J (M U) := by
    ext W
    rw [reads_iff]
    constructor
    · rintro ⟨V,hv,rfl⟩
      obtain ⟨hv,ok⟩ := List.mem_filter.mp hv
      exact (Sections.aim_iff (a:=(U,V)) h hd hs m.read m.presents hj hu (m.included hv)).mp ok
    intro opt
    obtain ⟨V,hv,rfl⟩ := reads_iff.mp (m.read.symm ▸ (q.options_mem.mp opt).1)
    exact ⟨V,List.mem_filter.mpr ⟨hv,(Sections.aim_iff (a:=(U,V)) h hd hs m.read m.presents
      hj hu (m.included hv)).mpr opt⟩,rfl⟩
  refine distinct_sums A eq (fun V => max 0 (assessment p₀ U V))
    (fun V => max 0 (q.testCredit (M U) V)) (fun V hv => ?_)
  rw [Rat.cast_max,Rat.cast_zero,assessment_eq h hd (mem_filter.mp hj).1 hv]

theorem charged_eq_bond (h : Context R cs xs s) (hu : M U ∈ q.final) (hv : M V ∈ q.final) :
    (Measure.charged v₀ (U,V) : ℝ) = q.bond q.F (M U) (M V) := by
  rw [h.charged_eq _ (q.final_sub hu) (q.final_sub hv)]
  split
  · exact (q.trim_ne hu hv ‹_›).symm
  exact (ite_eq_right (mt (fun e => q.indexed_le Subset.rfl e) ‹_›)).symm

theorem surcharge_eq (h : Context R cs xs s) (sub : reads n F ⊆ q.final) (hu : M U ∈ q.final) :
    (surcharge v₀ F U : ℝ) = ∑ V ∈ reads n F, q.bond q.F (M U) V :=
  distinct_sums F rfl _ _ fun V hv => charged_eq_bond h hu (sub hv)

theorem empty_iff (n : ℕ) (F : Cells) : F.isEmpty = true ↔ reads n F = ∅ := by
  simp [reads]

theorem accepted_iff (h : Context R cs xs s) (sub : reads n F ⊆ q.final)
    (hu : M U ∈ q.final) (copies : Cable.Copies G es)
    {w : ℚ} (eq : (w:ℝ) = q.prize H J (M U)) :
    accepted v₀ F mask es U w = true ↔ Admitted q H J G (reads n F) (reads n mask) (M U) := by
  have side : Cable.Side (M U) U := fun _ => mem_members.symm
  rw [accepted,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,copies.odd_iff side,
    Nat.not_odd_iff_even,Bool.or_eq_true,empty_iff n,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,listedIn_iff,←reads_iff,decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),
    surcharge_eq h sub hu,eq]
  rfl

theorem triples_iff (K : Cells) (a : Item) :
    a ∈ triples K ↔ a.1 ∈ K ∧ a.2.1 ∈ K ∧ a.2.2 ∈ K := by
  rcases a with ⟨u,v,t⟩
  exact List.mem_product.trans (and_congr_right fun _ => List.mem_product)

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.amount_eq
#print axioms Reservations.Paper.Ribbon.accepted_iff
