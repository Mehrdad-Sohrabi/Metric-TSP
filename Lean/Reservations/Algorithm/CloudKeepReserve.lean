import CloudKeepAllocate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Direction reservations for all the computed blocks

The funding assignment is a proof witness. Only the tests themselves
enter the script of the response algorithm.
-/
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 3100000
set_option maxRecDepth 9900
set_option quotPrecheck false

def sectionAt (H : History) (rows : List Row) (r : Row) : Block :=
  let K := district H.1 r.1.1
  let T := branches H.1.1.1.1 K rows
  (K,T,tests H K T)

def divide (H : History) (rows : List Row) :=
  (delegates H.1 rows).map (sectionAt H rows)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F K : Cells} {L : List Location}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {rows : List Row}
local notation "h₀" => ((((n,cs,xs),s),F),L)
local notation "H₀" => (B.heavy J)
local notation "T₀" => (q.portion P.tree J)

def Division (P : PriceRun S B) (A : RegionalDirections B P.tree) (V : List Block) :=
  ∃ (I : List (Finset (Piece n))) (f : Finset (Piece n) → Block),
    I.Nodup ∧ I.toFinset = q.blocks.blocks ∧ V = I.map f ∧
    ∀ J ∈ q.blocks.blocks, Named P A J (f J)

theorem fund_directions (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (D : q.HeavyDirections J H₀ T₀) (sat : D.Saturated) :
    ∃ b : q.OrientedBlock J H₀ T₀, b.dirs = D ∧ Nonempty (b.Payers S.book) ∧
      b.bypass = J ∧ (q.relevant J → (q.terminals J).card = 2 → b.group = D.untested) := by
  have hb := (mem_filter.mp hj).1
  have h := P.order.priority hx hq J hb
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have hs : B.fixed ⊆ P.tree := subset_union_left.trans P.contains
  by_cases hm : q.relevant J ∧ (q.terminals J).card = 2
  · obtain ⟨A⟩ := q.two_pairing hm.1 hm.2 h (q.portion_forest ht hb)
      (B.fixed_on hs hb) D sat
    exact ⟨A.applyTo hj h.1 (fun _ => ∅) J,rfl,⟨A.funding hx hq hj (P.order J hb) _ _⟩,
      rfl,fun _ _ => rfl⟩
  refine ⟨OrientedBlock.plain D (fun _ => ∅) J,rfl,⟨OrientedBlock.no_groups ?_⟩,
    rfl,fun h₁ h₂ => (hm ⟨h₁,h₂⟩).elim⟩
  simp [OrientedBlock.groupEdges,OrientedBlock.plain,HeavyDirections.grouped]

theorem divide_spec (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : Context R cs xs s) (hf : reads n F = q.final) (hl : StepsFor q L)
    (hT : Describes P rows) :
    ∃ A : RegionalDirections B P.tree, A.funded S.book ∧ A.Saturated ∧ A.AllShares ∧
      A.Parallel ∧ Division P A (divide h₀ rows) := by
  obtain ⟨I,f,nd,eq,lab,ok⟩ := delegates_spec h hf hT
  let K := fun J => district h₀.1 (f J).1.1
  let T := fun J => branches n (K J) rows
  have loc (J) (hj : J ∈ q.blocks.blocks) :
      ((K J).map (members n)).Nodup ∧ reads n (K J) = J := by
    obtain ⟨e,he,hr⟩ := ok J hj
    exact location_spec h hf hr hj (mem_inter.mp he).2
  have plans (J) (hj : J ∈ q.blocks.blocks) : Plan P J (T J) := plan hT (loc J hj).2
  have ex (J) (hj : J ∈ q.cyclic) :
      ∃ b : q.OrientedBlock J (B.heavy J) (q.portion P.tree J),
        Nonempty (b.Payers S.book) ∧ b.dirs.Saturated ∧ b.bypass = J ∧
        (q.relevant J → (q.terminals J).card = 2 → b.group = b.dirs.untested) ∧
        Listed b.dirs (tests h₀ (K J) (T J)) := by
    have hb := (mem_filter.mp hj).1
    obtain ⟨D,sat,seen⟩ := allocate hx hq h hf hl (plans J hb) (loc J hb).2 hj
    obtain ⟨b,rfl,funded,sh,pa⟩ := fund_directions (P:=P) hx hq hj D sat
    exact ⟨b,funded,sat,sh,pa,seen⟩
  choose b funded sat sh pa seen using ex
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have hs : B.fixed ⊆ P.tree := subset_union_left.trans P.contains
  let A : RegionalDirections B P.tree := ⟨ht,hs,b⟩
  refine ⟨A,funded,sat,sh,fun J hj => pa J hj.1 hj,I,sectionAt h₀ rows ∘ f,nd,eq,?_,?_⟩
  · rw [divide,lab,List.map_map]
  intro J hj
  refine ⟨(loc J hj).1,(loc J hj).2,plans J hj,?_⟩
  intro U V
  by_cases hc : J ∈ q.cyclic
  · exact (seen J hc U V).trans ⟨fun hv => ⟨hc,hv⟩,fun ⟨_,hv⟩ => hv⟩
  refine iff_of_false ?_ (fun ⟨h,_⟩ => hc h)
  rintro ⟨p,hp,_⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hr
  obtain ⟨e,he,ok⟩ := (plans J hj).sound mem
  rw [fired,Bool.and_eq_true] at hit
  exact hc (cyclic_of_heavy hj ((portion_heavy hj he ok).mp hit.1))

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.divide_spec
