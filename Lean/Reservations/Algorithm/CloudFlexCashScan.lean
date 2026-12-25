import CloudFlexCashBest
import CloudKeepMarket
import CloudBlockWire
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Sorted scan and labeled output for the fully tracked candidate -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Bands Region.Schedule SmallCut Flex Flex.Measure Cable Attach
set_option maxHeartbeats 2650000
set_option maxRecDepth 11300

abbrev Line := Arc × Index × ℚ
def key (z : Tender) (p : Index) := (0:ℚ) - value (offered z p)
def job (z : Tender) := packet (vertices z.1) (key z) (graph z.1) [] []
def picked (z : Tender) := (Attach.run (job z)).filter increasing
def line (z : Tender) (p : Index) : Line :=
  (arc z.1 p,choice (offered z p),value (offered z p))
def printTree (z : Tender) := (picked z).map (line z)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {P : List Location} {M : Ledger}
    {σ : Equiv.Perm (Fin q.final.card)}
    {e : Label q.final.card} {T : Labels q.final.card}
    {l : Label q.final.card → Label n} {D : List Line}

local notation "ℍ" => ((((n,cs,xs),s),F),P)
local notation "ℤ₁" => (ℍ,M)

structure NamesLine (S : q.PriceSeed) (e : Label q.final.card) (r : Line) (b : Label n) : Prop where
  label : b ∈ labels q.U e
  smallest : charge S b = least S e
  ends : ∃ i j, e = s(i,j) ∧ members n r.1.1 = q.U i ∧ members n r.1.2 = q.U j
  names : Cable.Names b r.2.1
  amount : (r.2.2 : ℝ) = charge S b

def Listed (S : q.PriceSeed) (T : Labels q.final.card) (l : Label q.final.card → Label n)
    (D : List Line) : Prop :=
  ∃ (I : List (Label q.final.card)) (f : Label q.final.card → Line), I.Nodup ∧ I.toFinset = T ∧
    D = I.map f ∧ ∀ e ∈ T, NamesLine S e (f e) (l e)

theorem key_spec (h : Info S ℍ M σ) : Priced σ q.F (Cash.score S) (key ℤ₁) := by
  intro i j he
  obtain ⟨u,v,_,_,_,eq⟩ := choice_spec (seen_sale h he)
  rw [key,Rat.cast_sub,Rat.cast_zero,zero_sub,eq,Cash.score]

theorem line_spec (h : Info S ℍ M σ) {i j : Fin q.final.card} (he : s(σ i,σ j) ∈ q.F) :
    ∃ b, NamesLine S s(σ i,σ j) (line ℤ₁ (i.val,j.val)) b := by
  obtain ⟨a,b,eq,hit,lo,price⟩ := choice_spec (seen_sale h he)
  exact ⟨s(a,b),hit,lo,⟨σ i,σ j,rfl,h.ids.names i,h.ids.names j⟩,
    ⟨a,b,rfl,eq⟩,price.trans lo.symm⟩

theorem picked_spec (h : Info S ℍ M σ) :
    ∃ T, Priority T q.F ∅ ∅ (Cash.score S) ∧ Enumerates (picked ℤ₁) σ T := by
  obtain ⟨rows,bd⟩ := h.ids.rows h.status
  have nil : Cable.Records (encoded σ (∅ : Labels q.final.card)) [] := by
    intro a b
    simp [encoded_edge]
  obtain ⟨Y,fit,eq⟩ := packet_result (key_spec h) q.F_sub (empty_subset _) Subset.rfl
    rows bd nil nil h.ids.size
  refine ⟨Y,fit,?_⟩
  rw [picked,job,eq]
  exact ⟨fun _ hm => rows_bounds (List.mem_filter.mp hm).1,fun a b => by
    rw [List.mem_filter,write_spec,encoded_edge,increasing,decide_eq_true_eq];rfl,
    (rows_nodup _).filter _⟩

theorem printTree_spec (h : Info S ℍ M σ) :
    ∃ T l, Cash.Optimal S T l ∧ Listed S T l (printTree ℤ₁) := by
  obtain ⟨Y,fit,enum⟩ := picked_spec h
  let τ := Equiv.ofBijective (toEdge enum)
    ⟨toEdge_inj enum,toEdge_surj enum (fit.tree.sub.trans q.F_sub)⟩
  let I := (picked ℤ₁).attach.map (fun a => (τ a).val)
  let f := fun e => if h : e ∈ Y then line ℤ₁ (τ.symm ⟨e,h⟩).val else default
  have same (a) : f (τ a).val = line ℤ₁ a.val := by
    simp only [f,dite_eq_left (τ a).property,τ.symm_apply_apply]
  have good (e) (he : e ∈ Y) : ∃ b, NamesLine S e (f e) b := by
    change ∃ b, NamesLine S (⟨e,he⟩ : ↥Y).val (f (⟨e,he⟩ : ↥Y).val) b
    obtain ⟨a,eq⟩ := τ.surjective ⟨e,he⟩
    rw [← eq,same]
    exact line_spec h (fit.tree.sub (fromPair_spec enum a).1)
  obtain ⟨a,_⟩ := R.upper.nonempty
  let : Nonempty (Label n) := ⟨s(a,a)⟩
  choose! l hl using good
  refine ⟨Y,l,⟨fit,fun e he => ⟨(hl e he).label,(hl e he).smallest⟩⟩,I,f,?_,?_,?_,hl⟩
  · exact enum.clean.attach.map (Subtype.val_injective.comp τ.injective)
  · ext e
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (τ a).property
    intro he
    exact ⟨τ.symm ⟨e,he⟩,List.mem_attach _ _,congrArg Subtype.val (τ.apply_symm_apply ⟨e,he⟩)⟩
  · change _ = ((picked ℤ₁).attach.map (fun a => (τ a).val)).map f
    have away : f ∘ (fun a => (τ a).val) = line ℤ₁ ∘ Subtype.val := funext same
    rw [printTree,List.map_map,away,← List.map_map,List.attach_map_subtype_val]

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.printTree_spec

