import CloudKeepMarket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The actual price run represented by the list of winning labels -/
noncomputable section
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Classical Laminar RecursiveTSP RecursiveTSP.Price Grid
open Bands Region.Schedule SmallCut Flex Flex.Measure SimpleGraph Cable Attach
open Paths.Search
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A : q.BlockTrees} {S : q.PriceSeed}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {P : List Location} {M : Ledger}
    {C : ChildTrees d} {D : Sides} {σ : Equiv.Perm (Fin q.final.card)}

local notation "ℍ" => ((((n,cs,xs),s),F),P)
local notation "ℤ₁" => (ℍ,M)

def Good (S : q.PriceSeed) (e : Label q.final.card) (w : Row) (b : Label n) :=
  b ∈ labels q.U e ∧ (∀ a ∈ labels q.U e, target S e b ≤ target S e a) ∧
  (∃ i j : Fin q.final.card, e = s(i,j) ∧
    members n w.1.1.1 = q.U i ∧ members n w.1.1.2 = q.U j) ∧
  (∃ i j : Fin n, w.1.2 = (i.val,j.val) ∧ b = s(i,j)) ∧
  (w.2.1.1 = true ↔ e ∈ q.heavyEdges) ∧ (w.2.1.2 = true ↔ e ∈ q.largeBridges) ∧
  (w.2.2 : ℝ) = S.book.rate q.prescribedPool paperStop e

theorem file_spec (h : Info S ℍ M σ) {i j : Fin q.final.card} (he : s(σ i,σ j) ∈ q.F) :
    ∃ b, Good S s(σ i,σ j) (file ℤ₁ (i.val,j.val)) b := by
  let k : Index := (i.val,j.val)
  have marked : (heavy ℍ (arc ℍ k) || bridge ℍ k) = true ↔ s(σ i,σ j) ∈ q.prescribedPool := by
    rw [Bool.or_eq_true,seen_heavy (i:=i) (j:=j) h,seen_bridge h he,prescribedPool,mem_union]
  obtain ⟨u,v,eq,ok,lo⟩ := (seen_sale h he).buy_spec marked
  refine ⟨s(u,v),ok,lo,⟨σ i,σ j,rfl,h.ids.names i,h.ids.names j⟩,
    ⟨u,v,eq,rfl⟩,seen_heavy h,seen_bridge h he,?_⟩
  change ((if heavy ℍ (arc ℍ k) then 0 else discount ℤ₁ k : ℚ) : ℝ) = _
  by_cases hg : s(σ i,σ j) ∈ q.heavyEdges
  · rw [ite_eq_left ((seen_heavy h).mpr hg),Rat.cast_zero,Book.rate,prescribedPool,ite_eq_left (mem_union_left _ hg)]
  rw [ite_eq_right (mt (seen_heavy h).mp hg),seen_discount h he]
  simp only [Book.rate,prescribedPool,mem_union,hg,false_or]

theorem emit_spec (h : Info S ℍ M σ) (hd : ReadsTree C D) (sub : A.lift ⊆ C.tree R)
    (hx : x ∈ subtourLP n) (full : q.Full) (ha : A.Priority) :
    ∃ B : q.BlockTrees, ∃ L : PriceRun S B, (∀ J ∈ q.blocks.blocks, B.locked J = A.locked J) ∧
      L.Bound ∧ Describes L (emit (ℤ₁,D)) := by
  obtain ⟨Y,fit,enum⟩ := scan_output h hd sub
  let τ := Equiv.ofBijective (toEdge enum)
    ⟨toEdge_inj enum,toEdge_surj enum (fit.tree.sub.trans q.F_sub)⟩
  let I := (selected (ℤ₁,D)).attach.map (fun a => (τ a).val)
  let f := fun e => if h : e ∈ Y then file ℤ₁ (τ.symm ⟨e,h⟩).val
    else ((([],[]),(0,0)),(false,false),(0:ℚ))
  have same (a) : f (τ a).val = file ℤ₁ a.val := by
    simp only [f,dite_eq_left (τ a).property,τ.symm_apply_apply]
  have good (e) (he : e ∈ Y) : ∃ b, Good S e (f e) b := by
    change ∃ b, Good S (⟨e,he⟩ : ↥Y).val (f (⟨e,he⟩ : ↥Y).val) b
    obtain ⟨a,eq⟩ := τ.surjective ⟨e,he⟩
    rw [← eq,same]
    exact file_spec h (fit.tree.sub (fromPair_spec enum a).1)
  obtain ⟨a,_⟩ := R.upper.nonempty
  let : Nonempty (Label n) := ⟨s(a,a)⟩
  choose! l hl using good
  have pick : Bought Y S l := fun e he => ⟨(hl e he).1,(hl e he).2.1⟩
  obtain ⟨B,L,tree,choice,bound,lock,eq⟩ := read_search hx full ha fit pick
  refine ⟨B,L,lock,bound,I,f,?_,?_,?_,?_⟩
  · exact enum.clean.attach.map (Subtype.val_injective.comp τ.injective)
  · rw [tree]
    ext e
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (τ a).property
    intro he
    exact ⟨τ.symm ⟨e,he⟩,List.mem_attach _ _,congrArg Subtype.val (τ.apply_symm_apply ⟨e,he⟩)⟩
  · change _ = ((selected (ℤ₁,D)).attach.map (fun a => (τ a).val)).map f
    have away : f ∘ (fun a => (τ a).val) = file ℤ₁ ∘ Subtype.val := funext same
    rw [emit,List.map_map,away,← List.map_map,List.attach_map_subtype_val]
  intro e he
  have mem : e ∈ Y := tree ▸ he
  obtain ⟨_,_,ends,label,heavy,bridge,price⟩ := hl e mem
  refine ⟨ends,?_,heavy,bridge,price.trans (fixed_price eq mem).symm⟩
  rw [choice]
  exact label

end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.emit_spec
