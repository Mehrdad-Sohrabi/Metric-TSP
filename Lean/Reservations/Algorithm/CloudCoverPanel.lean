import CloudCoverSparse
import CloudCoverExtension

/-! Explicit rows of one transportation block. The upper and lower
aggregate bounds make the equality of total flow explicit. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix SmallCut Classical TSPGap
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] {n : ℕ}

def ValidRows (v : Fin n → ℝ) (L : List Sparse) :=
  ∀ r ∈ L, satisfies v (row n r)

def amount (w : Option V) : ℤ := 2 - w.toFinset.card

def cellCap (adj : V → V → Prop) (w : Option V) (i j : V) : ℤ :=
  (if adj j i ∧ i ∉ w.toFinset then amount w else 0) +
    if i=j then 2*amount w else 0

def upSource (w : Option V) (i : V) : ℤ :=
  amount w + if i ∈ w.toFinset then amount w else 0

def upSink (w : Option V) (t j : V) : ℤ :=
  amount w + if t = j then amount w else 0

def cellTerms (arcs : C → Option (V × Option V)) (a : C → Fin n) (w : Option V) (i j : V) :=
  selected a (fun c => arcs c = some (j,some i) ∧ i ∉ w.toFinset)

def sourceTerms (arcs : C → Option (V × Option V)) (a : C → Fin n) (i : V) :=
  selected a (fun c => arcs c = some (i,none))

def allCells (z : V → V → Fin n) :=
  (univ : Finset V).toList.flatMap (fun i => addresses (z i))

def requested (w : Option V) : ℤ :=
  (Fintype.card V : ℤ) * amount w + amount w

def panelRows (adj : V → V → Prop) (arcs : C → Option (V × Option V))
    (a : C → Fin n) (w : Option V) (t : V) (z : V → V → Fin n) : List Sparse :=
  (univ : Finset V).toList.flatMap (fun i =>
    (univ : Finset V).toList.flatMap (fun j =>
    [([],[(z i j).val],0), ([(z i j).val],cellTerms arcs a w i j,cellCap adj w i j)])) ++
  (univ : Finset V).toList.map (fun i =>
    (addresses (z i),sourceTerms arcs a i,upSource w i)) ++
  (univ : Finset V).toList.map (fun j =>
    (addresses (fun i => z i j),[],upSink w t j)) ++
  [(allCells z,[],requested w),([],allCells z,-requested w)]

omit [Fintype V] in
theorem amount_eq (w : Option V) : (amount w : ℝ) = required w.toFinset := by
  simp [amount,required]

omit [Fintype V] in
theorem cell_value (v : Fin n → ℝ) (arcs : C → Option (V × Option V))
    (a : C → Fin n) (w : Option V) (i j : V) :
    total v (cellTerms arcs a w i j) = links arcs (v ∘ a) w.toFinset i j := by
  rw [cellTerms,total_selected,links]
  refine sum_congr rfl fun c _ => ?_
  rcases h : arcs c with _|⟨r,_|s⟩
  · simp [innerEdge]
  · simp [innerEdge]
  by_cases h₁ : r = j <;> by_cases h₂ : s = i <;> by_cases h₃ : i ∈ w.toFinset <;>
    simp [innerEdge,h₁,h₂,h₃]

omit [Fintype V] in
theorem source_value (v : Fin n → ℝ) (arcs : C → Option (V × Option V))
    (a : C → Fin n) (i : V) :
    total v (sourceTerms arcs a i) = roots arcs (v ∘ a) i := by
  rw [sourceTerms,total_selected,roots]
  refine sum_congr rfl fun c _ => ?_
  rcases h : arcs c with _|⟨r,_|s⟩ <;> simp [rootEdge]

theorem panel_iff (v : Fin n → ℝ) (adj : V → V → Prop) (arcs : C → Option (V × Option V))
    (a : C → Fin n) (w : Option V) (t : V) (z : V → V → Fin n) :
    ValidRows v (panelRows adj arcs a w t z) ↔
      Feeds adj arcs (v ∘ a) w t (fun i j => v (z i j)) := by
  have agg : total v (allCells z) = flowTotal (fun i j => v (z i j)) := by
    simp only [allCells,total_flat,total_addresses,flowTotal]
  have rq : (requested w:ℝ) = goal V (required w.toFinset) := by
    simp [requested,goal,amount_eq]
  have cell (i j : V) :
      v (z i j) - links arcs (v ∘ a) w.toFinset i j ≤ (cellCap adj w i j:ℝ) ↔
      v (z i j) ≤ pad (required w.toFinset) (linkCap adj arcs (v ∘ a) w.toFinset) i j := by
    rw [sub_le_iff_le_add]
    simp only [cellCap,Int.cast_add,Int.cast_ite,amount_eq,Int.cast_zero,Int.cast_mul,
      Int.cast_ofNat,pad,linkCap]
    congr 1
    ring
  have source (i : V) :
      (∑ j, v (z i j)) - roots arcs (v ∘ a) i ≤ (upSource w i:ℝ) ↔
      (∑ j, v (z i j)) ≤ left (required w.toFinset) (supply arcs (v ∘ a) w.toFinset) i := by
    rw [sub_le_iff_le_add]
    simp only [upSource,Int.cast_add,Int.cast_ite,amount_eq,Int.cast_zero,left,supply]
    congr 1
    ring
  have sink (j : V) : (upSink w t j:ℝ) = right (required w.toFinset) t j := by
    simp [upSink,right,amount_eq]
  unfold ValidRows panelRows
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Finset.mem_toList,Finset.mem_univ,forall_const,sparse_iff,total_cons,total_nil,add_zero,
    zero_sub,sub_zero,Int.cast_zero,neg_nonpos,cell_value,source_value,total_addresses,
    cell,source,sink,agg,rq,Int.cast_neg,neg_le_neg_iff]
  constructor
  · rintro ⟨⟨⟨fst,h₁⟩,h₂⟩,h₃,h₄⟩
    exact ⟨⟨fun i j => (fst i j).1,fun i j => (fst i j).2,h₁,h₂⟩,le_antisymm h₃ h₄⟩
  · rintro ⟨h,eq⟩
    exact ⟨⟨⟨fun i j => ⟨h.nonneg i j,h.le_cap i j⟩,h.row⟩,h.col⟩,eq.le,eq.ge⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.panel_iff
