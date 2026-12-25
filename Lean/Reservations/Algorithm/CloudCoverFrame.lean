import CloudCoverBoard

/-! The raw frame compiler writes precisely the sparse rows assigned
to the corresponding abstract network. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Cover Multi Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400
variable {V C : Type} [Fintype C] [Fintype V] [DecidableEq V]
  {n : ℕ} {r : V → ℕ}

theorem encodeArc_inside (hr : Function.Injective r) (e : Option (V × Option V)) (i j : V) :
    encodeArc r e = (r j+1,r i+1) ↔ e = some (j,some i) := by
  rcases e with _|⟨s,_|t⟩ <;> simp [encodeArc,code,hr.eq_iff]

theorem encodeArc_source (hr : Function.Injective r) (e : Option (V × Option V)) (i : V) :
    encodeArc r e = (r i+1,0) ↔ e = some (i,none) := by
  rcases e with _|⟨s,_|t⟩ <;> simp [encodeArc,code,hr.eq_iff]

theorem named_wall (hr : Function.Injective r) (i : V) (w : Option V) :
    r i+1 = code r w ↔ i ∈ w.toFinset := by
  rcases w with _|j <;> simp [code,hr.eq_iff]

variable (adj : V → V → Prop) (arcs : C → Option (V × Option V)) (a : C → Fin n)
    (w : Option V) (t : V) (z : V → V → Fin n)

local notation "F" => board r adj arcs a w t z

theorem named_b : b F = amount w := by
  rcases w with _|j <;> simp [b,board,code,amount] <;> norm_num

theorem named_volume : volume F = requested w := by
  rw [volume,named_b,requested]
  simp [board]

theorem named_cap (hr : Function.Injective r) (i j : V) :
    cap F (r i+1) (r j+1) = cellCap adj w i j := by
  have key : F.2.1 = code r w := rfl
  simp only [cap,List.contains_iff_mem,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne,beq_iff_eq,ne_eq,key,named_wall hr,adj_board adj arcs a w t z hr,
    Nat.add_right_cancel_iff,hr.eq_iff,named_b,cellCap]

theorem named_cell (hr : Function.Injective r) (i j : V) :
    cell F (r i+1) (r j+1) =
      [([],[(z i j).val],0), ([(z i j).val],cellTerms arcs a w i j,cellCap adj w i j)] := by
  rw [cell,findSlot_board adj arcs a w t z hr,named_cap adj arcs a w t z hr]
  simp only [board,List.flatMap_map,Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne,beq_iff_eq,ne_eq,named_wall hr,encodeArc_inside hr,cellTerms,selected]

theorem named_line (hr : Function.Injective r) (i : V) :
    line F (r i+1) = addresses (z i) := by
  have keys : F.1.1 = (univ : Finset V).toList.map (fun i => r i+1) := rfl
  simp only [line,keys,List.map_map,Function.comp_def,findSlot_board adj arcs a w t z hr,
    addresses]

theorem named_column (hr : Function.Injective r) (j : V) :
    column F (r j+1) = addresses (fun i => z i j) := by
  have keys : F.1.1 = (univ : Finset V).toList.map (fun i => r i+1) := rfl
  simp only [column,keys,List.map_map,Function.comp_def,findSlot_board adj arcs a w t z hr,
    addresses]

theorem named_source (hr : Function.Injective r) (i : V) :
    source F (r i+1) = (addresses (z i),sourceTerms arcs a i,upSource w i) := by
  rw [source,named_line adj arcs a w t z hr,named_b]
  simp only [board,List.flatMap_map,Function.comp_def,beq_iff_eq,named_wall hr,
    encodeArc_source hr,sourceTerms,selected,upSource]

theorem named_sink (hr : Function.Injective r) (j : V) :
    sink F (r j+1) = (addresses (fun i => z i j),[],upSink w t j) := by
  rw [sink,named_column adj arcs a w t z hr,named_b]
  simp only [board,upSink,beq_iff_eq,Nat.add_right_cancel_iff,hr.eq_iff]

theorem named_frame (hr : Function.Injective r) :
    frame F = panelRows adj arcs a w t z := by
  have keys : F.1.1 = (univ : Finset V).toList.map (fun i => r i+1) := rfl
  simp only [frame,entire,keys,List.map_map,List.flatMap_map,Function.comp_def,
    named_cell adj arcs a w t z hr,named_line adj arcs a w t z hr,named_source adj arcs a w t z hr,
    named_sink adj arcs a w t z hr,named_volume,panelRows,allCells]

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.named_frame
