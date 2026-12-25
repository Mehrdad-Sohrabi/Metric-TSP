import CloudCoverPanel

/-! Serialization through an arbitrary assignment of LP coordinates.
The only layout requirement for prices is that the physical columns
come first. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 2250000
set_option maxRecDepth 8000
variable {P D C : Type} {V : P → Type} [Fintype P] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {S : ∀ p, Finset (Test (V p))} {adj : ∀ p, V p → V p → Prop}
  {arcs : LocalArcs V C} {target : C → Option D}
open SmallCut
variable {n : ℕ}

def copyAddr (e : Coord V C ≃ Fin n) (i : C) := e (.inl i)

def pipeAddr (e : Coord V C ≃ Fin n) (p : P) (w : Option (V p)) (t i j : V p) :=
  e (.inr ⟨p,w,t,i,j⟩)

def directRows (a : C → Fin n) (target : C → Option D) : List Sparse :=
  (univ : Finset C).toList.map (fun i => ([],[(a i).val],0)) ++
  (univ : Finset D).toList.map (fun d =>
    ([],selected a (fun c => target c = some d),-1))

def blockRows (e : Coord V C ≃ Fin n) (adj : ∀ p, V p → V p → Prop)
    (arcs : LocalArcs V C) (target : C → Option D) : List Sparse :=
  directRows (copyAddr e) target ++
  (univ : Finset P).toList.flatMap fun p =>
    (univ : Finset (Option (V p))).toList.flatMap fun w =>
      (univ : Finset (V p)).toList.flatMap fun t =>
        panelRows (adj p) (arcs p) (copyAddr e) w t (pipeAddr e p w t)

theorem direct_iff (v : Fin n → ℝ) (a : C → Fin n) (target : C → Option D) :
    ValidRows v (directRows a target) ↔
      0 ≤ v ∘ a ∧ ∀ d : D, 1 ≤ ∑ i, (if target i = some d then (1:ℝ) else 0) * v (a i) := by
  simp only [ValidRows,directRows,List.forall_mem_append,List.forall_mem_map,Finset.mem_toList,
    mem_univ,forall_const,sparse_iff,total_cons,total_nil,add_zero,zero_sub,Int.cast_zero,
    neg_nonpos,total_selected,Int.cast_neg,Int.cast_one,neg_le_neg_iff]
  rfl

theorem block_iff (v : Fin n → ℝ) (e : Coord V C ≃ Fin n) (adj : ∀ p, V p → V p → Prop)
    (arcs : LocalArcs V C) (target : C → Option D) :
    (∀ q ∈ (blockRows e adj arcs target).map (row n), satisfies v q) ↔
      (v ∘ e) ∈ extended adj arcs target := by
  simp only [blockRows,List.forall_mem_map,List.forall_mem_append,List.forall_mem_flatMap,
    Finset.mem_toList,mem_univ,forall_const]
  change ValidRows v (directRows (copyAddr e) target) ∧
    (∀ p w t, ValidRows v (panelRows (adj p) (arcs p) (copyAddr e) w t (pipeAddr e p w t))) ↔ _
  rw [direct_iff]
  simp only [panel_iff,and_assoc]
  rfl

theorem rows_length (e : Coord V C ≃ Fin n) (adj : ∀ p, V p → V p → Prop)
    (arcs : LocalArcs V C) (target : C → Option D) :
    (blockRows e adj arcs target).length = Fintype.card C + Fintype.card D +
      ∑ p, ((Fintype.card (V p)+1) * (Fintype.card (V p) *
        ((Fintype.card (V p) * (Fintype.card (V p) * 2) +
          Fintype.card (V p) + Fintype.card (V p)) + 2))) := by
  simp [blockRows,directRows,panelRows,List.length_flatMap,Finset.sum_map_toList,add_assoc]

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.block_iff
