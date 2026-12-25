import CloudCoverAgenda

/-! Local frame invariance under arbitrary ordering of the coordinate
table and lookup of a generated transportation slot. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 1500000
set_option maxRecDepth 7700

theorem frame_eq {F G : Frame} (ha : F.1 = G.1) (hw : F.2.1 = G.2.1)
    (ht : F.2.2.1 = G.2.2.1)
    (eq : ∀ i ∈ F.1.1, ∀ j ∈ F.1.1, findSlot F i j = findSlot G i j) :
    frame F = frame G := by
  have hb : b F = b G := by rw [b,b,hw]
  have leq (i) (hi : i ∈ F.1.1) : line F i = line G i := by
    rw [line,line,←ha]
    exact List.map_congr_left (eq i hi)
  have ceq (j) (hj : j ∈ F.1.1) : column F j = column G j := by
    rw [column,column,←ha]
    exact List.map_congr_left (fun i hi => eq i hi j hj)
  have all : entire F = entire G := by
    rw [entire,entire,←ha]
    exact List.flatMap_congr leq
  have vol : volume F = volume G := by rw [volume,volume,ha,hb]
  rw [frame,frame,←ha,all,vol]
  have cell_eq : F.1.1.flatMap (fun i => F.1.1.flatMap (cell F i)) =
      F.1.1.flatMap (fun i => F.1.1.flatMap (cell G i)) := by
    apply List.flatMap_congr
    intro i hi
    apply List.flatMap_congr
    intro j hj
    simp only [cell,eq i hi j hj,ha,hw,cap,hb]
  have src_eq : F.1.1.map (source F) = F.1.1.map (source G) := by
    apply List.map_congr_left
    intro i hi
    simp only [source,leq i hi,ha,hw,hb]
  have sink_eq : F.1.1.map (sink F) = F.1.1.map (sink G) := by
    apply List.map_congr_left
    intro j hj
    simp only [sink,ceq j hj,ht,hb]
  rw [cell_eq,src_eq,sink_eq]

theorem stamped (A : Roster) (p : Node) (w t : ℕ)
    {i j : ℕ} (hi : i ∈ p.2.1) (hj : j ∈ p.2.1) :
    findSlot (stamp A p w t) i j = position A (p.1,(w,t),i,j) := by
  let L := ((stamp A p w t).2.2.2.filter (fun q => q.1 == (i,j))).map Prod.snd
  have mem (k : ℕ) : k ∈ L ↔ position A (p.1,(w,t),i,j) = k := by
    simp [L,stamp,hi,hj]
  change L.getD 0 0 = _
  cases h : L with
  | nil =>
    have hh := (mem _).mpr rfl
    simp [h] at hh
  | cons k ks => exact ((mem k).mp (by simp [h])).symm

variable {P C : Type} {V : P → Type} [Fintype C]
  [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {adj : ∀ p, V p → V p → Prop} {arcs : LocalArcs V C}
  {m n : ℕ} {a : C ≃ Fin m} {u : P → ℕ} {r : ∀ p, V p → ℕ}
  {e : Coord V C ≃ Fin n} {A : Roster}

theorem stamped_frame (hr : ∀ p, Function.Injective (r p))
    (hc : ∀ i, ordinal e i = (a i).val)
    (hp : ∀ q, (e (.inr q)).val = position A (token u r q))
    (p : P) (w : Option (V p)) (t : V p) :
    frame (stamp A (parentNode a u r adj arcs p) (code (r p) w) (r p t+1)) =
      panelRows (adj p) (arcs p) (copyAddr e) w t (pipeAddr e p w t) := by
  rw [←named_frame _ _ _ _ _ _ (hr p)]
  have copies (i : C) : (copyAddr e i).val = (a i).val := hc i
  refine frame_eq (by simp only [stamp,parentNode,board,copies]) rfl rfl ?_
  intro i hi j hj
  rw [stamped _ _ _ _ hi hj]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
  rw [findSlot_board _ _ _ _ _ _ (hr p)]
  exact (hp ⟨p,w,t,i,j⟩).symm

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.stamped_frame
