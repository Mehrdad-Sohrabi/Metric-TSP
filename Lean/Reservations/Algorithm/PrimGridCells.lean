import PrimGrid

/-!
# Computing the cells at a rational price

Start from a vertex and repeatedly add every neighbour across a strictly
cheaper edge. At most n passes suffice. Each pass emits labels in increasing
order. This computes the cell of every vertex, including singleton cells.
-/

namespace Reservations.Cells
open MetricTSP SimpleGraph
open RecursiveTSP.Price

abbrev Query := MatrixInput × ℚ

def count (p : Query) := Prim.cities (normalize p.1)

def edge (p : Query) (i j : ℕ) :=
  i != j && decide ((lookup (normalize p.1) (i,j) : ℚ) < (multiplier p.1.2 : ℚ) * p.2)

def seen (p : Query) (us : List ℕ) (v : ℕ) : Bool :=
  us.contains v || !((us.filter (edge p v)).isEmpty)

def step (p : Query) (us : List ℕ) := (List.range (count p)).filter (seen p us)
def state (p : Query) (r k : ℕ) := (step p)^[k] [r]
def search (p : Query) (r : ℕ) := state p r (count p)
def cells (p : Query) := (List.range (count p)).map (search p)

variable {n : ℕ} {c : Prices n} {a : ℚ}

theorem count_input (c : Prices n) (a : ℚ) : count (input c,a) = n := by
  change Prim.cities (normalize (input c)) = _
  rw [normalize_input, Prim.cities_correct]

lemma edge_iff (hc : Metric c) (a : ℚ) (u v : Fin n) :
    edge (input c,a) u.val v.val = true ↔
      (TSPGap.edgeGraph (low (realCost c) a)).Adj u v := by
  have hpos : (0 : ℚ) < multiplier (table c) := Nat.cast_pos.mpr (multiplier_pos _)
  rw [TSPGap.edgeGraph_adj,low,Finset.mem_filter,TSPGap.edgeFinset,Finset.mem_filter]
  unfold edge
  dsimp only
  rw [normalize_input,Prim.lookup_valid,intMatrix_eq hc,Bool.and_eq_true,bne_iff_ne,
    decide_eq_true_eq]
  change (u.val ≠ v.val ∧ _ * c s(u,v) < (multiplier (table c) : ℚ) * a) ↔ _
  rw [mul_lt_mul_iff_right₀ hpos,realCost,Rat.cast_lt]
  simp [Fin.ext_iff]
  exact fun h _ => h

lemma seen_iff {p : Query} {us : List ℕ} {v : ℕ} :
    seen p us v = true ↔ v ∈ us ∨ ∃ u ∈ us, edge p v u = true := by
  have h (l : List ℕ) : (!l.isEmpty) = true ↔ ∃ u, u ∈ l := by
    cases l with
    | nil => simp
    | cons a l => exact iff_of_true rfl ⟨a,List.mem_cons_self ..⟩
  simp only [seen,Bool.or_eq_true,List.contains_iff_mem,h,List.mem_filter]

lemma mem_state_succ (c : Prices n) (a : ℚ) (r k v : ℕ) :
    v ∈ state (input c,a) r (k+1) ↔ v < n ∧
      (v ∈ state (input c,a) r k ∨
        ∃ u ∈ state (input c,a) r k, edge (input c,a) v u = true) := by
  rw [state,Function.iterate_succ_apply',step,List.mem_filter,List.mem_range,seen_iff,count_input]
  rfl

lemma state_bound {r : Fin n} {k v : ℕ} (h : v ∈ state (input c,a) r.val k) : v < n := by
  cases k with
  | zero =>
    have he : v = r.val := List.mem_singleton.mp h
    exact he.symm ▸ r.isLt
  | succ k => exact (mem_state_succ .. |>.mp h).1

lemma state_walk (hc : Metric c) (a : ℚ) (r v : Fin n) (k : ℕ) :
    v.val ∈ state (input c,a) r.val k ↔
      ∃ w : (TSPGap.edgeGraph (low (realCost c) a)).Walk v r, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h
      have he : v = r := Fin.ext (List.mem_singleton.mp h)
      subst v
      exact ⟨Walk.nil,le_rfl⟩
    · rintro ⟨w,h⟩
      cases w with
      | nil => exact List.mem_singleton.mpr rfl
      | cons _ _ => simp at h
  | succ k ih =>
    rw [mem_state_succ, and_iff_right v.isLt]
    constructor
    · rintro (h|⟨u,hu,he⟩)
      · obtain ⟨w,hw⟩ := (ih v).mp h
        exact ⟨w,by omega⟩
      let z : Fin n := ⟨u,state_bound hu⟩
      obtain ⟨w,hw⟩ := (ih z).mp hu
      exact ⟨Walk.cons ((edge_iff hc a v z).mp he) w,Nat.succ_le_succ hw⟩
    · rintro ⟨w,h⟩
      cases w with
      | nil => exact .inl ((ih _).mpr ⟨Walk.nil,Nat.zero_le _⟩)
      | @cons _ z _ h' w =>
        exact .inr ⟨z.val,(ih z).mpr ⟨w,Nat.le_of_succ_le_succ h⟩,(edge_iff hc a _ _).mpr h'⟩

theorem search_iff (hc : Metric c) (a : ℚ) (r v : Fin n) :
    v.val ∈ search (input c,a) r.val ↔
      (TSPGap.edgeGraph (low (realCost c) a)).Reachable r v := by
  rw [search,count_input,state_walk hc]
  constructor
  · exact fun ⟨w,_⟩ => w.reachable.symm
  intro h
  obtain ⟨w,hw⟩ := h.symm.exists_isPath
  have hlen := hw.length_lt
  rw [Fintype.card_fin] at hlen
  exact ⟨w,hlen.le⟩

lemma search_sublist (c : Prices n) (a : ℚ) (r : Fin n) :
    (search (input c,a) r.val).Sublist (List.range n) := by
  have hn : n = n - 1 + 1 := by have := r.isLt; omega
  rw [search,count_input,state,show (step (input c,a))^[n] [r.val] =
    step (input c,a) ((step (input c,a))^[n-1] [r.val]) from by
      exact (congrArg (fun k => (step (input c,a))^[k] [r.val]) hn).trans
        (Function.iterate_succ_apply' _ _ _)]
  rw [step,count_input]
  exact List.filter_sublist

theorem cells_spec (hc : Metric c) (a : ℚ) :
    (cells (input c,a)).length = n ∧ ∀ r : Fin n,
      let cell := (cells (input c,a)).getD r.val []
      cell.Sublist (List.range n) ∧ ∀ v : Fin n, v.val ∈ cell ↔
        (TSPGap.edgeGraph (low (realCost c) a)).Reachable r v := by
  rw [cells,count_input]
  refine ⟨by simp,fun r => ?_⟩
  have h : r.val < ((List.range n).map (search (input c,a))).length := by simp
  dsimp only
  rw [List.getD_eq_getElem _ _ h,List.getElem_map,List.getElem_range]
  exact ⟨search_sublist c a r, search_iff hc a r⟩

end Reservations.Cells
