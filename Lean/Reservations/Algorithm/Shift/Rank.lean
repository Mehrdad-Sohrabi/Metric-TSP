import Shift.Pipeline
import Reservations.PairKruskal

/-!
# Reducing lexicographic Kruskal orders to Prim's algorithm

For each key count all ordered pairs whose keys are at most that key.
The count is strictly increasing between distinct attained keys.
Adding the matrix size to every count enforces the triangle inequality.
The integer instance permits nonzero diagonal entries, which never enter
a tree. Its associated symmetric edge cost has zero diagonal.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset

abbrev Key := ℚ × ℕ × ℕ × ℚ
abbrev OrderKey := ℝ ×ₗ ℕ ×ₗ ℕ ×ₗ ℝ
def readKey (k : Key) : OrderKey :=
  toLex ((k.1:ℝ),toLex (k.2.1,toLex (k.2.2.1,(k.2.2.2:ℝ))))

def leKey (a b : Key) : Bool :=
  decide (a.1 < b.1) || ((a.1 == b.1) &&
    (decide (a.2.1 < b.2.1) || ((a.2.1 == b.2.1) &&
      (decide (a.2.2.1 < b.2.2.1) || ((a.2.2.1 == b.2.2.1) &&
        decide (a.2.2.2 ≤ b.2.2.2))))))

theorem leKey_iff (a b : Key) : leKey a b = true ↔ readKey a ≤ readKey b := by
  simp only [leKey,readKey,Prod.Lex.le_iff,ofLex_toLex,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,Rat.cast_lt,Rat.cast_le,Rat.cast_inj]

def countBelow (es : Edges) (f : Prim.Pair → Key) (a : Prim.Pair) :=
  es.length + (es.filter fun b => leKey (f b) (f a)).length

def weights (n : ℕ) (f : Prim.Pair → Key) (i j : Fin n) :=
  countBelow (Prim.pairs n) f (i.val,j.val)

def matrix (n : ℕ) (f : Prim.Pair → Key) :=
  n :: (Prim.pairs n).map (countBelow (Prim.pairs n) f)

variable {n : ℕ} {f : Prim.Pair → Key} {k : Sym2 (Fin n) → OrderKey}

lemma matrix_eq (n : ℕ) (f : Prim.Pair → Key) :
    matrix n f = instanceList (weights n f) := by
  simp only [matrix,Prim.pairs,instanceList,List.map_flatMap,List.map_map,
    ← List.map_coe_finRange_eq_range,List.flatMap_map,Function.comp_def,weights]

def Evaluates (f : Prim.Pair → Key) (k : Sym2 (Fin n) → OrderKey) : Prop :=
  ∀ i j : Fin n, readKey (f (i.val,j.val)) = k s(i,j)

lemma countBelow_eq {a b : Prim.Pair} (h : readKey (f a) = readKey (f b)) (es : Edges) :
    countBelow es f a = countBelow es f b := by
  have he : (fun i => leKey (f i) (f a)) = (fun i => leKey (f i) (f b)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [leKey_iff,leKey_iff,h]
  rw [countBelow,countBelow,he]

lemma filter_lt {α : Type} {P Q : α → Bool} {z : α} (hz : P z ≠ true)
    (hq : Q z = true) (h : ∀ x, P x = true → Q x = true) (l : List α) :
    (l.filter P).length ≤ (l.filter Q).length ∧
      (z ∈ l → (l.filter P).length < (l.filter Q).length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons,List.mem_cons]
    by_cases ha : P a = true
    · rw [ite_eq_left ha,ite_eq_left (h _ ha),List.length_cons,List.length_cons]
      exact ⟨Nat.succ_le_succ ih.1,fun hh =>
        Nat.succ_lt_succ (ih.2 (hh.resolve_left (fun he => hz (he.symm ▸ ha))))⟩
    rw [ite_eq_right ha]
    by_cases hb : Q a = true
    · rw [ite_eq_left hb,List.length_cons]
      exact ⟨Nat.le_succ_of_le ih.1,fun _ => Nat.lt_succ_of_le ih.1⟩
    rw [ite_eq_right hb]
    exact ⟨ih.1,fun hh => ih.2 (hh.resolve_left (fun he => hb (he ▸ hq)))⟩

lemma countBelow_le {a b : Prim.Pair} {es : Edges} (ha : a ∈ es)
    (h : countBelow es f a ≤ countBelow es f b) : readKey (f a) ≤ readKey (f b) := by
  by_contra! hlt
  have hl := filter_lt (P := fun z => leKey (f z) (f b)) (Q := fun z => leKey (f z) (f a))
    (z := a) ((leKey_iff ..).not.mpr hlt.not_ge) ((leKey_iff ..).mpr le_rfl)
    (fun i hi => (leKey_iff ..).mpr (((leKey_iff ..).mp hi).trans hlt.le)) es
  exact (hl.2 ha).not_ge (Nat.le_of_add_le_add_left h)

theorem weights_metric (h : Evaluates f k) : IsMetric (weights n f) := by
  constructor
  · intro u v
    apply countBelow_eq
    rw [h u v,h v u,Sym2.eq_swap]
  · intro u v w
    have hl := List.length_filter_le
      (fun a => leKey (f a) (f (u.val,w.val))) (Prim.pairs n)
    unfold weights countBelow
    omega

theorem weights_order (h : Evaluates f k) {a b : Sym2 (Fin n)} (ha : ¬a.IsDiag)
    (hb : ¬b.IsDiag) (hle : symCost (weights n f) a ≤ symCost (weights n f) b) : k a ≤ k b := by
  induction a using Sym2.ind with
  | _ i j =>
    induction b using Sym2.ind with
    | _ u v =>
      rw [symCost_mk (weights_metric h).1 (Sym2.mk_isDiag_iff.not.mp ha),
        symCost_mk (weights_metric h).1 (Sym2.mk_isDiag_iff.not.mp hb),Nat.cast_le] at hle
      rw [← h i j,← h u v]
      exact countBelow_le (all_pairs_iff.mpr ⟨i.isLt,j.isLt⟩) hle

theorem rank_tree (hn : 0 < n) (h : Evaluates f k) :
    ∃ T : Prim.Links n, Represents (Prim.tree (matrix n f)) T.val ∧ Bands.Greedy k T := by
  obtain ⟨T,hT⟩ := Prim.tree_spec (weights_metric h) hn
  have ht : TSPGap.IsSpanningTree n T := ⟨hT.offdiag,hT.card,hT.connected⟩
  rw [matrix_eq]
  refine ⟨T,hT.repr,ht,fun L hL => Prim.restrict_reach ht hT.minimal L ?_⟩
  intro e he a ha hle
  exact hL.2 _ he _ (TSPGap.subset_edgeFinset_of_isSpanningTree ht ha)
    (weights_order h (hT.offdiag a ha) (mem_completeEdges.mp (hL.1 he)) hle)

end Reservations.ShiftMachine
