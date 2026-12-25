import JoinProgram
import JoinContract
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Enumerating the copies in the expanded matching instance -/

namespace Reservations.Join
open MetricTSP Finset

variable {n : ℕ}

def owner (i : Fin (dim n)) : Fin n :=
  (finProdFinEquiv.symm (show Fin (n * width n) from i)).1

def cell (v : Fin n) (j : Fin (width n)) : Fin (dim n) := finProdFinEquiv (v,j)

lemma owner_val (i : Fin (dim n)) : (owner i).val = i.val / width n := rfl

lemma owner_cell (v : Fin n) (j : Fin (width n)) : owner (cell v j) = v := by
  simp [owner,cell]

lemma cell_mod (v : Fin n) (j : Fin (width n)) : (cell v j).val % width n = j.val := by
  change (j.val + width n * v.val) % width n = j.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

def slots (n : ℕ) (O : List ℕ) :=
  (List.finRange (dim n)).filter (fun i => active n O i.val)

def terminals (n : ℕ) (O : List ℕ) : Prim.Vertices n :=
  univ.filter (fun v => v.val ∈ O)

lemma ports_correct (O : List ℕ) :
    ports n O = (slots n O).map Fin.val := by
  rw [ports,slots,← List.map_coe_finRange_eq_range, List.filter_map]
  rfl

lemma slots_nodup (n : ℕ) (O : List ℕ) : (slots n O).Nodup :=
  (List.nodup_finRange _).filter _

lemma copies_exact (O : List ℕ) (v : Fin n) :
    copies owner (slots n O).toFinset v = 2 * n + if v.val ∈ O then 1 else 0 := by
  let last : Fin (width n) := ⟨2*n,by unfold width; omega⟩
  let B : Finset (Fin (width n)) := if v.val ∈ O then univ else univ.erase last
  have h : ((slots n O).toFinset.filter fun i => owner i = v) = B.image (cell v) := by
    ext i
    obtain ⟨⟨w,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := width n)).surjective i
    change cell w j ∈ (slots n O).toFinset.filter _ ↔ cell w j ∈ B.image (cell v)
    have hc : cell w j ∈ B.image (cell v) ↔ j ∈ B ∧ w = v := by
      rw [mem_image]
      constructor
      · rintro ⟨k,hk,he⟩
        have he' : (v,k) = (w,j) := finProdFinEquiv.injective he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
        exact ⟨hk,rfl⟩
      · rintro ⟨hj,rfl⟩
        exact ⟨j,hj,rfl⟩
    rw [hc, mem_filter, owner_cell]
    by_cases hw : w = v
    · subst w
      simp only [List.mem_toFinset,slots,List.mem_filter,List.mem_finRange,true_and,active,
        Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,cell_mod,← owner_val,owner_cell,
        and_true]
      by_cases hv : v.val ∈ O
      · simp [B,hv]
      · have hj : j.val < 2 * n + 1 := j.isLt
        simp only [B,hv,ite_false,or_false]
        rw [mem_erase]
        simp only [mem_univ,and_true,ne_eq,Fin.ext_iff,last]
        omega
    · simp [hw]
  have hi : Function.Injective (cell v) := by
    intro a b he
    exact (Prod.mk.inj (finProdFinEquiv.injective he)).2
  rw [copies,h,card_image_of_injective _ hi]
  by_cases hv : v.val ∈ O
  · rw [show B = univ from ite_eq_left hv, card_univ, Fintype.card_fin, ite_eq_left hv]
    rfl
  · rw [show B = univ.erase last from ite_eq_right hv, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, ite_eq_right hv, width, Nat.add_sub_cancel,add_zero]

lemma slots_parity (O : List ℕ) (v : Fin n) :
    Odd (copies owner (slots n O).toFinset v) ↔ v ∈ terminals n O := by
  rw [copies_exact,Nat.odd_iff,terminals,mem_filter]
  by_cases h : v.val ∈ O <;> simp [h]

lemma slots_capacity (O : List ℕ) (v : Fin n) :
    n ≤ copies owner (slots n O).toFinset v := by
  rw [copies_exact]
  omega

def matrix (c : Fin n → Fin n → ℕ) (i j : Fin (dim n)) : ℕ :=
  if owner i = owner j then 0 else c (owner i) (owner j)

lemma entry_correct (c : Fin n → Fin n → ℕ) (i j : Fin (dim n)) :
    entry (instanceList c) (i.val,j.val) = matrix c i j := by
  unfold entry
  rw [Prim.cities_correct]
  change (if (owner i).val = (owner j).val then 0 else
    lookup (instanceList c) ((owner i).val,(owner j).val)) = _
  simp only [Prim.lookup_valid,Fin.ext_iff,matrix]

lemma expand_correct (c : Fin n → Fin n → ℕ) : expand (instanceList c) = instanceList (matrix c) := by
  unfold expand
  rw [Prim.cities_correct]
  simp only [Prim.pairs,instanceList,List.map_flatMap,List.map_map,
    ← List.map_coe_finRange_eq_range,List.flatMap_map,Function.comp_def]
  congr 2
  funext i
  exact List.map_congr_left (fun j _ => entry_correct c i j)

lemma lifted_correct {c : Fin n → Fin n → ℕ} (hc : ∀ u v, c u v = c v u) :
    symCost (matrix c) = lifted owner (symCost c) := by
  have hs (i j) : matrix c i j = matrix c j i := by
    unfold matrix
    by_cases h : owner i = owner j
    · simp [h]
    simp [h,Ne.symm h,hc (owner i) (owner j)]
  funext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [lifted,Sym2.map_mk]
    by_cases h : i = j
    · subst j
      simp
    rw [symCost_mk hs h,matrix]
    by_cases ho : owner i = owner j
    · simp [ho]
    rw [ite_eq_right ho,symCost_mk hc ho]

end Reservations.Join
