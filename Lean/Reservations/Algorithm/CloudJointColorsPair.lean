import CloudJointColorsJoin

/-! # Recovering the free classes from the computed bits -/
namespace Reservations.Paper.Cable.Coloring
open Manuscript.Sparse Finset
set_option maxHeartbeats 1200000

variable {ι : Type*} [LinearOrder ι] {parts : ι → Finset Key} {r : ι → Row}
  {u v : Key} {i : ι} {l : List ι}

def group (r : ι → Row) (l : List ι) (i : ι) (d : Bool) :=
  l.filter fun j => here (r i) (r j) == d

theorem branch_map (r : ι → Row) (l : List ι) (i : ι) (d : Bool) :
    branch (r i) d (l.map r) = (group r l i d).map r := by
  simp only [branch,group,List.filter_map,Function.comp_def]

def picks (r : ι → Row) (k : ℕ) (l : List ι) (u v : Key) (b : Bool) : Finset ι :=
  l.toFinset.filter fun j => eval k (l.map r) u v (r j) = b

theorem decompose (M : Mark (i :: l).toFinset parts r)
    (desc : (i :: l).Pairwise (· > ·)) (u v : Key) (k : ℕ) (b : Bool) :
    let d := side (r i) u v
    picks r (k+1) (i :: l) u v b =
      (if b then {i} else ∅) ∪
       (picks r k (group r l i d) u (stay (r i) u v) b ∪
         picks r k (group r l i (!d)) (other (r i) d) (z (r i)) (!b)) := by
  intro d
  have hi : i ∈ (i::l).toFinset := by simp
  have ne (j) (hj : j ∈ l) : (r j).1 ≠ (r i).1 :=
    fun eq => ((List.pairwise_cons.mp desc).1 j hj).ne
      (M.rank j (by simp [hj]) i hi eq)
  ext j
  by_cases eq : j = i
  · subst j
    have ni : i ∉ l := fun h => (ne i h) rfl
    cases b <;> simp [picks,group,ni,eval]
  by_cases hj : j ∈ l
  · have n := ne j hj
    simp only [picks,mem_union,mem_filter,List.mem_toFinset,List.mem_cons,List.map_cons,eq,
      hj,false_or,true_and,eval,ite_eq_right n,branch_map]
    by_cases e : here (r i) (r j) = d
    · cases b <;> simp [group,d] at e ⊢ <;> simp [e,eq,hj]
    have opp : here (r i) (r j) = !d := by
      cases a : here (r i) (r j) <;> cases ac : d <;> simp_all
    cases b <;> simp [group,d] at e opp ⊢ <;> simp [opp,eq,hj]
  cases b <;> simp [picks,group,hj,eq]

theorem eval_free (k : ℕ) (len : l.length ≤ k)
    (M : Mark l.toFinset parts r) (desc : l.Pairwise (· > ·)) (ne : u ≠ v) :
    Good l.toFinset parts r (picks r k l u v true) (picks r k l u v false) u v := by
  induction k generalizing l u v with
  | zero =>
    have h : l = [] := by simpa using len
    subst l
    simp only [picks,List.toFinset_nil,filter_empty]
    exact ⟨Subset.rfl,Subset.rfl,fun i hi => (notMem_empty i hi).elim,
      fun i hi => (notMem_empty i hi).elim,fun t => t = u,rfl,ne.symm,
      fun i hi => (notMem_empty i hi).elim⟩
  | succ k ih =>
    cases l with
    | nil =>
      simp only [picks,List.toFinset_nil,filter_empty]
      exact ⟨Subset.rfl,Subset.rfl,fun i hi => (notMem_empty i hi).elim,
        fun i hi => (notMem_empty i hi).elim,fun t => t = u,rfl,ne.symm,
        fun i hi => (notMem_empty i hi).elim⟩
    | cons i l =>
      have hi : i ∈ (i::l).toFinset := by simp
      have tail := List.pairwise_cons.mp desc
      have sub (d : Bool) : (group r l i d).toFinset ⊆ (i :: l).toFinset := by
        intro j hj
        exact List.mem_toFinset.mpr (.tail i (List.mem_filter.mp (List.mem_toFinset.mp hj)).1)
      have size (d : Bool) : (group r l i d).length ≤ k :=
        (List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ len)
      have sorted (d : Bool) : (group r l i d).Pairwise (· > ·) :=
        tail.2.sublist (List.filter_sublist ..)
      let d := side (r i) u v
      have nu : u ≠ stay (r i) u v := by
        unfold stay
        split
        · exact ne
        split
        · exact ne
        assumption
      have ny : other (r i) d ≠ z (r i) := by
        unfold other
        split
        · exact M.ny i hi
        exact M.nx i hi
      have a := ih (size d) (M.sub (sub d)) (sorted d) nu
      have b := ih (size (!d)) (M.sub (sub (!d))) (sorted (!d)) ny
      have last (j) (hj : j ∈ (i :: l).toFinset) : j ≤ i := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl|h
        · exact le_rfl
        exact (tail.1 j h).le
      have same (q) (j) (hj : j ∈ (group r l i q).toFinset)
          (t) (ht : t ∈ parts j) (nt : t ≠ z (r i)) : shade (r i) t = q := by
        obtain ⟨mem,w⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
        exact (M.classify hi (sub q hj) (tail.1 j mem) t ht nt).trans (beq_iff_eq.mp w)
      rw [decompose M desc u v k true,decompose M desc u v k false]
      simp only [↓reduceIte,reduceCtorEq,singleton_union,empty_union,Bool.not_true,Bool.not_false]
      apply Good.join M hi last (sub d) (sub (!d)) (same d) _ a b
      intro j hj t ht nt
      rw [same (!d) j hj t ht nt]
      change (!d) ≠ d
      cases d <;> decide

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.eval_free
