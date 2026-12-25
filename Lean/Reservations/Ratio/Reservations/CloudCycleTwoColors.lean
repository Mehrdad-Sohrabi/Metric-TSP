import Reservations.CloudCycleHalf
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Two disjoint free families covering all anchor pairs

The induction keeps two specified vertices disconnected in the second
color. Thus when the last row partitions the earlier rows into two
branches at a common vertex, one branch maintains this invariant and
the other protects an endpoint of the last row for the first color.
-/
noncomputable section
namespace Reservations.Manuscript.Sparse
open Classical Finset
set_option maxHeartbeats 1600000

variable {ι α : Type*} [LinearOrder ι] {S A B : Finset ι}
  {parts : ι → Finset α} {x y : ι → α} {u v z : α} {i : ι}

def Apart (S : Finset ι) (parts : ι → Finset α) (u v : α) : Prop :=
  ∃ f : α → Prop, f u ∧ ¬f v ∧
    ∀ j ∈ S, ∀ a ∈ parts j, ∀ b ∈ parts j, (f a ↔ f b)

omit [LinearOrder ι] in
theorem Apart.symm (h : Apart S parts u v) : Apart S parts v u := by
  obtain ⟨f,a,b,c⟩ := h
  exact ⟨fun t => ¬ f t,b,not_not.mpr a,fun j hj a ha b hb => not_congr (c j hj a ha b hb)⟩

omit [LinearOrder ι] in
theorem Apart.sub (h : Apart S parts u v) (l : A ⊆ S) : Apart A parts u v := by
  obtain ⟨f,a,b,c⟩ := h
  exact ⟨f,a,b,fun j hj => c j (l hj)⟩

theorem Apart.lift (p : α → Prop)
    (ax : ∀ i ∈ A, ∀ t ∈ parts i, t ≠ z → p t)
    (bx : ∀ i ∈ B, ∀ t ∈ parts i, t ≠ z → ¬p t)
    (pu : p u) (h : Apart A parts u (if p v then v else z)) : Apart (A ∪ B) parts u v := by
  obtain ⟨f,a,b,c⟩ := h
  let g := fun t => if p t then f t else f z
  have left (j) (hj : j ∈ A) (t) (ht : t ∈ parts j) : g t = f t := by
    by_cases e : t = z
    · subst t; simp [g]
    exact ite_eq_left (ax j hj t ht e)
  have right (j) (hj : j ∈ B) (t) (ht : t ∈ parts j) : g t = f z := by
    by_cases e : t = z
    · subst t; simp [g]
    exact ite_eq_right (bx j hj t ht e)
  refine ⟨g,by simpa [g,pu] using a,?_,?_⟩
  · by_cases h : p v <;> simp [g,h] at b ⊢ <;> exact b
  intro j hj a ha b hb
  rcases mem_union.mp hj with h|h
  · rw [left j h _ ha,left j h _ hb]
    exact c j h a ha b hb
  rw [right j h _ ha,right j h _ hb]

theorem FreeCuts.union_branch (m : MarkedCuts S parts x y)
    (l : A ⊆ S) (r : B ⊆ S) (ca : FreeCuts A parts x y) (cb : FreeCuts B parts x y)
    (p : α → Prop)
    (ax : ∀ i ∈ A, ∀ t ∈ parts i, t ≠ z → p t)
    (bx : ∀ i ∈ B, ∀ t ∈ parts i, t ≠ z → ¬p t) :
    FreeCuts (A ∪ B) parts x y := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact lift_branch_cut (m.sub l) ca z p ax bx h
  rw [union_comm]
  exact lift_branch_cut (m.sub r) cb z (fun t => ¬p t) bx
    (fun k hk t ht nt => not_not.mpr (ax k hk t ht nt)) h

theorem FreeCuts.insert_top (C : FreeCuts A parts x y)
    (last : ∀ j ∈ A, j ≤ i) (h : Apart A parts (x i) (y i)) :
    FreeCuts (insert i A) parts x y := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · obtain ⟨f,a,b,c⟩ := h
    exact ⟨f,a,b,fun k hk lt => c k ((mem_insert.mp hk).resolve_left lt.ne)⟩
  obtain ⟨f,a,b,c⟩ := C j hj
  exact ⟨f,a,b,fun k hk lt => c k ((mem_insert.mp hk).resolve_left
    (lt.trans_le (last j hj)).ne) lt⟩

def TwoFree (S : Finset ι) (parts : ι → Finset α) (x y : ι → α) (u v : α) : Prop :=
  ∃ P Q : Finset ι, P ∪ Q = S ∧ FreeCuts P parts x y ∧ FreeCuts Q parts x y ∧ Apart Q parts u v

theorem TwoFree.symm (h : TwoFree S parts x y u v) : TwoFree S parts x y v u := by
  obtain ⟨P,Q,eq,p,q,apart⟩ := h
  exact ⟨P,Q,eq,p,q,apart.symm⟩

private theorem join_colors (C : MarkedCuts S parts x y) (hi : i ∈ S)
    (last : ∀ j ∈ S, j ≤ i)
    (part : A ∪ B = S.erase i)
    (ihA : ∀ u v, u ≠ v → TwoFree A parts x y u v)
    (ihB : ∀ u v, u ≠ v → TwoFree B parts x y u v)
    (p : α → Prop)
    (ax : ∀ j ∈ A, ∀ t ∈ parts j, t ≠ z → p t)
    (bx : ∀ j ∈ B, ∀ t ∈ parts j, t ≠ z → ¬p t)
    (nx : x i ≠ z) (ny : y i ≠ z)
    (orient : (p (x i) ∧ ¬p (y i)) ∨ (p (y i) ∧ ¬p (x i)))
    (ne : u ≠ v) (nu : u ≠ z) (pu : p u) : TwoFree S parts x y u v := by
  have opp : ∃ a b, p a ∧ ¬p b ∧ b ≠ z ∧ ((a = x i ∧ b = y i) ∨ (a = y i ∧ b = x i)) := by
    rcases orient with h|h
    · exact ⟨_,_,h.1,h.2,ny,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,h.1,h.2,nx,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,b,pa,pb,nb,h⟩ := opp
  obtain ⟨P,Q,ap,freeP,freeQ,blue⟩ :=
    ihA u (if p v then v else z) (by split <;> assumption)
  obtain ⟨Q',P',bp,freeQ',freeP',red⟩ := ihB b z nb
  have aP : P ⊆ A := ap ▸ subset_union_left
  have aQ : Q ⊆ A := ap ▸ subset_union_right
  have bP : P' ⊆ B := bp ▸ subset_union_right
  have bQ : Q' ⊆ B := bp ▸ subset_union_left
  have l (j) (hj : j ∈ P) := ax j (aP hj)
  have r (j) (hj : j ∈ P') := bx j (bP hj)
  have l' (j) (hj : j ∈ Q) := ax j (aQ hj)
  have r' (j) (hj : j ∈ Q') := bx j (bQ hj)
  have sa : A ⊆ S := (show A ⊆ S.erase i by rw [←part]; exact subset_union_left).trans (erase_subset ..)
  have sb : B ⊆ S := (show B ⊆ S.erase i by rw [←part]; exact subset_union_right).trans (erase_subset ..)
  have newRed : Apart (P ∪ P') parts b a := by
    rw [union_comm]
    apply Apart.lift (fun t => ¬p t) r (fun k hk t ht nt => not_not.mpr (l k hk t ht nt)) pb
    simpa [pa] using red
  have cuts := FreeCuts.union_branch C (aP.trans sa) (bP.trans sb) freeP freeP' p l r
  have cuts' := FreeCuts.union_branch C (aQ.trans sa) (bQ.trans sb) freeQ freeQ' p l' r'
  refine ⟨insert i (P ∪ P'),Q ∪ Q',?_,cuts.insert_top ?_ ?_,cuts',Apart.lift p l' r' pu blue⟩
  · rw [insert_union,show P ∪ P' ∪ (Q ∪ Q') = P ∪ Q ∪ (Q' ∪ P') by ac_rfl,ap,bp,part,insert_erase hi]
  · intro j hj
    exact last j (union_subset (aP.trans sa) (bP.trans sb) hj)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact newRed.symm
  exact newRed

theorem two_colors (C : MarkedCuts S parts x y) (u v : α) (ne : u ≠ v) :
    TwoFree S parts x y u v := by
  induction S using Finset.strongInductionOn generalizing u v with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,∅,by simp,fun j hj => (notMem_empty _ hj).elim,
        fun j hj => (notMem_empty _ hj).elim,fun t => t = u,rfl,ne.symm,
        fun j hj => (notMem_empty _ hj).elim⟩
    let i := S.max' hs
    have hi : i ∈ S := S.max'_mem hs
    have last (j) (hj : j ∈ S) : j ≤ i := le_max' S j hj
    obtain ⟨_,_,z,f,nx,ny,fx,fy,prior⟩ := C i hi
    let left := fun j => ∀ t ∈ parts j, t ≠ z → f t
    let A := (S.erase i).filter left
    let B := (S.erase i).filter fun j => ¬left j
    have ax (j) (hj : j ∈ A) : left j := (mem_filter.mp hj).2
    have bx (j) (hj : j ∈ B) (t) (ht : t ∈ parts j) (nt : t ≠ z) : ¬f t := by
      rintro yes
      obtain ⟨h,notleft⟩ := mem_filter.mp hj
      obtain ⟨neq,hj⟩ := mem_erase.mp h
      exact notleft fun u hu nu =>
        (prior j hj (lt_of_le_of_ne (last j hj) neq) t ht nt u hu nu).mp yes
    have ha : A ⊂ S := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi)
    have hb : B ⊂ S := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi)
    have part : A ∪ B = S.erase i := filter_union_filter_not_eq _ _
    have step (u v : α) (ne : u ≠ v) (nu : u ≠ z) : TwoFree S parts x y u v := by
      by_cases pu : f u
      · exact join_colors C hi last part (ih _ ha (C.sub ha.1)) (ih _ hb (C.sub hb.1))
          f ax bx nx ny (.inl ⟨fx,fy⟩) ne nu pu
      exact join_colors C hi last ((union_comm _ _).trans part)
        (ih _ hb (C.sub hb.1)) (ih _ ha (C.sub ha.1)) (fun t => ¬f t) bx
        (fun k hk t ht nt => not_not.mpr (ax k hk t ht nt)) nx ny (.inr ⟨fy,not_not.mpr fx⟩) ne nu pu
    by_cases h : u = z
    · exact (step v u ne.symm (fun e => ne (h.trans e.symm))).symm
    exact step u v ne h

theorem weighted_half (C : MarkedCuts S parts x y) (w : ι → ℝ) :
    ∃ A ⊆ S, FreeCuts A parts x y ∧ (∑ i ∈ S, w i) ≤ 2*∑ i ∈ A, w i := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨∅,Subset.rfl,fun j hj => (notMem_empty _ hj).elim,by simp⟩
  obtain ⟨_,_,_,f,_,_,p,q,_⟩ := C i hi
  obtain ⟨A,B,eq,fa,fb,_⟩ := two_colors C (x i) (y i) (fun e => q (e ▸ p))
  have sa : A ⊆ S := eq ▸ subset_union_left
  have sb : S \ A ⊆ B := by
    intro j hj
    obtain ⟨h,n⟩ := mem_sdiff.mp hj
    rw [←eq] at h
    exact (mem_union.mp h).resolve_left n
  have sum := sum_sdiff sa (f:=w)
  rcases le_total (∑ i ∈ S \ A, w i) (∑ i ∈ A, w i) with h|h
  · exact ⟨_,sa,fa,by linarith⟩
  exact ⟨_,sdiff_subset,fb.sub sb,by linarith⟩

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.weighted_half
