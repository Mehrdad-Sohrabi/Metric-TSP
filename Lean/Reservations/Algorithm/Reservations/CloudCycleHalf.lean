import Reservations.CloudJointTriples

/-! # Selecting at least half the anchor pairs

Each retained pair is separated by a cut on which the entire contact
set of every earlier retained pair is constant.  A cut within a branch
extends over the other branch by its value at their common vertex. -/
namespace Reservations.Manuscript.Sparse
open Classical Finset

variable {ι α : Type*} [LinearOrder ι] {S A B : Finset ι}
  {parts : ι → Finset α} {x y : ι → α}

def MarkedCuts (S : Finset ι) (parts : ι → Finset α) (x y : ι → α) : Prop :=
  ∀ i ∈ S, x i ∈ parts i ∧ y i ∈ parts i ∧
    ∃ z, ∃ f : α → Prop, x i ≠ z ∧ y i ≠ z ∧ f (x i) ∧ ¬f (y i) ∧
      ∀ j ∈ S, j < i → ∀ a ∈ parts j, a ≠ z → ∀ b ∈ parts j, b ≠ z → (f a ↔ f b)

def FreeCuts (S : Finset ι) (parts : ι → Finset α) (x y : ι → α) : Prop :=
  ∀ i ∈ S, ∃ f : α → Prop, f (x i) ∧ ¬f (y i) ∧
    ∀ j ∈ S, j < i → ∀ a ∈ parts j, ∀ b ∈ parts j, (f a ↔ f b)

theorem MarkedCuts.sub (C : MarkedCuts S parts x y) (h : A ⊆ S) :
    MarkedCuts A parts x y := by
  intro i hi
  obtain ⟨hx,hy,z,f,a,b,c,d,g⟩ := C i (h hi)
  exact ⟨hx,hy,z,f,a,b,c,d,fun j hj => g j (h hj)⟩

theorem FreeCuts.sub (C : FreeCuts S parts x y) (h : A ⊆ S) :
    FreeCuts A parts x y := by
  intro i hi
  obtain ⟨f,a,b,g⟩ := C i (h hi)
  exact ⟨f,a,b,fun j hj => g j (h hj)⟩

theorem lift_branch_cut (m : MarkedCuts A parts x y) (C : FreeCuts A parts x y)
    (z : α) (p : α → Prop)
    (ax : ∀ i ∈ A, ∀ t ∈ parts i, t ≠ z → p t)
    (bx : ∀ i ∈ B, ∀ t ∈ parts i, t ≠ z → ¬p t)
    {i : ι} (hi : i ∈ A) :
    ∃ f : α → Prop, f (x i) ∧ ¬f (y i) ∧
      ∀ j ∈ A ∪ B, j < i → ∀ a ∈ parts j, ∀ b ∈ parts j, (f a ↔ f b) := by
  obtain ⟨f,a,b,step⟩ := C i hi
  let g := fun u => if p u then f u else f z
  have left (j) (hj : j ∈ A) (u) (hu : u ∈ parts j) : g u = f u := by
    by_cases h : u = z
    · subst u; simp [g]
    exact ite_eq_left (ax j hj u hu h)
  have right (j) (hj : j ∈ B) (u) (hu : u ∈ parts j) : g u = f z := by
    by_cases h : u = z
    · subst u; simp [g]
    exact ite_eq_right (bx j hj u hu h)
  refine ⟨g,by rwa [left i hi _ (m i hi).1],by rwa [left i hi _ (m i hi).2.1],?_⟩
  intro j hj lt u hu v hv
  rcases mem_union.mp hj with h|h
  · rw [left j h _ hu,left j h _ hv]
    exact step j h lt u hu v hv
  rw [right j h _ hu,right j h _ hv]

theorem select_half (C : MarkedCuts S parts x y) :
    ∃ A ⊆ S, FreeCuts A parts x y ∧ (S.Nonempty → S.card + 1 ≤ 2 * A.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Subset.rfl,fun i hi => (notMem_empty i hi).elim,
        fun h => (not_nonempty_empty h).elim⟩
    let i := S.max' ne
    have hi : i ∈ S := S.max'_mem ne
    obtain ⟨hx,hy,z,f,nx,ny,fx,fy,prior⟩ := C i hi
    let left := fun j => ∀ t ∈ parts j, t ≠ z → f t
    let A := (S.erase i).filter left
    let B := (S.erase i).filter fun j => ¬left j
    have pred := erase_ssubset hi
    have rem := card_erase_add_one hi
    have sum : A.card + B.card = (S.erase i).card := card_filter_add_card_filter_not left
    have ax (j) (hj : j ∈ A) : left j := (mem_filter.mp hj).2
    have bx (j) (hj : j ∈ B) (t) (ht : t ∈ parts j) (nt : t ≠ z) : ¬f t := by
      rintro yes
      obtain ⟨h,notleft⟩ := mem_filter.mp hj
      obtain ⟨neq,hj⟩ := mem_erase.mp h
      exact notleft fun u hu nu =>
        (prior j hj (lt_of_le_of_ne (le_max' S j hj) neq) t ht nt u hu nu).mp yes
    by_cases both : A.Nonempty ∧ B.Nonempty
    · have ha : A ⊂ S := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) pred
      have hb : B ⊂ S := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) pred
      obtain ⟨P,hp,pfree,cp⟩ := ih A ha (C.sub ha.1)
      obtain ⟨Q,hq,qfree,cq⟩ := ih B hb (C.sub hb.1)
      have subP := hp.trans ha.1
      have subQ := hq.trans hb.1
      have l (j) (hj : j ∈ P) : left j := ax j (hp hj)
      have r (j) (hj : j ∈ Q) := bx j (hq hj)
      refine ⟨P ∪ Q,union_subset subP subQ,?_,?_⟩
      · intro j hj
        rcases mem_union.mp hj with h|h
        · exact lift_branch_cut (C.sub subP) pfree z f l r h
        rw [union_comm]
        exact lift_branch_cut (C.sub subQ) qfree z (fun t => ¬f t) r
          (fun k hk t ht nt => not_not.mpr (l k hk t ht nt)) h
      intro _
      have dis : Disjoint P Q := disjoint_left.mpr fun _ a b =>
        (mem_filter.mp (hq b)).2 (mem_filter.mp (hp a)).2
      rw [card_union_of_disjoint dis]
      have := cp both.1
      have := cq both.2
      omega
    obtain ⟨P,hp,pfree,cp⟩ := ih _ pred (C.sub pred.1)
    have no : i ∉ P := fun h => notMem_erase _ _ (hp h)
    have fresh : (∀ j ∈ P, x i ∉ parts j) ∨ (∀ j ∈ P, y i ∉ parts j) := by
      by_cases h : A.Nonempty
      · right
        intro j hj mem
        have yes : left j := by
          by_contra off
          exact both ⟨h,j,mem_filter.mpr ⟨hp hj,off⟩⟩
        exact fy (yes _ mem ny)
      left
      intro j hj mem
      have yes : j ∈ B := mem_filter.mpr ⟨hp hj,fun u => h ⟨j,mem_filter.mpr ⟨hp hj,u⟩⟩⟩
      exact bx j yes _ mem nx fx
    refine ⟨insert i P,insert_subset hi (hp.trans pred.1),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · have xy : x i ≠ y i := fun e => fy (e ▸ fx)
        rcases fresh with l|r
        · refine ⟨(· = x i),rfl,Ne.symm xy,?_⟩
          intro k hk lt a ha b hb
          have h := l k ((mem_insert.mp hk).resolve_left lt.ne)
          exact iff_of_false (fun e => h (e ▸ ha)) (fun e => h (e ▸ hb))
        refine ⟨(· ≠ y i),xy,fun h => h rfl,?_⟩
        intro k hk lt a ha b hb
        have h := r k ((mem_insert.mp hk).resolve_left lt.ne)
        exact iff_of_true (fun e => h (e ▸ ha)) (fun e => h (e ▸ hb))
      obtain ⟨g,a,b,step⟩ := pfree j hj
      refine ⟨g,a,b,?_⟩
      intro k hk lt
      have lt' : k < i := lt.trans_le (le_max' S j (pred.1 (hp hj)))
      exact step k ((mem_insert.mp hk).resolve_left lt'.ne) lt
    intro _
    rw [card_insert_of_notMem no]
    by_cases h : (S.erase i).Nonempty
    · have := cp h
      omega
    have := not_nonempty_iff_eq_empty.mp h
    rw [this,card_empty] at rem
    omega

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.select_half
