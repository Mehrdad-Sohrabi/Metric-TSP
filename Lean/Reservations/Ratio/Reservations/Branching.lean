import Reservations.Through

/-!
# The two-child lemma on triangular ordered occurrence systems

The admissible lower rows include ordinary rows and every mark that
becomes ordinary upon projecting through the parent's index.
-/
noncomputable section
namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {V I J : Type} [Fintype J] {B : Basis V I J}
    {s : Option I → V → F} {idx : J → ℕ} (o : CycleTree.Order B s idx)

structure Branching (j : Owners B s) (b : Bool) (u v : J → F) : Prop where
  pair : o.system.mark j = u + v
  first : ∃ i, o.system.mark i = o.system.value j b + u
  second : ∃ i, o.system.mark i = o.system.value j b + v
  left : ∃ i c, o.system.ht i < o.system.ht j ∧ o.system.value i c = u
  right : ∃ i c, o.system.ht i < o.system.ht j ∧ o.system.value i c = v

variable [Fintype I]

theorem included_slot (j : Owners B s) (b : Bool) (k : ℕ) (le : o.system.ht j ≤ k) :
    Occurs (o.reduced k) (o.system.value j b) :=
  o.includes _ (.inl ⟨o.system.slot j b,rfl⟩)
    (fun n hn => (o.system.top j b).1 n (le.trans_lt hn)) (o.system.value_nonzero _ _)

theorem included_child (j : Owners B s) (b : Bool) {u : J → F}
    (low : ∃ i c, o.system.ht i < o.system.ht j ∧ o.system.value i c = u)
    (child : ∃ i, o.system.mark i = o.system.value j b + u) :
    Occurs (o.reduced (o.system.ht j)) (u + o.system.value j b) := by
  obtain ⟨i,c,lt,rfl⟩ := low
  obtain ⟨k,hk⟩ := child
  have ht := o.system.repr_top b c lt hk
  have high := o.system.lower_top ht (o.system.mark_lower k)
  rw [add_comm,← hk]
  apply o.includes _ (.inr ⟨k,high,rfl⟩) ht.1
  intro bad
  have hv := ht.2
  rw [bad,map_zero] at hv
  exact zero_ne_one hv

variable {o} {j : Owners B s} {b : Bool} {u v : J → F}

theorem Branching.six (h : o.Branching j b u v) :
    Children (o.reduced (o.system.ht j)) u v (o.system.value j b) := by
  refine ⟨?_,?_,o.included_slot j b _ le_rfl,?_,
    o.included_child j b h.left h.first,o.included_child j b h.right h.second⟩
  · obtain ⟨i,c,lt,rfl⟩ := h.left
    exact o.included_slot i c _ lt.le
  · obtain ⟨i,c,lt,rfl⟩ := h.right
    exact o.included_slot i c _ lt.le
  · rw [← h.pair,← o.system.partner j b,add_right_comm,double_zero,zero_add]
    exact o.included_slot j _ _ le_rfl

omit [Fintype I] in
theorem Branching.ne (h : o.Branching j b u v) (hh : o.system.Distinct) : u ≠ v := by
  rintro rfl
  exact hh.nz j (h.pair.trans (double_zero _))

theorem Branching.no_circuit {l : Option I ⊕ J → V × V}
    (rep : Represents l o.system.raw univ) (hh : o.system.Distinct)
    (h : o.Branching j b u v)
    (C : Finset (J → F)) (lo : ∀ x ∈ C, o.system.Below (o.system.ht j) x)
    (allowed : ∀ x ∈ C, o.Admitted (o.system.ht j) x)
    (hu : u ∈ C) (hv : v ∈ C) (hc : Circuit C) : False := by
  apply h.six.no_circuit (o.projected rep _) (o.system.test (o.system.ht j))
    (o.system.top j b).2 (h.ne hh) C (fun x hx => lo x hx _ le_rfl) _ hu hv hc
  intro x hx
  apply o.includes _ (allowed x hx) (fun n hn => lo x hx n (le_of_lt hn))
  rintro rfl
  have sub := hc.2.2 {0} (singleton_subset_iff.mpr hx) (singleton_nonempty _) (by simp)
  exact h.ne hh ((mem_singleton.mp (sub hu)).trans (mem_singleton.mp (sub hv)).symm)


omit [Fintype I] [Fintype J] in
theorem outside_span {u w : J → F} (nz : u ≠ 0) (ne : u ≠ w) :
    u ∉ Submodule.span F (({w} : Finset (J → F)) : Set (J → F)) := by
  intro hm
  rw [coe_singleton] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rcases binary c with rfl|rfl
  · exact nz (hc.symm.trans (zero_smul _ _))
  · exact ne (hc.symm.trans (one_smul _ _))

/-- A second representation by a different pair would produce the
forbidden seventh sum after quotienting by one lower slot. -/
theorem Branching.unique {l : Option I ⊕ J → V × V}
    (rep : Represents l o.system.raw univ) (hh : o.system.Distinct)
    (h : o.Branching j b u v)
    {w z : J → F} (wlow : ∃ i c, o.system.ht i < o.system.ht j ∧ o.system.value i c = w)
    (zlow : ∃ i c, o.system.ht i < o.system.ht j ∧ o.system.value i c = z)
    (pair : o.system.mark j = w + z) : w = u ∨ w = v := by
  obtain ⟨i,c,lt,rfl⟩ := wlow
  obtain ⟨k,d,lt',rfl⟩ := zlow
  by_contra! bad
  have ha : o.system.test (o.system.ht j) u = 0 ∧ u ≠ 0 := by
    obtain ⟨t,e,g,rfl⟩ := h.left
    exact ⟨(o.system.top t e).1 _ g,o.system.value_nonzero _ _⟩
  have hb : o.system.test (o.system.ht j) v = 0 ∧ v ≠ 0 := by
    obtain ⟨t,e,g,rfl⟩ := h.right
    exact ⟨(o.system.top t e).1 _ g,o.system.value_nonzero _ _⟩
  have nm : u+v ≠ o.system.value i c := by rw [← h.pair]; exact hh.sep j i c
  have nz : u+v ≠ 0 := by rw [← h.pair]; exact hh.nz j
  refine h.six.obstruction (o.projected rep _) (o.system.test (o.system.ht j))
    (o.system.top j b).2 ha.1 hb.1 {o.system.value i c} ?_ ?_
    (outside_span ha.2 bad.1.symm) (outside_span hb.2 bad.2.symm)
    (outside_span nz nm) (o.system.value k d) (o.included_slot k d _ lt'.le) ?_
  · intro x hx
    rw [mem_singleton.mp hx]
    exact o.included_slot i c _ lt.le
  · intro x hx
    rw [mem_singleton.mp hx]
    exact (o.system.top i c).1 _ lt
  · have e : o.system.value k d - (u+v) = o.system.value i c := by
      rw [← h.pair,pair,add_comm,sub_add_eq_sub_sub,sub_self,zero_sub]
      exact neg_eq_iff_add_eq_zero.mpr (double_zero _)
    rw [e]
    exact Submodule.subset_span (mem_singleton_self _)

theorem Branching.one_representation {l : Option I ⊕ J → V × V}
    (rep : Represents l o.system.raw univ) (hh : o.system.Distinct)
    (h : o.Branching j b u v) :
    (o.system.representations (o.system.mark j)).card ≤ 1 := by
  let D := o.system
  have pick (k m : Owners B s) (c d : Bool) (lt : D.ht m < D.ht k)
      (eq : D.mark j = D.value k c + D.value m d) :
      D.value k c = u ∨ D.value k c = v := by
    have lo := D.lower_top (D.repr_top c d lt eq) (D.mark_lower j)
    exact h.unique rep hh ⟨k,c,lo,rfl⟩ ⟨m,d,lt.trans lo,rfl⟩ eq
  apply card_le_one.mpr
  rintro ⟨k,c,m,d⟩ hk ⟨k',c',m',d'⟩ hk'
  have he : D.ht m < D.ht k ∧ D.mark j = D.value k c + D.value m d := by simpa [Selection.System.representations,D] using hk
  have he' : D.ht m' < D.ht k' ∧ D.mark j = D.value k' c' + D.value m' d' := by simpa [Selection.System.representations,D] using hk'
  have same : D.value k c = D.value k' c' := by
    have aa := pick k m c d he.1 he.2
    have bb := pick k' m' c' d' he'.1 he'.2
    have swap : D.value k c + D.value k' c' ≠ D.mark j := by
      intro bad
      have h1 : D.value k' c' = D.value m d := add_left_cancel (bad.trans he.2)
      have h2 : D.ht k = D.ht k' :=
        D.unique_top (D.repr_top _ _ he.1 he.2) (D.repr_top _ _ he'.1 he'.2)
      have h3 := D.slot_unique hh h1
      exact he.1.ne (by rw [h2,h3.1])
    rcases aa with aa|aa <;> rcases bb with bb|bb
    · exact aa.trans bb.symm
    · exact (swap (by rw [aa,bb]; exact h.pair.symm)).elim
    · exact (swap (by rw [aa,bb,add_comm]; exact h.pair.symm)).elim
    · exact aa.trans bb.symm
  obtain ⟨rfl,rfl⟩ := D.slot_unique hh same
  have lo : D.value m d = D.value m' d' := add_left_cancel (he.2.symm.trans he'.2)
  obtain ⟨rfl,rfl⟩ := D.slot_unique hh lo
  rfl

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.Branching.no_circuit
#print axioms Reservations.Cover.CycleTree.Order.Branching.one_representation
