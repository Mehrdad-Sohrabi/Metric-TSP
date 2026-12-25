import Reservations.CutPlane

/-!
# Both children and lower circuits

A test takes value one on the high slot and zero on lower rows.
After pinning any family of lower ordinary rows, the high slot stays
independent of the lower two. If a third lower row becomes their sum,
the projected cographic system contains the forbidden seven rows.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1100000

variable {A V E : Type} [AddCommGroup A] [Module F A] {l : E → V × V} {r : E → A}

def Occurs (r : E → A) (x : A) : Prop := ∃ i, r i = x

structure Children (r : E → A) (a b p : A) : Prop where
  low : Occurs r a
  high : Occurs r b
  slot : Occurs r p
  partner : Occurs r (a+b+p)
  first : Occurs r (a+p)
  second : Occurs r (b+p)

theorem generated_lower (T : Finset A) (occ : ∀ x ∈ T, Occurs r x) :
    Generated r (Submodule.span F (T : Set A)).mkQ := by
  unfold Generated
  rw [Submodule.ker_mkQ]
  refine Submodule.span_le.mpr ?_
  intro x hx
  obtain ⟨i,rfl⟩ := occ x hx
  exact Submodule.subset_span
    ⟨i,rfl,(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)⟩

theorem independent_mod {a b p : A} {W : Submodule F A}
    (f : A →ₗ[F] F) (high : f p = 1) (ha : f a = 0) (hb : f b = 0) (low : W ≤ LinearMap.ker f)
    (na : a ∉ W) (nb : b ∉ W) (nab : a+b ∉ W) :
    Triple (W.mkQ a) (W.mkQ b) (W.mkQ p) := by
  have nz (v) (h : v ∉ W) : W.mkQ v ≠ 0 :=
    fun h' => h ((Submodule.Quotient.mk_eq_zero _).mp h')
  refine ⟨nz _ na,nz _ nb,?_,?_⟩
  · intro h
    exact nz _ nab (by rw [map_add,h,double_zero])
  · intro x y eq
    have h : W.mkQ (p - (x • a + y • b)) = 0 := by
      rw [map_sub,map_add,map_smul,map_smul,eq,sub_self]
    have he := LinearMap.mem_ker.mp (low ((Submodule.Quotient.mk_eq_zero _).mp h))
    simp [high,ha,hb] at he

variable [Fintype E]

theorem Children.obstruction {a b p : A}
    (hg : Represents l r univ) (h : Children r a b p)
    (f : A →ₗ[F] F) (high : f p = 1) (ha : f a = 0) (hb : f b = 0)
    (T : Finset A) (occ : ∀ x ∈ T, Occurs r x) (low : ∀ x ∈ T, f x = 0)
    (na : a ∉ Submodule.span F (T : Set A)) (nb : b ∉ Submodule.span F (T : Set A))
    (nab : a+b ∉ Submodule.span F (T : Set A)) (x : A) (hx : Occurs r x)
    (he : x - (a+b) ∈ Submodule.span F (T : Set A)) : False := by
  let W := Submodule.span F (T : Set A)
  let q := W.mkQ
  have hw : W ≤ LinearMap.ker f := Submodule.span_le.mpr
    (fun x h => LinearMap.mem_ker.mpr (low x h))
  have ind : Triple (q a) (q b) (q p) := independent_mod f high ha hb hw na nb nab
  have project := hg.project q (generated_lower T occ)
  have present (v : A) (hv : Occurs r v) (nz : q v ≠ 0) :
      Present (q ∘ r) (remain r q) (q v) := by
    obtain ⟨i,rfl⟩ := hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,nz⟩,rfl⟩
  have lifted (v : A) (hv : Occurs r v) (nz : f v ≠ 0) :
      Present (q ∘ r) (remain r q) (q v) :=
    present v hv (fun h => nz (LinearMap.mem_ker.mp (hw ((Submodule.Quotient.mk_eq_zero _).mp h))))
  apply project.not_plane ind (present _ h.low ind.1) (present _ h.high ind.2.1)
    (lifted _ h.slot (by rw [high]; exact one_ne_zero))
  · have he' : q x = q a + q b := by
      have hh : q (x - (a+b)) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr he
      rw [map_sub,map_add,sub_eq_zero] at hh
      exact hh
    rw [← he']
    apply present x hx
    rw [he',← map_add]
    exact fun h' => nab ((Submodule.Quotient.mk_eq_zero _).mp h')
  · rw [← map_add]
    exact lifted _ h.first (by simp [ha,high])
  · rw [← map_add]
    exact lifted _ h.second (by simp [hb,high])
  · rw [← map_add,← map_add]
    exact lifted _ h.partner (by simp [ha,hb,high])

theorem span_subset_sum {T : Finset A} {x : A} (hx : x ∈ Submodule.span F (T : Set A)) :
    ∃ U ⊆ T, ∑ a ∈ U, a = x := by
  let r : ↥T → A := Subtype.val
  have sub : Submodule.span F (T : Set A) ≤ LinearMap.range (combination r) := by
    refine Submodule.span_le.mpr ?_
    exact fun x h => ⟨_,combination_unit r ⟨x,h⟩⟩
  obtain ⟨u,hu⟩ := sub hx
  let m : ↥T ↪ A := ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩
  refine ⟨(univ.filter fun i => u i = 1).map m,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact i.property
  · rw [sum_map]
    exact (combination_eq _ _).symm.trans hu

def Circuit (C : Finset A) : Prop :=
  C.Nonempty ∧ (∑ c ∈ C, c = 0) ∧
    ∀ D ⊆ C, D.Nonempty → (∑ d ∈ D, d) = 0 → C ⊆ D

theorem Circuit.away {C W T : Finset A} (h : Circuit C)
    (hw : W.Nonempty) (ds : Disjoint W T) (inside : W ∪ T ⊆ C)
    {x : A} (hx : x ∈ C) (out : x ∉ W ∪ T) :
    (∑ a ∈ W, a) ∉ Submodule.span F (T : Set A) := by
  intro dep
  obtain ⟨U,us,hu⟩ := span_subset_sum dep
  have sub : W ∪ U ⊆ W ∪ T := union_subset_union (Subset.rfl) us
  have hz : ∑ a ∈ W ∪ U,a = 0 := by
    rw [sum_union (Disjoint.mono_right us ds),hu,double_zero]
  exact out (sub (h.2.2 _ (sub.trans inside) (hw.mono subset_union_left) hz hx))

/-- Lemma 13.6 (`donor:children`). No circuit of lower rows contains both
summands when both child sums are available as ordinary rows. -/
theorem Children.no_circuit {a b p : A} (hg : Represents l r univ) (h : Children r a b p)
    (f : A →ₗ[F] F) (high : f p = 1) (ne : a ≠ b)
    (C : Finset A) (lo : ∀ x ∈ C, f x = 0) (occ : ∀ x ∈ C, Occurs r x)
    (ha : a ∈ C) (hb : b ∈ C) (hc : Circuit C) : False := by
  let W : Finset A := {a,b}
  let D := C \ W
  have sub : W ⊆ C := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ha
    · exact (mem_singleton.mp h).symm ▸ hb
  have hz : (a+b) + ∑ y ∈ D, y = 0 := by
    have hh := sum_sdiff sub (f := fun y => y)
    rw [hc.2.1,add_comm] at hh
    unfold W at hh
    rw [sum_pair ne] at hh
    exact hh
  have hn : D.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty,add_zero] at hz
    exact ne (add_right_cancel (hz.trans (double_zero b).symm))
  obtain ⟨x,hx⟩ := hn
  let T := D.erase x
  have ht : T ⊆ D := erase_subset _ _
  have xc := (mem_sdiff.mp hx).1
  have subT : T ⊆ C := ht.trans sdiff_subset
  have ds : Disjoint W T := Finset.disjoint_left.mpr fun _ hw ht' =>
    (mem_sdiff.mp (ht ht')).2 hw
  have out : x ∉ W ∪ T := by
    intro hin
    rcases mem_union.mp hin with h1|h1
    · exact (mem_sdiff.mp hx).2 h1
    · exact notMem_erase _ _ h1
  have avoid (U : Finset A) (su : U ⊆ W) (hu : U.Nonempty) :
      (∑ u ∈ U,u) ∉ Submodule.span F (T : Set A) :=
    hc.away hu (Disjoint.mono_left su ds) (union_subset (su.trans sub) subT) xc
      (fun h' => out (union_subset_union su Subset.rfl h'))
  have na := avoid {a} (by simp [W]) (singleton_nonempty _)
  have nb := avoid {b} (by simp [W]) (singleton_nonempty _)
  have nab := avoid {a,b} Subset.rfl (by simp)
  rw [sum_singleton] at na nb
  rw [sum_pair ne] at nab
  refine h.obstruction hg f high (lo a ha) (lo b hb) T (fun y hy => occ _ (subT hy))
    (fun y hy => lo _ (subT hy)) na nb nab x (occ _ xc) ?_
  have hs : (∑ y ∈ D, y) = a+b := add_left_cancel (hz.trans (double_zero _).symm)
  have hsum : x + ∑ y ∈ T,y = a+b := (add_sum_erase _ _ hx).trans hs
  have eq : x-(a+b) = ∑ y ∈ T,y := by
    rw [← hsum, sub_add_eq_sub_sub,sub_self,zero_sub]
    exact neg_eq_iff_add_eq_zero.mpr (double_zero _)
  rw [eq]
  exact Submodule.sum_mem _ (fun y hy => Submodule.subset_span hy)

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.Children.no_circuit
