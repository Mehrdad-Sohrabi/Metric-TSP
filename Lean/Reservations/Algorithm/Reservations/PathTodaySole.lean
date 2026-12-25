import Reservations.PathTodayPolesTests
import Reservations.PathTodayPolesCut
import Reservations.PathOptimizedBases
import Reservations.PathOrientedBlock

/-!
# §6.7. Single ordinary vertex with two isolated terminals

Every neighbour outside its two usable neighbours is an isolate. Each
such chord can be inserted at full capped value in a covering forest.
If the completion has mass below 0.1, these two chords together have
mass below 0.2. This pays both deficits out of a single incidence and a
small part of the two isolate allowances.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

theorem isolate_chord_covered (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hw₀ : W ∈ q.isolates J) (hc : B.completionCap J < 1) :
    q.bond q.F U W ≤ B.completionCap J := by
  have hn : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  rw [q.bond_rev q.F U W,bond]
  split
  next h =>
    obtain ⟨i,j,rfl,rfl,ha⟩ := h
    let e := s(i,j)
    have he := (edgeGraph_adj.mp ha).1
    have h₀ := B.basis J (mem_filter.mp hj).1
    have hb := (mem_filter.mp hj).1
    have he' : e ∈ q.blockEdges J :=
      q.block_mem.mpr ⟨he,(mem_sdiff.mp (mem_filter.mp hw₀).1).1,(mem_inter.mp hu).1⟩
    let H := B.heavy J
    have hB : H = B.heavy J := rfl
    have hf := (q.block_sub J).trans q.F_sub
    have hs : insert e H ⊆ q.blockEdges J := insert_subset he' (h₀.sub.trans inter_subset_right)
    obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend (hs.trans hf) (subset_insert e H) h₀.acyclic
    have no (a) (hadj : (edgeGraph H).Adj i a) : False :=
      q.isolate_no_heavy hj h₀ hw₀ (q.indexed_adj.mpr hadj)
    have he₀ : e ∉ H := fun hh => no j (edgeGraph_adj.mpr ⟨hh,ha.ne⟩)
    have hey : e ∈ Y := by
      by_contra h
      have hy' : Y ⊆ H :=
        fun a hh => (mem_insert.mp (hy.sub hh)).resolve_left (fun eq => h (eq ▸ hh))
      have hr : (edgeGraph Y).Reachable i j := by
        rw [hy.reach]
        exact (edgeGraph_adj.mpr ⟨mem_insert_self e H,ha.ne⟩).reachable
      have eq : i = j := by
        refine propagate_reachable hr (fun k => i = k) rfl ?_
        intro a v ha he
        subst a
        exact (no v (edgeGraph_mono hy' he)).elim
      exact ha.ne eq
    obtain ⟨W,hW,hw⟩ := Paths.Graphic.extend hf (hy.sub.trans hs) hy.acyclic
    have hk' : B.heavy J ⊆ W := hB ▸ hk.trans hw
    have hn' : e ∈ W \ B.heavy J := mem_sdiff.mpr ⟨hw hey,hB ▸ he₀⟩
    have hr : q.cap e ≤ B.completionCap J :=
      (single_le_sum (f:=q.cap) (fun f _ => q.cap_nn hx f) hn').trans ((B.best _ hb).best W hW hk')
    change min 1 (pairSum x (q.U i) (q.U j)) ≤ _ at hr
    exact (min_le_iff.mp hr).resolve_left (not_le.mpr hc)
  exact hn

theorem sole_nonusable (hj : J ∈ q.cyclic) (he : J ∩ q.ordinary = {U}) :
    q.neighbors U \ usable R.graph J U ⊆ q.isolates J := by
  have hu : U ∈ J ∩ q.ordinary := he.symm ▸ mem_singleton_self _
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  intro W hw
  obtain ⟨hw,hne⟩ := mem_sdiff.mp hw
  have hw' := q.witness_neighbors (mem_filter.mp hj).1 hu ho hw
  have hn : W ∉ q.ordinary := by
    intro h
    have h₀ : W ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hw',h⟩
    rw [he,mem_singleton] at h₀
    exact (q.neighbors_mem hw).2.ne h₀.symm
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw',hn⟩,disjoint_left.mpr fun X hx ho' => ?_⟩
  have h : X ∈ J ∩ q.ordinary := mem_inter.mpr ⟨(mem_usable.mp hx).1,ho'⟩
  rw [he,mem_singleton] at h
  subst X
  exact hne (usable_symm hw' hx)

theorem sole_chords (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (he : J ∩ q.ordinary = {U})
    (hi : (q.isolates J).card = 2) (hc : B.completionCap J < 0.1) :
    (∑ W ∈ q.neighbors U \ usable R.graph J U, pairSum x U W) ≤ 0.2 := by
  have hs := sole_nonusable hj he
  have hu : U ∈ J ∩ q.ordinary := he.symm ▸ mem_singleton_self _
  have h (W) (hw : W ∈ q.neighbors U \ usable R.graph J U) : pairSum x U W ≤ 0.1 := by
    have ha := isolate_chord_covered (B:=B) hx hj hu (hs hw) (by linarith)
    have hu' := q.ordinary_final (mem_inter.mp hu).2
    obtain ⟨hw',hadj⟩ := q.neighbors_mem (mem_sdiff.mp hw).1
    have h₀ : (q.indexed q.F).Adj U W := by
      obtain ⟨i,rfl⟩ := q.U_onto hu'
      obtain ⟨j,rfl⟩ := q.U_onto hw'
      exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨q.mem_F.mpr hadj,fun eq =>
        hadj.ne (congrArg q.U eq)⟩)
    rw [bond,ite_eq_left h₀] at ha
    exact ha.trans hc.le
  have h₁ : ((q.neighbors U \ usable R.graph J U).card:ℝ) ≤ 2 :=
    by exact_mod_cast (card_le_card hs).trans_eq hi
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [h₁]

theorem sole_faces (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : J ∩ q.ordinary = {U}) (hi : (q.isolates J).card = 2)
    (hc : B.completionCap J < 0.1) :
    testMass x U (usable R.graph J U) ≤ q.loss U + q.extra U + 0.2 := by
  have hu : U ∈ J ∩ q.ordinary := he.symm ▸ mem_singleton_self _
  have h₀ := q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have h (V) (hv : V ∈ usable R.graph J U) : face x U V ≤ q.loss U + q.extra U + 0.2 := by
    have h₁ := single_le_sum (f:=surcharge x) (fun _ _ => surcharge_nn _) hv
    have h₂ : (Column.f:ℝ) ≤ 0.2 := by norm_num [Column.f]
    linarith only [h₀,h₁,h₂,q.raw_deficit hx hq hj hu hv]
  obtain ⟨V,W,hne,eq⟩ := card_eq_two.mp
    (q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2)
  rw [testMass,eq,sum_pair hne]
  by_cases hv : 1 ≤ pairSum x U V
  · rw [show face x U V = 0 by rw [face,min_eq_left hv,sub_self],zero_add]
    exact h W (by rw [eq];simp)
  by_cases hw : 1 ≤ pairSum x U W
  · rw [show face x U W = 0 by rw [face,min_eq_left hw,sub_self],add_zero]
    exact h V (by rw [eq];simp)
  have hc' := sole_chords hx hj he hi hc
  have hh := sum_sdiff (q.usable_neighbors (q.blocks.sub _ (mem_filter.mp hj).1) U)
    (f:=pairSum x U)
  rw [eq,sum_pair hne] at hh
  rw [eq] at hc'
  have hl : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  have hn := R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))
  unfold face
  rw [min_eq_right (le_of_not_ge hv),min_eq_right (le_of_not_ge hw)]
  linarith only [hc',hh,hl,hn,q.extra_nn U]

theorem OrientedBlock.sole_bill (b : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : J ∩ q.ordinary = {U}) (hi : (q.isolates J).card = 2)
    (hc : B.completionCap J < 0.1)
    (hk : H ⊆ T) (hf : H \ q.trialEdges T J = H) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (b.bill G).shared + q.blockLosses J + q.overcharge J -
      (b.bill G).dPlus + 0.2 := by
  have ht : b.dirs.tests U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨e,hem,rfl,rfl⟩ := b.dirs.held_mem.mp hv
    have hn : e ∈ H \ q.trialEdges T J := by rw [hf]; exact hem
    exact (mem_sdiff.mp hn).2 (mem_filter.mpr
      ⟨hk hem,_,_,b.dirs.admissible _ hv',b.dirs.actual e hem⟩)
  have h₀ : 0 ≤ b.dirs.testCharge G U :=
    add_nonneg (b.dirs.weight_nn G U) (mul_nonneg Incidence.paperPolicy.nonneg
      (ite_nonneg le_rfl (ite_nonneg (by norm_num) le_rfl)))
  have h₁ := b.dirs.bypass_le G b.bypass U
  rw [ht,sum_empty] at h₁
  have hh : testMass x U (b.dirs.held U) ≤ testMass x U (usable R.graph J U) :=
    sum_le_sum_of_subset_of_nonneg (b.dirs.held_sub U) (fun _ _ _ => face_nn ..)
  rw [b.shared_total G hx hj,b.dirs.deficit_eq,blockLosses,overcharge]
  simp only [bill,he,sum_singleton]
  linarith only [hh,sole_faces hx hq hj he hi hc,h₀,h₁]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.sole_faces
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.sole_bill
