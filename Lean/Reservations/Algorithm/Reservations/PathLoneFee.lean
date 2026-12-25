import Reservations.PathLoneCut

/-!
# A completion covering the isolate chord, and the unused increment
The maximum-cap completion can use a link to the isolate from any
ordinary vertex. The failed edge takes no part in the tests, so its
increment has not been charged elsewhere at the chosen owner.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Lone
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

variable (b : q.Lone H T J C W U X)
include b

theorem covered (hx : x ∈ subtourLP n) (hB : H = B.heavy J) (hc : B.completionCap J < 1) :
    q.bond q.F U W ≤ B.completionCap J := by
  have hn : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  rw [q.bond_rev q.F U W,bond]
  split
  next h =>
    obtain ⟨i,j,rfl,rfl,ha⟩ := h
    let e := s(i,j)
    have he := (edgeGraph_adj.mp ha).1
    have h₀ := b.L.base
    have hj := b.L.triad.rel.1
    have hb := (mem_filter.mp hj).1
    have he' : e ∈ q.blockEdges J :=
      q.block_mem.mpr ⟨he,(mem_sdiff.mp b.isolate).1,(mem_inter.mp b.owner).1⟩
    have hf := (q.block_sub J).trans q.F_sub
    have hs : insert e H ⊆ q.blockEdges J := insert_subset he' (h₀.sub.trans inter_subset_right)
    obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend (hs.trans hf) (subset_insert e H) h₀.acyclic
    have no (a) (hadj : (edgeGraph H).Adj i a) : False :=
      q.isolate_no_heavy hj h₀ b.L.iso (q.indexed_adj.mpr hadj)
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

theorem absent (D : q.HeavyDirections J H T) : X ∉ D.tests U := by
  intro h
  obtain ⟨h,hc⟩ := mem_inter.mp h
  obtain ⟨e,he,hu,hx⟩ := D.held_mem.mp h
  rw [← hu,← hx] at hc
  have eq : Sym2.map q.U e = s(X,U) := by
    rw [D.actual e he,hu,hx,Sym2.eq_swap]
  exact b.no_trial he eq (D.tested_edge b.L.keeps he hc)

theorem one_site (D : q.HeavyDirections J H T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then surcharge x X else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  have hj := b.L.triad.rel.1
  have hc : (∑ Z ∈ D.tests V, surcharge x Z) +
      (if V = U then surcharge x X else 0) ≤ q.extra V := by
    have hh := q.extra_le hj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    have hs : D.tests V ⊆ usable R.graph J V := inter_subset_left.trans (D.held_sub _)
    by_cases he : V = U
    · subst V
      rw [ite_eq_left rfl,add_comm,← sum_insert (b.absent D)]
      exact (sum_le_sum_of_subset_of_nonneg (insert_subset b.usable_link hs)
        (fun _ _ _ => surcharge_nn _)).trans hh
    rw [ite_eq_right he,add_zero]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => surcharge_nn _)).trans hh
  have h₀ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hv).2)
  have hs : D.testSlot V ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  linarith only [hc,D.test_debit G M hx hq hj hv,mul_le_mul_of_nonneg_right hs h₀]

theorem prescribed (B : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : B.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) ≤
      (B.bill G).shared + q.blockLosses J + q.overcharge J - (B.bill G).dPlus +
        (face x U X - surcharge x X) := by
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun V hv => b.one_site B.dirs G B.bypass hx hq hv
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left b.owner,B.dirs.tested_loss b.L.keeps hs,
    sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib] at h
  obtain ⟨e,he,heq⟩ := b.failed
  rw [B.shared_total G hx b.L.triad.rel.1,blockLosses,overcharge,
    ← sum_inter_add_sum_sdiff H (q.trialEdges T J),he,sum_singleton,cap,q.oriented_mass heq]
  simp only [OrientedBlock.bill,face]
  linarith only [h]

end Reservations.Bands.Region.Schedule.Lone
#print axioms Reservations.Bands.Region.Schedule.Lone.prescribed
