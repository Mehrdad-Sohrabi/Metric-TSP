import Reservations.PathCycleRanks

/-!
# A rank inequality spending excess only on the selected support
We restrict the mass in each cut to the given edges before applying the
rank inequality. This removes the excess of all isolated children.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {H : Labels q.final.card} {V : Finset (Piece n)}

def Supported (H : Labels q.final.card) (V : Finset (Piece n)) :=
  ∀ e ∈ H, ∀ i ∈ e, q.U i ∈ V

variable {q} in
theorem Supported.induced (h : q.Supported H V) :
    q.Supported (Paths.Search.induced q.F H) V := by
  have step {i j} (hr : (edgeGraph H).Reachable i j) (hne : i ≠ j) : q.U j ∈ V := by
    have hh : i = j ∨ q.U j ∈ V := by
      refine propagate_reachable hr (fun k => i = k ∨ q.U k ∈ V) (.inl rfl) ?_
      exact fun u v _ ha => .inr (h _ (edgeGraph_adj.mp ha).1 v (Sym2.mem_mk_right u v))
    exact hh.resolve_left hne
  intro e he i hi
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hf,hr⟩ := mem_filter.mp he
    have hn : u ≠ v := by simpa [TSPGap.edgeFinset] using q.F_sub hf
    change (edgeGraph H).Reachable u v at hr
    rcases Sym2.mem_iff.mp hi with rfl|rfl
    · exact step hr.symm hn.symm
    exact step hr hn

theorem supported_rank (hx : x ∈ subtourLP n) (hs : H ⊆ q.F)
    (hv : q.Supported H V) (hf : V ⊆ q.final) :
    2*(∑ e ∈ H, Incidence.mass x q.U e) ≤ 2*((q.final.card:ℝ) - numComp H) +
      (∑ U ∈ V, (cutSum x U - 2)) + topExtra R := by
  let z := fun e => if e ∈ H then Incidence.mass x q.U e else 0
  let p := fun i => if q.U i ∈ V then cutSum x (q.U i)-2 else 0
  have hd (i j) (h : i ≠ j) :=
    R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))
  have hn (i) := (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty
  have hz (e : Label q.final.card) : 0 ≤ Incidence.mass x q.U e := by
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  have hz' (e) : 0 ≤ z e := ite_nonneg (hz e) le_rfl
  have hh : (∑ e ∈ H, z e) = ∑ e ∈ H, Incidence.mass x q.U e :=
    sum_congr rfl fun e he => ite_eq_left he
  have hp : (∑ i, p i) = ∑ U ∈ V, (cutSum x U - 2) := by
    change (∑ i, if q.U i ∈ V then cutSum x (q.U i)-2 else 0) = _
    rw [q.reindex (fun U => if U ∈ V then cutSum x U - 2 else 0),← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hf]
  have local_cut (S : Finset (Fin q.final.card)) (hS : S.Nonempty) :
      (∑ e ∈ insideEdges S, z e) ≤ S.card - 1 + (∑ i ∈ S, p i)/2 +
        (if S = univ then topExtra R else 0)/2 := by
    let W := S.filter (fun i => q.U i ∈ V)
    have hW : W ⊆ S := filter_subset _ _
    have pos : 0 ≤ if S = univ then topExtra R else 0 :=
      ite_nonneg (topExtra_nn R) le_rfl
    have h₁ : (∑ e ∈ insideEdges S, z e) ≤ ∑ e ∈ insideEdges W, Incidence.mass x q.U e := by
      unfold z
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hz e
      intro e he
      obtain ⟨hh',he⟩ := mem_filter.mp he
      obtain ⟨ho,hi⟩ := mem_insideEdges.mp hh'
      exact mem_insideEdges.mpr ⟨ho,fun i hi' => mem_filter.mpr ⟨hi i hi',hv e he i hi'⟩⟩
    have h₂ : (∑ i ∈ S, p i) = ∑ i ∈ W, (cutSum x (q.U i) - 2) := (sum_filter ..).symm
    refine h₁.trans ?_
    rw [h₂]
    rcases W.eq_empty_or_nonempty with he|he
    · have hv' : insideEdges W = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun e he' => ?_
        induction e using Sym2.ind with
        | _ i j =>
          have h := (mem_insideEdges.mp he').2 i (Sym2.mem_mk_left i j)
          exact notMem_empty _ (he ▸ h)
      rw [hv',sum_empty,he,sum_empty]
      have hcard : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hS
      linarith only [hcard,pos]
    by_cases hu : W = univ
    · have ht : S = univ := univ_subset_iff.mp (hu ▸ hW)
      rw [hu,ht,ite_eq_left rfl,sum_sub_distrib,sum_const,nsmul_eq_mul]
      have hc := Incidence.cut_partition x q.U hd univ
      linarith only [hc,q.leftover hx]
    have hk := Incidence.cut_rank hx q.U hn hd W he hu
    have hcard : (W.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hW
    linarith only [hk,hcard,pos]
  rcases lt_or_ge 1 (numComp H) with h|h
  · have h₂ := RecursiveTSP.Price.defective_rank (hs.trans q.F_sub) h z p hz'
      (fun S hS hne => by simpa only [ite_eq_right hne,zero_div,add_zero] using local_cut S hS)
    linarith only [h₂,hp,hh,topExtra_nn R]
  obtain ⟨U,hU⟩ := q.final_nonempty
  obtain ⟨i,_⟩ := q.U_onto hU
  have hu := local_cut univ ⟨i,mem_univ i⟩
  rw [ite_eq_left rfl,card_univ,Fintype.card_fin] at hu
  have hr : H ⊆ insideEdges univ := by rw [insideEdges_univ]; exact hs.trans q.F_sub
  have hn' := sum_le_sum_of_subset_of_nonneg hr (f := z) (fun e _ _ => hz' e)
  have h' : (numComp H : ℝ) ≤ 1 := by exact_mod_cast h
  linarith only [hn',hu,h',hh,hp]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.supported_rank
