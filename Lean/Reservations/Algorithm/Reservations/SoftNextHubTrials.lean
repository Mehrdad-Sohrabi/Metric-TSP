import Reservations.SoftNextHub

/-!
# All terminal edges of intact strings are tested at a central isolate

After deleting the ordinary end, all its neighbors except the incident
terminal remain joined to its opposite neighbor along the retained string.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n} {A : Finset (Piece n)}
namespace CentralBlock
variable (g : q.CentralBlock J X)
include g
variable (hh : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
include hh t keep

theorem tested (f : q.Arm J A p r) (hi : q.StringIntact H J A)
    (hu : u ∈ A) (up : (core R.graph J).Adj u p) : p ∈ q.options T J u := by
  have hj := f.rel.1
  have ord := f.ordinary hu
  have ht : q.StringIntact T J A := Subset.trans hi keep
  have full : Residual.FullAt R.graph (q.indexed T) J u := by
    refine ⟨f.sub hu,q.ordinary_degree (mem_filter.mp hj).1 (f.sub hu) ord,?_⟩
    intro v hv
    exact ⟨fun h => q.basis_core hj hh (g.unchanged hh t keep (mem_inter.mpr ⟨f.sub hu,ord⟩) hv h),
      fun h => q.pole_intact_adj hj f.string ht hu hv (mem_usable.mp h).2⟩
  have pp := (mem_sdiff.mp f.left).1
  obtain ⟨z,act,_⟩ := full.has_other (q.indexed_forest t.acyclic) pp
    (q.pole_intact_adj hj f.string ht hu pp up)
  refine q.options_mem.mpr ⟨pp,ord,z,act,?_⟩
  have con : connectedOn (q.indexed T) A := by
    intro i hi' j hj'
    refine (component_connected f.string i hi' j hj').mono ?_
    intro x y e
    exact ⟨q.pole_intact_adj hj f.string ht e.2.1 (f.sub e.2.2) e.1,e.2⟩
  obtain ⟨w,hw,wr⟩ := f.finish
  have con' := Soft.attach con hw (q.pole_intact_adj hj f.string ht hw
    (mem_sdiff.mp f.right).1 wr).symm
  have region (y) (hy : y ∈ J) (uy : R.graph.Adj u y) (yp : y ≠ p) :
      y ∈ (insert r A).erase u := by
    have h := g.contained f hu hy uy
    simp only [mem_union,mem_insert,mem_singleton] at h
    exact mem_erase.mpr ⟨uy.ne.symm,mem_insert.mpr (by tauto)⟩
  have ht' := region z (mem_erase.mp act.right.1).2 act.right.2 act.different.symm
  have small : insert r A ⊆ J := insert_subset (mem_sdiff.mp f.right).1 f.sub
  have conn : connectedOn (q.indexed T) ((insert r A).erase u) := by
    refine suppress le_rfl con' ht' ?_
    intro y hy e
    have yp : y ≠ p := by
      intro eq
      subst y
      exact (mem_insert.mp (mem_erase.mp hy).2).elim f.ne (f.outside f.left)
    rw [(act.limited _ (small (mem_erase.mp hy).2) e).resolve_left yp]
  intro y hy uy yp
  exact (conn _ ht' _ (region _ hy uy yp)).mono (remaining_mono _ (erase_subset_erase _ small))

theorem failures_le (h : q.First H J) :
    (H \ q.trialEdges T J).card ≤ q.cycles J := by
  have cover : H \ q.trialEdges T J ⊆
      (q.skippedStrings H J).biUnion (fun A => q.rimLinks J A ∩ H) := by
    intro e he
    obtain ⟨he,nt⟩ := mem_sdiff.mp he
    have outside : e ∉ q.insideLinks J := by
      intro hi
      have pos : 0 < (q.innerMiss H T J).card :=
        card_pos.mpr ⟨e,mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,hi⟩,nt⟩⟩
      rw [g.no_inner hh t keep] at pos
      exact lt_irrefl _ pos
    obtain ⟨u,_,hu,_,eq,_⟩ := q.good_end g.rel.1 (hh.sub he) T
    let D := cluster (core R.graph J) (J ∩ q.ordinary) u
    have hd : D ∈ q.strings J := mem_image_of_mem _ hu
    have hm : u ∈ D := cluster_self _ hu
    have rim : e ∈ q.rimLinks J D := by
      obtain ⟨i,hi,eq'⟩ : ∃ i ∈ e, q.U i = u := by
        have hu' : u ∈ Sym2.map q.U e := by rw [eq];simp
        exact Sym2.mem_map.mp hu'
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hh.sub he,_,hi,eq'.symm ▸ hm⟩,outside⟩
    refine mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,?_⟩,mem_inter.mpr ⟨rim,he⟩⟩
    intro hi
    obtain ⟨i,j,rfl,endp⟩ := q.rim_orientation g.rel.1 hd rim
    obtain ⟨inD,hj,ij⟩ := directed_mem.mp endp
    obtain ⟨r,f⟩ := arm_of_end g.rel hd hj inD ij
    exact nt (mem_filter.mpr ⟨keep he,_,_,g.tested hh t keep f hi inD ij,rfl⟩)
  have one (A) (hA : A ∈ q.skippedStrings H J) : (q.rimLinks J A ∩ H).card ≤ 1 := by
    obtain ⟨hA,no⟩ := mem_filter.mp hA
    have sub := inter_subset_left (s₁:=q.rimLinks J A) (s₂:=H)
    by_contra! big
    have eq := eq_of_subset_of_card_le sub (by have := q.rim_count g.rel hA;omega)
    refine no fun e he => ?_
    by_cases ie : e ∈ q.insideLinks J
    · exact q.no_internal_cycle g.rel h ie
    exact (mem_inter.mp (eq.symm ▸ (show e ∈ q.rimLinks J A from mem_sdiff.mpr ⟨he,ie⟩))).2
  refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum one).trans ?_))
  rw [sum_const,smul_eq_mul,mul_one,q.skipped_eq_omitted g.rel.1 hh,poolOmitted,
    card_sdiff_of_subset hh.sub]
  have := q.cycles_eq g.rel hh
  omega

end CentralBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CentralBlock.failures_le
