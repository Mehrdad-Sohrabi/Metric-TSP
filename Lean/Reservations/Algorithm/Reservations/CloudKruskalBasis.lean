import Reservations.CloudKruskalRims
import Reservations.CloudKruskalLocked

/-! # Acyclicity of the contracted strings and the protected test edges -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace RimSelection
variable (L : q.RimSelection J T)

theorem fixed_sub : L.base ∪ L.fixed ⊆ q.heavyPool J :=
  union_subset sdiff_subset (inter_subset_left.trans L.E_sub)

theorem fixed_acyclic (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (edgeGraph (L.base ∪ L.fixed)).IsAcyclic := by
  let K := L.base ∪ L.fixed
  have ok : K ⊆ TSPGap.edgeFinset q.final.card :=
    L.fixed_sub.trans (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  obtain ⟨F,f,keep⟩ := Paths.Graphic.extend ok (show T ∩ K ⊆ K from inter_subset_right)
    (isAcyclic_of_subset inter_subset_left t.acyclic)
  have all : K ⊆ F := by
    intro e he
    by_contra miss
    have nt : e ∉ T := fun hit => miss (keep (mem_inter.mpr ⟨hit,he⟩))
    have nh : e ∉ H := fun hit => nt (hk hit)
    have hp := L.fixed_sub he
    obtain ⟨A,sk,ha⟩ := mem_biUnion.mp
      (q.omitted_cover (H:=H) hj.1 (mem_sdiff.mpr ⟨hp,nh⟩))
    have astr := (mem_filter.mp sk).1
    have rim : e ∈ q.rimLinks J A :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hi => nh (q.no_internal_cycle hj h hi)⟩
    have untested := L.untested A astr e rim (fun hit => nt (mem_filter.mp hit).1)
    have out : L.pick A ∉ K := by
      intro hit
      rcases mem_union.mp hit with hb|hz
      · exact (mem_sdiff.mp hb).2 (L.pick_mem astr)
      exact untested (mem_inter.mp hz).2
    have np : L.pick A ∉ F := fun hit => out (f.sub hit)
    have ne : e ≠ L.pick A := fun eq => out (eq ▸ he)
    have sep := q.rim_separates hj astr (L.mem A astr) rim
      (insert_subset (L.E_sub (L.pick_mem astr)) (f.sub.trans L.fixed_sub))
      (mem_insert_self _ _) (fun hit => miss ((mem_insert.mp hit).resolve_left ne))
    rw [erase_insert np] at sep
    apply sep
    induction e using Sym2.ind with
    | _ i j =>
      change (edgeGraph F).Reachable i j
      rw [f.reach]
      exact (edgeGraph_adj.mpr ⟨he,(q.pool_ends hp).1⟩).reachable
  exact isAcyclic_of_subset all f.acyclic

theorem base_acyclic (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (edgeGraph L.base).IsAcyclic :=
  isAcyclic_of_subset subset_union_left (L.fixed_acyclic hj h t hk)

theorem trial_sub : q.heavyPool J ∩ q.trialEdges T J ⊆ L.base ∪ L.fixed := by
  intro e he
  by_cases hit : e ∈ L.E
  · exact mem_union_right _ (mem_inter.mpr ⟨hit,(mem_inter.mp he).2⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp he).1,hit⟩)

theorem M_nn (e : Label q.final.card) : 0 ≤ L.M e := (le_fold_max _).mpr (.inl le_rfl)

theorem exchange (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (p : Vec q.final.card)
    (pn : ∀ e ∈ L.E, 0 ≤ p e)
    (bound : ∀ S ⊆ L.E, (∑ e ∈ S, p e) ≤ rank L.base S)
    (total : (∑ e ∈ L.E, p e) = rank L.base L.E) :
    ∃ F, Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      (∑ e ∈ L.E, (1-p e)*L.M e) ≤ ∑ e ∈ (L.E \ F) ∪ L.fixed, L.M e := by
  have ok : L.base ∪ L.E ⊆ TSPGap.edgeFinset q.final.card := by
    rw [L.base_union]
    exact inter_subset_right.trans ((q.block_sub J).trans q.F_sub)
  have result := fractional_locked_paid ok L.base_disjoint
    (show L.fixed ⊆ L.E from inter_subset_left) (L.fixed_acyclic hj h t hk)
    L.M p (fun e _ => L.M_nn e) pn bound total
  rwa [L.base_union] at result

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.fixed_acyclic
#print axioms Reservations.Bands.Region.Schedule.RimSelection.exchange
