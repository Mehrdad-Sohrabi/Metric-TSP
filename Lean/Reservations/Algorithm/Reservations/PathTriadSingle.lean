import Reservations.PathTriadPaid

/-!
# A single string beside an isolate
The poles cannot be joined by a usable edge, since deleting them would
isolate the remaining terminal. All three terminals are unmarked.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

namespace Triad
variable (g : q.Triad J)
include g

theorem no_core_poles (hu : U ∈ q.poles J) (hv : V ∈ q.poles J)
    (link : V ∈ usable R.graph J U) : False := by
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card by rw [g.one];decide)
  have hw' := mem_sdiff.mp (mem_filter.mp hw).1
  obtain ⟨hV,ha,hc⟩ := mem_usable.mp link
  have hU := (mem_sdiff.mp (pole_is_terminal hu)).1
  have h₁ : W ≠ U := fun e => (mem_sdiff.mp hu).2 (e ▸ hw)
  have h₂ : W ≠ V := fun e => (mem_sdiff.mp hv).2 (e ▸ hw)
  have hwJ := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hw'.1⟩⟩
  have he : usable R.graph J W = {U,V} := by
    rw [g.degree hw]
    refine (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) ?_).symm
    rw [card_pair ha.ne,g.two]
  obtain ⟨X,hx⟩ := g.rel.2.1
  obtain ⟨hx,hxo⟩ := mem_inter.mp hx
  have hX : X ∈ (J.erase U).erase V := mem_erase.mpr
    ⟨fun h => (mem_sdiff.mp (pole_is_terminal hv)).2 (h ▸ hxo),mem_erase.mpr
      ⟨fun h => (mem_sdiff.mp (pole_is_terminal hu)).2 (h ▸ hxo),hx⟩⟩
  have hWX : W = X := by
    refine propagate_reachable (hc _ hwJ _ hX) (fun Y => W = Y) rfl ?_
    intro A B h hab
    subst A
    obtain ⟨hb,hb'⟩ := mem_erase.mp hab.2.2
    obtain ⟨hb₁,hb₂⟩ := mem_erase.mp hb'
    have hn : B ∉ usable R.graph J W := by simp only [he,mem_insert,mem_singleton,hb,hb₁,or_self,not_false_eq_true]
    exfalso
    apply chord_separates (mem_filter.mp g.rel.1).2 hw'.1 he hb₂ hab.1 hn
    exact Adj.reachable (show (remaining R.graph ((J.erase W).erase B)).Adj U V from
      ⟨ha,mem_erase.mpr ⟨hb₁.symm,mem_erase.mpr ⟨h₁.symm,hU⟩⟩,
        mem_erase.mpr ⟨hb.symm,mem_erase.mpr ⟨h₂.symm,hV⟩⟩⟩)
  exact hw'.2 (hWX.symm ▸ hxo)

theorem unique_end (ha : A ∈ q.strings J) (hy : (Y,U) ∈ q.ends J A)
    (hz : (Z,U) ∈ q.ends J A) : Y = Z := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends g.rel.1 (q.relevant_two g.rel) ha
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hy).symm).trans (congrArg Prod.snd hz))).elim
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hz).symm).trans (congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem unmarked (hs : (q.strings J).card = 1) : q.marked J = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
  have ht := g.marked_sub hu
  obtain ⟨A,ha⟩ := card_eq_one.mp hs
  obtain ⟨W,hw⟩ := card_eq_one.mp g.one
  have hA : A ∈ q.strings J := ha.symm ▸ mem_singleton_self _
  obtain ⟨X,hX,h₀⟩ := g.hits hA ht
  have sub : usable R.graph J U ⊆ {W,X} := by
    intro V hv
    obtain ⟨hV,h₁⟩ := mem_usable.mp hv
    by_cases ho : V ∈ q.ordinary
    · have hh : J ∩ q.ordinary = A := by
        have he : (q.strings J).biUnion id = J ∩ q.ordinary := clusters_biUnion ..
        rw [ha,singleton_biUnion] at he
        exact he.symm
      have hV' : V ∈ A := hh ▸ mem_inter.mpr ⟨hV,ho⟩
      have he := g.unique_end hA (directed_mem.mpr ⟨hV',pole_is_terminal ht,
        (show (core R.graph J).Adj U V from h₁).symm⟩)
        (directed_mem.mpr ⟨hX,pole_is_terminal ht,h₀⟩)
      exact mem_insert_of_mem (mem_singleton.mpr he)
    have hi : V ∈ q.isolates J := by
      by_contra hi
      exact g.no_core_poles ht (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hV,ho⟩,hi⟩) hv
    exact mem_insert.mpr (.inl (mem_singleton.mp (hw ▸ hi)))
  have h₁ := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton,(mem_filter.mp hu).2.2.2.1] at h₁
  omega

theorem single_count (hs : (q.strings J).card = 1) : q.cycles J = 0 := by
  have := g.rank
  omega

end Triad

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem single_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (hm : (q.strings J).card = 1) :
    P.blockNet A G J + B.completionCap J + qE*q.hardLoss J +
      (q.hardLoss J - P.secondUse A J) ≤ 0.209*(P.failures J:ℝ) - 0.160 := by
  have hh := P.net_failures A G hx hq hs hsat g.rel
  have hk := g.components (B.basis _ (mem_filter.mp g.rel.1).1)
  rw [spare,g.unmarked hm,card_empty,g.three,hk,g.one] at hh
  push_cast at hh
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left g.rel.1]
    exact Nat.cast_nonneg _
  linarith only [hh,hg,q.direct_nonneg hx hq g.rel.1,B.refund_nn (mem_filter.mp g.rel.1).1]

theorem triad_capped (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (hm : (q.strings J).card = 1)
    (hc : 0.258 ≤ B.completionCap J) : P.blockNet A G J ≤ 0 := by
  have hb := (mem_filter.mp g.rel.1).1
  have hh := untested_count g.rel (P.order.priority hx hq J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  rw [skip_eq_cycles g.rel (B.basis _ hb),g.single_count hm,rankCost,g.three] at hh
  norm_num at hh
  have ht := P.single_net A G hx hq hs hsat g hm
  have hh' : (P.failures J:ℝ) ≤ 2 := by exact_mod_cast hh
  linarith only [hh',P.second_le A hx g.rel,ht,
    mul_nonneg qe_nonneg (q.hard_nn hx J),hc]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.triad_capped
