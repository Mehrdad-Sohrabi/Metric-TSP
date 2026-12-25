import Reservations.PathAdvanceTurnFar

/-!
# Counting reverse interval interiors

Distinct reverse centers are exposed through the common interior point.
Each occurs at most twice. The resulting factor four is sufficient
because reversed costs have weight one fifth.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}
namespace MissBatch.Intervals.TurnIntervals
variable {M : q.MissBatch H T J} {A : M.Intervals} (B : A.TurnIntervals)

theorem interior_route (hu : U ∈ A.reversals) (hw : W ∈ B.inside U) :
    (remaining R.graph (B.support U)).Reachable W (A.atTip U) := by
  have s := B.segment U hu
  have hj := M.path.g.rel.1
  have hu' := (mem_inter.mp ((A.revArrow hu).owner)).1
  have hw' := (mem_inter.mp (s.inside hw)).1
  have r := (mem_filter.mp hj).2.erase _ s.tip _
    (mem_erase.mpr ⟨fun e => s.right (e ▸ hw),hw'⟩) _ (mem_erase.mpr ⟨s.different,hu'⟩)
  let G := remaining R.graph (B.support U)
  have h : G.Reachable W (A.atTip U) ∨ A.atTip U ∈ B.inside U ∧ G.Reachable W (A.atTip U) := by
    refine propagate_reachable r (fun V => G.Reachable W (A.atTip U) ∨ V ∈ B.inside U ∧ G.Reachable W V)
      (.inr ⟨hw,.refl _⟩) ?_
    intro V Y ih he
    rcases ih with h|⟨hv,hr⟩
    · exact .inl h
    have hn : Y ∈ q.neighbors V := mem_filter.mpr ⟨q.blocks.sub _ (mem_filter.mp hj).1
      (mem_erase.mp he.2.2).2,he.1⟩
    have step (hy : Y ∈ B.support U) : G.Reachable W Y :=
      hr.trans (Adj.reachable (show G.Adj V Y from ⟨he.1,mem_insert_of_mem hv,hy⟩))
    rcases mem_insert.mp (s.closed V hv hn) with rfl|h'
    · exact .inl (step (mem_insert_self _ _))
    have hy := (mem_insert.mp h').resolve_left (mem_erase.mp he.2.2).1
    exact .inr ⟨hy,step (mem_insert_of_mem hy)⟩
  exact h.resolve_right fun hh => s.left hh.1

def passing (W) := A.reversals.filter fun U => W ∈ B.inside U

def centers (W) := (B.passing W).image A.atTip

theorem centers_sub (W) : B.centers W ⊆ J ∩ q.ordinary := by
  intro U hu
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
  exact (A.revArrow (mem_filter.mp hv).1).owner

theorem centers_le (W) : (B.centers W).card ≤ 2 := by
  refine M.path.exposed_le (B.centers_sub W) ?_
  intro L hl
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hl
  have a := A.revArrow (mem_filter.mp hu).1
  obtain ⟨Z,hz,hzu⟩ := a.chord
  have hzo := (mem_sdiff.mp (mem_filter.mp hz).1).2
  have step (K) (hk : K ∈ (B.centers W).erase (A.atTip U)) :
      (remaining R.graph ((J.erase (A.atTip U)).erase Z)).Reachable W K := by
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hk
    obtain ⟨vr,hw⟩ := mem_filter.mp hv
    refine (B.interior_route vr hw).mono (remaining_mono _ ?_)
    intro Y hy
    obtain ⟨hy',hyo⟩ := mem_inter.mp (B.support_sub vr hy)
    refine mem_erase.mpr ⟨fun e => hzo (e ▸ hyo),mem_erase.mpr ⟨?_,hy'⟩⟩
    rcases mem_insert.mp hy with rfl|h
    · exact hne
    exact fun e => a.not_inside (A.revArrow vr) (B.segment V vr) (e ▸ h)
  exact ⟨Z,hz,hzu,fun _ hv _ hy => (step _ hv).symm.trans (step _ hy)⟩

theorem passing_le (W) : (B.passing W).card ≤ 4 := by
  have maps : ∀ U ∈ B.passing W, A.atTip U ∈ B.centers W := fun _ h => mem_image_of_mem _ h
  have eq := sum_fiberwise_of_maps_to (g:=A.atTip) maps (fun _ => (1:ℕ))
  have h := sum_le_sum (s:=B.centers W) (fun L hl => show
      ((B.passing W).filter fun V => A.atTip V = L).card ≤ 2 from
    by
      refine le_trans ?_ (A.tip_degree (B.centers_sub W hl))
      exact card_le_card (fun V hv => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩))
  simp only [sum_const,smul_eq_mul,mul_one] at eq h
  rw [eq] at h
  have := B.centers_le W
  omega

theorem coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, ∑ V ∈ B.inside U, q.loss V) ≤ 4*M.freeLoss := by
  have eq (U) (hu : U ∈ A.reversals) :
      (∑ V ∈ B.inside U, q.loss V) = ∑ V ∈ M.free, if V ∈ B.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (B.inside_free hu)]
  rw [sum_congr rfl eq,sum_comm,freeLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((B.passing V).card:ℝ) ≤ 4 := by exact_mod_cast B.passing_le V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hv).1).2))

end MissBatch.Intervals.TurnIntervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.TurnIntervals.coverage
