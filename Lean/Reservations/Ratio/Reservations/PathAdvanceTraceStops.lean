import Reservations.PathAdvanceTraceExit

/-!
# Paying trace obstructions with distinct referral directions

Every owner whose nonisolated chords require a stop is charged to
a different retained label. The count applies to the tree that
actually supplied the failed tests.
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

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem exit_unique (a : M.Exit U e) (b : M.Exit V e) : U = V := by
  obtain ⟨A,B,u,ua,ab,bo,bm,ub,l⟩ := a
  obtain ⟨C,D,v,vc,cd,do',dm,vd,k⟩ := b
  rcases Sym2.eq_iff.mp (l.symm.trans k) with ⟨ac,bd⟩|⟨ad,bc⟩
  · subst C D
    exact u.unique v ua vc (ub.trans vd.symm)
  subst D
  exact (ab.elim (fun h => h do') (fun h => dm h)).elim

theorem trace_count :
    M.traceStops.card ≤ 2*((q.terminals J).card-(q.isolates J).card-
      2*(q.heavyClasses H J).card) + 4*((q.heavyClasses H J).card-1) + 2*q.cycles J := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U hu => M.trace_exit (U:=U) hu
  refine (card_le_card_of_injOn key good ?_).trans M.path.referral_count
  intro U hu V hv eq
  exact M.exit_unique (loc U hu) (eq ▸ loc V hv)

theorem trace_count_contacts :
    M.traceStops.card ≤ 2*((q.terminals J).card-(q.isolates J).card-
      2*(q.heavyClasses H J).card) + 4*((q.heavyClasses H J).card-1) +
        2*(q.heavyClasses H J).card + q.cycles J := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U hu => M.trace_exit (U:=U) hu
  refine (card_le_card_of_injOn key good ?_).trans M.path.all_referrals
  intro U hu V hv eq
  exact M.exit_unique (loc U hu) (eq ▸ loc V hv)

theorem trace_segment (he : e ∈ M.fiber U) (ok : q.branchEligible H T J U (M.tip e))
    (free : U ∉ M.traceStops) : ∃ Z I, q.TwinSegment J U (M.tip e) Z I ∧
      M.tip e ∉ I ∧ ∀ V ∈ I, V ∉ M.claimants ∧ ¬q.MainContact H T J V := by
  have a := M.assigned he
  have uc : U ∈ M.claimants := mem_filter.mpr
    ⟨mem_filter.mpr ⟨a.owner,e,he⟩,e,he,ok⟩
  have clean : ¬q.traceObstruction H T J U (M.tip e) := by
    rintro ⟨Z,hz,_,zi,V,v,bad⟩
    have zj := q.witness_neighbors (mem_filter.mp M.path.rel.1).1
      (mem_inter.mp a.owner).1 (mem_inter.mp a.owner).2 hz
    exact free (mem_filter.mpr ⟨uc,Z,mem_sdiff.mpr ⟨zj,zi⟩,(q.neighbors_mem hz).2,V,v,bad⟩)
  obtain ⟨Z,I,s,xn,inside⟩ := (a.forward_trace ok).segment clean
  refine ⟨Z,I,s,xn,fun V hv => ⟨?_,(inside V hv).2⟩⟩
  exact M.no_interior (M.claimant_away uc) (mem_sdiff.mpr ⟨s.tip,s.apart⟩)
    (q.neighbors_mem s.supported).2 (inside V hv).1

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.trace_count
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.trace_segment
