import Reservations.CloudKruskalBasis

/-! # Constructing the representatives at maximum-loss ordinary ends -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

theorem rim_at_end (hj : J ∈ q.cyclic) (ha : A ∈ q.strings J)
    (hu : U ∈ q.stringOrdEnds J A) :
    ∃ e ∈ q.rimLinks J A, U ∈ Sym2.map q.U e := by
  obtain ⟨⟨X,Y⟩,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hx,hy,xy⟩ := directed_mem.mp h
  have sub := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,rfl⟩ := q.U_onto (sub (mem_inter.mp (component_sub ha hx)).1)
  obtain ⟨j,rfl⟩ := q.U_onto (sub (mem_sdiff.mp hy).1)
  obtain ⟨hj',ho⟩ := mem_inter.mp (component_sub ha hx)
  have hp := q.core_pool hj hj' (mem_sdiff.mp hy).1 ho xy
  exact ⟨s(i,j),mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,i,Sym2.mem_mk_left _ _,hx⟩,
    fun hi => (mem_sdiff.mp hy).2 ((mem_filter.mp hi).2 j (Sym2.mem_mk_right _ _))⟩,
    Sym2.mem_mk_left _ _⟩

theorem rimSelection_exists (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (T : Labels q.final.card) : Nonempty (q.RimSelection J T) := by
  have ends (A) (ha : A ∈ q.strings J) :
      ∃ U ∈ q.stringOrdEnds J A, q.loss U = q.stringEndMax J A := by
    obtain ⟨p,r,_,he⟩ := q.string_ends hj.1 (q.rim_two hj) ha
    have p₀ : p ∈ q.ends J A := by rw [he];simp
    have someEnd : (q.stringOrdEnds J A).Nonempty :=
      ⟨p.1,mem_image_of_mem _ p₀⟩
    obtain ⟨U,hu,top⟩ := exists_max_image _ q.loss someEnd
    have nn := q.loss_nn hx (q.blocks.sub _ (mem_filter.mp hj.1).1 (q.stringOrdEnds_sub ha hu))
    exact ⟨U,hu,le_antisymm ((le_fold_max _).mpr (.inr ⟨U,hu,le_rfl⟩))
      ((fold_max_le _).mpr ⟨nn,top⟩)⟩
  choose! u hu best using ends
  have chooseEdge (A) (ha : A ∈ q.strings J) :
      ∃ e ∈ q.rimLinks J A,
        (∀ p ∈ q.rimLinks J A, p ∉ q.trialEdges T J → e ∉ q.trialEdges T J) ∧
        (∀ p ∈ q.rimLinks J A, p ∉ q.trialEdges T J →
          u A ∈ Sym2.map q.U p → u A ∈ Sym2.map q.U e) := by
    by_cases hit : ∃ e ∈ q.rimLinks J A, e ∉ q.trialEdges T J ∧ u A ∈ Sym2.map q.U e
    · obtain ⟨e,he,nt,touch⟩ := hit
      exact ⟨e,he,fun _ _ _ => nt,fun _ _ _ _ => touch⟩
    by_cases any : ∃ e ∈ q.rimLinks J A, e ∉ q.trialEdges T J
    · obtain ⟨e,he,nt⟩ := any
      exact ⟨e,he,fun _ _ _ => nt,fun p hp hn hh => (hit ⟨p,hp,hn,hh⟩).elim⟩
    obtain ⟨e,he,touch⟩ := rim_at_end hj.1 ha (hu A ha)
    exact ⟨e,he,fun p hp hn => (any ⟨p,hp,hn⟩).elim,fun _ _ _ _ => touch⟩
  let _ : Nonempty (Label q.final.card) := by
    let i : Fin q.final.card := ⟨0,card_pos.mpr q.final_nonempty⟩
    exact ⟨s(i,i)⟩
  choose! e he prop using chooseEdge
  exact ⟨e,u,he,hu,best,fun A ha => (prop A ha).1,fun A ha => (prop A ha).2⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.rimSelection_exists
