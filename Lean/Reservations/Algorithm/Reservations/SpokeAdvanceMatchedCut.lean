import Reservations.SpokeAdvanceMatchedEdge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A matching of demands admits independent activation on the original
edges. No ordering of the matched demands is needed. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 630000
set_option maxRecDepth 6400
variable {n : ℕ} {E F : Labels (n+1)} {u v : Fin (n+1)} {K : Piece (n+1)}
  {e : Label (n+1)} {ι : Type*} [DecidableEq ι] {S : Finset ι}
  {a b : ι → Fin (n+1)}

theorem side {M : Edges (n+1)} {A : Piece (n+1)}
    (miss : ∀ f ∈ M, f ∉ cutEdges A) (r : (support M).Reachable u v) :
    u ∈ A ↔ v ∈ A := by
  have step {x y} (r : (support M).Reachable x y) (hx : x ∈ A) : y ∈ A := by
    by_contra hy
    obtain ⟨p⟩ := r
    obtain ⟨d,_,ha,hb⟩ := p.exists_boundary_dart {z | z ∈ A} hx hy
    exact miss _ d.adj.1 (mem_cutEdges_iff''.mpr ⟨_,ha,_,mem_compl.mpr hb,rfl⟩)
  exact ⟨step r,step r.symm⟩

theorem separates {A : Piece (n+1)}
    (miss : ∀ f ∈ E, f ∉ cutEdges A) (link : Links (component E u) (component E v) e)
    (hit : e ∈ cutEdges A) : ¬ (u ∈ A ↔ v ∈ A) := by
  obtain ⟨p,hp,q,hq,eq⟩ := link
  have l := side (M:=E.val) miss (mem_component.mp hp)
  have r := side (M:=E.val) miss (mem_component.mp hq)
  intro h
  have he := l.symm.trans (h.trans r)
  obtain ⟨x,hx,y,hy,eq'⟩ := mem_cutEdges_iff''.mp hit
  rcases Sym2.eq_iff.mp (eq.symm.trans eq') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_compl.mp hy (he.mp hx)
  exact mem_compl.mp hy (he.mpr hx)

structure Choice (E F : Labels (n+1)) (S : Finset ι) (a b : ι → Fin (n+1))
    (edge : ι → Label (n+1)) : Prop where
  pool : ∀ i ∈ S, edge i ∈ F
  localEdge : ∀ i ∈ S, ∃ x ∈ edge i, component E x ∈ terminal E a b i
  distinct : Set.InjOn edge S
  pass : ∀ A : Piece (n+1), (∀ f ∈ E, f ∉ cutEdges A) →
    (∀ f ∈ F, f ∈ cutEdges A → ∃ i ∈ S, edge i = f) →
    (∃ i ∈ S, edge i ∈ cutEdges A) →
      ∃ i ∈ S, edge i ∈ cutEdges A ∧ ¬ (a i ∈ A ↔ b i ∈ A)

theorem Pairs.choose (P : Pairs E F S a b) : ∃ edge, Choice E F S a b edge := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S
      refine ⟨fun i => s(a i,b i),?_,?_,?_,?_⟩
      · simp
      · simp
      · exact fun _ h => (notMem_empty _ h).elim
      · simp
    obtain ⟨i,hi,e,he,q,touch,link⟩ := P.step ne
    obtain ⟨f,g⟩ := ih _ (erase_ssubset hi) q
    let d := fun j => if j = i then e else f j
    have di : d i = e := if_pos rfl
    have old {j} (hj : j ∈ S.erase i) : d j = f j := if_neg (mem_erase.mp hj).1
    have off {j} (hj : j ∈ S.erase i) : d j ≠ e := by
      rw [old hj]
      exact (mem_erase.mp (g.pool j hj)).1
    refine ⟨d,?_,?_,?_,?_⟩
    · intro j hj
      by_cases h : j = i
      · rw [h,di]; exact he
      have h' := mem_erase.mpr ⟨h,hj⟩
      rw [old h']
      exact mem_of_mem_erase (g.pool j h')
    · intro j hj
      by_cases h : j = i
      · rw [h,di]; exact touch
      have h' := mem_erase.mpr ⟨h,hj⟩
      rw [old h']
      exact g.localEdge j h'
    · intro j hj k hk eq
      by_cases h : j = i
      · by_contra ne
        exact off (mem_erase.mpr ⟨fun e => ne (h.trans e.symm),hk⟩)
          (eq.symm.trans ((congrArg d h).trans di))
      have h' := mem_erase.mpr ⟨h,hj⟩
      have k' : k ∈ S.erase i :=
        mem_erase.mpr ⟨fun t => off h' (eq.trans ((congrArg d t).trans di)),hk⟩
      exact g.distinct h' k' ((old h').symm.trans (eq.trans (old k')))
    intro A base covered hit
    have prior : ∀ y ∈ F.erase e, y ∈ cutEdges A → ∃ j ∈ S.erase i, f j = y := by
      intro y hy cross
      obtain ⟨j,hj,eq⟩ := covered _ (mem_of_mem_erase hy) cross
      have ne : j ≠ i := by
        rintro rfl
        exact (mem_erase.mp hy).1 (eq.symm.trans di)
      have h' := mem_erase.mpr ⟨ne,hj⟩
      exact ⟨j,h',(old h').symm.trans eq⟩
    by_cases other : ∃ j ∈ S.erase i, f j ∈ cutEdges A
    · obtain ⟨j,hj,cross,sep⟩ := g.pass A base prior other
      exact ⟨j,mem_of_mem_erase hj,(old hj).symm ▸ cross,sep⟩
    have clean : ∀ y ∈ E ∪ F.erase e, y ∉ cutEdges A := by
      intro y hy cross
      rcases mem_union.mp hy with hb|hp
      · exact base y hb cross
      obtain ⟨j,hj,eq⟩ := prior y hp cross
      exact other ⟨j,hj,eq.symm ▸ cross⟩
    obtain ⟨j,hj,cross⟩ := hit
    have ji : j = i := by
      by_contra no
      have h' := mem_erase.mpr ⟨no,hj⟩
      exact other ⟨j,h',old h' ▸ cross⟩
    subst j
    exact ⟨i,hi,cross,separates clean link (di ▸ cross)⟩

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Pairs.choose
