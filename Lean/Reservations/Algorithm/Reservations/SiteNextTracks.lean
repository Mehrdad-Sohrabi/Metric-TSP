import Reservations.SiteNextPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Simultaneous compatibility under arbitrary deactivations (§12.5)

The static test at a site uses the base after restoring only the
earlier displaced edges. Every such restoration can instead use the
earlier connector or its deactivated edge. Thus the test holds in
every mixed product graph, including every forward parity decision.
-/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

variable {n M m k : ℕ} {P : Plan n M} (D : SiteData P m k)

def previous (l : Fin k) : Edges n :=
  D.base + copies (univ.filter fun j => D.site j < D.site l) D.e

def frame (l : Fin k) : Edges n :=
  D.previous l + {D.pair l} + {D.keepOn l}

def Crossing (l : Fin k) : Prop :=
  ∃ X Y, Joined (D.frame l) X ∧ Joined (D.frame l) Y ∧
    Links X Y (D.reserveOn l) ∧ Links X Y (D.e l) ∧ ∀ f ∈ D.S l .on, Links X Y f

variable {l j : Fin k} {a : Fin k → Action}
theorem start_rest (a : Fin k → Action) (l : Fin k)
    {f : Label n} (hf : f ∈ D.start a) : f ∈ D.mixRest a l :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
    (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf)))))))))

theorem fixed_rest (l : Fin k) (h : a j = .on) :
    D.keepOn j ∈ D.mixRest a l := by
  have hfix : D.keepOn j = D.fixedOf j (a j) := by rw [h]; rfl
  rw [hfix]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
    (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨j,mem_univ _,rfl⟩))))))))))

theorem pair_rest (l : Fin k) (h : a j = .on) :
    D.pair j ∈ D.mixRest a l :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
    (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))))))))

theorem off_rest (l : Fin k) (h : a j ≠ .on) :
    D.e j ∈ D.mixRest a l := by
  apply D.start_rest
  refine Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨j,mem_univ _,?_⟩))
  cases hj : a j
  · exact absurd hj h
  · simp [offE]
  · simp [offE]

theorem earlier_rest (hl : a l = .on) (hj : a j = .on) (lt : D.site j < D.site l) :
    D.reserveOn j ∈ D.mixRest a l := by
  have hr : D.reserveOn j = D.reserved j (a j) := by rw [hj]; rfl
  have hkey : toLex (D.mixPos a j,D.mixRank a j) < toLex (D.mixPos a l,D.mixRank a l) := by
    simp only [mixPos,mixRank,hj,hl,ite_true]
    exact Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_of_le_of_lt le_rfl lt)
  rw [hr]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (mem_copies.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hkey⟩,rfl⟩))))))

theorem frame_rest (all : ∀ i, D.Crossing i) (hl : a l = .on) (hj : a j = .on)
    (le : D.site j ≤ D.site l) : EndsJoined (D.frame j) (D.mixRest a l) := by
  induction j using WellFounded.induction (measure (fun j => (D.site j).val)).wf with
  | h j ih =>
    intro f hf u v eq
    rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · exact reach_of_mem (D.start_rest a l (Multiset.mem_add.mpr (.inl hf))) eq
        obtain ⟨i,hi,rfl⟩ := mem_copies.mp hf
        have lt := (mem_filter.mp hi).2
        by_cases on : a i = .on
        · have gt := lt.trans_le le
          have e : EndsJoined (D.frame i) (D.mixRest a l) := ih i lt on gt.le
          obtain ⟨X,Y,hX,hY,hres,hdisp,_⟩ := all i
          have joined := joined_union_link (joined_of_endsJoined hX e) (joined_of_endsJoined hY e)
            (D.earlier_rest hl on gt) hres
          obtain ⟨p,hp,q,hq,hpq⟩ := hdisp
          have bridge := joined p (mem_union_left _ hp) q (mem_union_right _ hq)
          rcases Sym2.eq_iff.mp (eq.symm.trans hpq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact bridge
          · exact bridge.symm
        · exact reach_of_mem (D.off_rest l on) eq
      · exact reach_of_mem (D.pair_rest l hj) ((Multiset.mem_singleton.mp hf).symm.trans eq)
    · exact reach_of_mem (D.fixed_rest l hj) ((Multiset.mem_singleton.mp hf).symm.trans eq)

theorem crossing_mixed (all : ∀ i, D.Crossing i) (hl : a l = .on) :
    Links (D.mixA a l) (D.mixB a l) (D.e l) ∧ D.mixAllowed a l = D.S l .on := by
  obtain ⟨X,Y,hX,hY,hres,hdisp,hallow⟩ := all l
  have pass := D.frame_rest all hl hl le_rfl
  have r : Links X Y (D.reserved l (a l)) := by rw [hl]; exact hres
  have test := fun {f} => D.links_mix_of_joined a l
    (joined_of_endsJoined hX pass) (joined_of_endsJoined hY pass) r (f := f)
  refine ⟨test hdisp,(D.mixAllowed_eq a l ?_).trans (by rw [hl])⟩
  intro f hf
  rw [hl] at hf
  exact test (hallow f hf)

end Reservations.Incidence.Plan.SiteData
#print axioms Reservations.Incidence.Plan.SiteData.crossing_mixed
