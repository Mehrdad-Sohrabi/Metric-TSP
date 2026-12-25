import Reservations.SiteNextAdmission
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Simultaneous activation with displacement exchange independent of
the removal order. The restoration graph of a test is needed for its
allowed labels. A displaced original edge only needs its ends connected
after every active connector has been restored. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open TSPGap Finset Classical RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 600000
variable {n M m k : ℕ} {P : Plan n M} (D : SiteData P m k)

/-- Every cut of the retained graph crossed by a displaced edge is also
crossed by one of the three links of some connector displacing such an edge.
This single condition handles all binary choices of the active set. -/
def CutPass : Prop :=
  ∀ A : Finset (Fin n), (∀ f ∈ D.base, f ∉ cutEdges A) →
    (∃ l, D.e l ∈ cutEdges A) →
      ∃ l, D.e l ∈ cutEdges A ∧ (D.pair l ∈ cutEdges A ∨ D.keepOn l ∈ cutEdges A ∨
        D.reserveOn l ∈ cutEdges A)

/-- Only the two shores of the reserved link have to be joined at its test. -/
def StableLabels : Prop :=
  ∀ l, ∃ X Y, Joined D.base X ∧ Joined D.base Y ∧
    Links X Y (D.reserveOn l) ∧ ∀ f ∈ D.S l .on, Links X Y f

theorem cut_preserves (h : D.CutPass) (a : Fin k → Action) :
    Preserves P.G (D.actRes a) := by
  intro A miss f hf crossing
  have start : ∀ g ∈ D.start a, g ∉ cutEdges A :=
    fun _ hg => miss _ (Multiset.mem_add.mpr (.inl (D.start_mem_core hg)))
  have base : ∀ g ∈ D.base, g ∉ cutEdges A :=
    fun _ hg => start _ (Multiset.mem_add.mpr (.inl hg))
  rw [D.split] at hf
  rcases Multiset.mem_add.mp hf with hb|he
  · exact base _ hb crossing
  obtain ⟨i,_,rfl⟩ := mem_copies.mp he
  obtain ⟨l,hit,edge⟩ := h A base ⟨i,crossing⟩
  have on : a l = .on := by
    by_contra no
    refine start _ (Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨l,mem_univ _,?_⟩))) hit
    cases hs : a l
    · exact absurd hs no
    · simp [offE]
    · simp [offE]
  rcases edge with hp|hk|hr
  · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,on⟩,rfl⟩))))) hp
  · have hk' := D.fixed_mem_core a l
    rw [on] at hk'
    exact miss _ (Multiset.mem_add.mpr (.inl hk')) hk
  have hr' : D.reserved l (a l) ∈ D.actRes a :=
    Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,on⟩,rfl⟩))
  rw [on] at hr'
  exact miss _ hr' hr

theorem cut_disp (h : D.CutPass) (a : Fin k → Action) (l : Fin k) (u v : Fin n)
    (eq : D.e l = s(u,v)) : (support (D.actRes a)).Reachable u v := by
  have hf : D.e l ∈ P.G := by
    rw [D.split]
    exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))
  exact (D.cut_preserves h a).reach (reach_of_mem hf eq)

theorem stable_allowed (h : D.StableLabels) (a : Fin k → Action) (l : Fin k)
    (on : a l = .on) : D.mixAllowed a l = D.S l .on := by
  obtain ⟨X,Y,hx,hy,link,allow⟩ := h l
  have sub : ∀ f ∈ D.base, f ∈ D.mixRest a l :=
    fun _ hf => D.start_rest a l (Multiset.mem_add.mpr (.inl hf))
  have hr : Links X Y (D.reserved l (a l)) := by rw [on]; exact link
  refine (D.mixAllowed_eq a l ?_).trans (by rw [on])
  intro f hf
  rw [on] at hf
  exact D.links_mix_of_joined a l (joined_mono hx sub) (joined_mono hy sub) hr (allow _ hf)

end Reservations.Incidence.Plan.SiteData

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
set_option maxHeartbeats 600000
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

theorem cut_valid (D : SiteData Q.plan m k) (hf : ∀ l, FinalLabel (D.site l) (D.e l))
    (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on)) (hcard : m + k = Ps.m)
    (h : D.CutPass) : SiteValidMix D := by
  have he : ∀ l, LiveLabel (D.site l) (D.e l) := fun l => liveLabel_of_final (hf l)
  have ends (i : Fin k) (X : Piece n) (hX : X = Q.plan.U (D.site i) ∨ X = Q.plan.W (D.site i)) :
      X ∈ (Ps.step (D.site i)).ends := by
    rcases hX with rfl|rfl
    · exact Q.U_end _
    · exact Q.W_end _
  refine ⟨D.cover_of_card hcard,fun a l _ => D.cut_disp h a l,hAB,
    fun l => Q.final_missesU (hf l),fun l => Q.final_missesW (hf l),?_,?_,?_⟩
  · intro i l h X hX
    have dec := Ps.decided_of_lt (D.anti h)
    have nc : ∀ f, LiveLabel (D.site l) f → f ∉ cutEdges X := by
      rintro f ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩
      exact Ps.not_cross dec hA hB hu hv (ends i X hX)
    exact ⟨nc _ (Q.site_live D he l _ (.inl rfl)),nc _ (Q.site_live D he l _ (.inr (.inl rfl))),
      nc _ (Q.site_live D he l _ (.inr (.inr (.inl rfl)))),
      nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inl rfl))))),
      nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inr rfl)))))⟩
  · intro o i h X hX
    obtain ⟨ha,hb,_⟩ := Q.labels_below h (ends i X hX)
    exact ⟨ha,hb⟩
  intro l o f hf' hc
  obtain ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩ := Q.site_live D he l f hf'
  exact Ps.crossing_index hA hB hu hv (Q.U_end o) hc
end Reservations.Bands.Schedules.Realized

namespace Reservations.Assembly.Discount.Cutoff.Selection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)

theorem cut_financed (cut : (B.family full).CutPass) (stable : (B.family full).StableLabels) :
    increment (B.family full) ≤ offerGain W := by
  have routed : Routed (B.family full) :=
    ⟨fun l => (B.inc _ (B.mem l)).1,(B.family full).stable_allowed stable,fun _ => rfl,
      fun _ => rfl,fun l => ⟨_,L.final_sub _ _ (B.second full l).final,rfl⟩,
      fun l => ⟨_,L.final_sub _ _ (B.first full l).final,rfl⟩⟩
  exact offer_ge routed (W.cut_valid (B.family full) (fun l => B.final _ (B.mem l))
    (fun l => L.principal_disjoint_U _) B.card cut)

end Reservations.Assembly.Discount.Cutoff.Selection
#print axioms Reservations.Assembly.Discount.Cutoff.Selection.cut_financed
