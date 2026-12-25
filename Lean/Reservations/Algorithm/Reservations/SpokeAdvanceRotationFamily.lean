import Reservations.SpokeAdvanceRotation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A connector family in which the second member is tested on every
active site. The complementary ordinary list keeps all of its prices. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}

theorem final_subset (L : d.Schedules hx) (i : Fin L.m) :
    L.finalLabels i (L.V i) ⊆ betweenEdges (L.V i) (L.C i) := by
  intro e he
  obtain ⟨A,hA,heA⟩ := mem_biUnion.mp he
  have hAC : A ∈ (L.step i).C := (mem_filter.mp (L.final_sub i _ hA)).1
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (mem_inter.mp heA).1).2
  exact mem_filter.mpr ⟨mem_univ _,u,hu,v,mem_biUnion.mpr ⟨A,hAC,hv⟩,rfl⟩

variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
local notation "P" => plan W B.sites

def sideA (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.V (B.pick l)
  | .offLeft => L.V (B.pick l)
  | .offRight => L.U (B.pick l)

def sideB (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.C (B.pick l)
  | .offLeft => L.U (B.pick l) ∪ L.C (B.pick l)
  | .offRight => L.V (B.pick l) ∪ L.C (B.pick l)

def allow (l : Fin B.sites.card) : Action → Labels (n+1)
  | .on => L.finalLabels (B.pick l) (L.V (B.pick l))
  | .offLeft => L.offLabelsW (B.pick l)
  | .offRight => L.offLabels (B.pick l)

def family : SiteData (P) B.sitesᶜ.card B.sites.card where
  site := B.pick
  anti := B.reverse
  ord := B.keep
  mono := B.forward
  apart := B.apart
  e := B.displaced
  keepOn := B.leftLink full
  reserveOn := B.rightLink full
  A := sideA B
  B := sideB B
  S := allow B
  base := B.primary
  split := B.split
  keepOn_link := by
    intro l
    rw [(rotated W (B.mem l)).2.1]
    change Links _ (W.plan.C (B.pick l)) _
    rw [W.principal]
    exact L.anchorLink_links (L.final_sub _ _ (B.first full l).final)
  linkOn := fun l => L.anchorLink_links (L.final_sub _ _ (B.second full l).final)
  linkLeft := fun l => (B.family full).linkRight l
  linkRight := fun l => (B.family full).linkLeft l
  allow := by
    intro l s f hf
    cases s with
    | on => exact (mem_filter.mp (final_subset L _ hf)).2
    | offLeft => exact (mem_filter.mp hf).2
    | offRight => exact (mem_filter.mp hf).2

theorem ends (W : Realized L T) (F : Finset (Fin L.m)) (i : Fin L.m) :
    (plan W F).U i ∈ (L.step i).ends ∧ (plan W F).W i ∈ (L.step i).ends := by
  by_cases h : i ∈ F
  · simp only [plan,if_pos h]
    exact ⟨W.W_end i,W.U_end i⟩
  · simp only [plan,if_neg h]
    exact ⟨W.U_end i,W.W_end i⟩

open Realized
local notation "D" => family B full

theorem live (l : Fin B.sites.card) (f : Label (n+1))
    (hf : f = (D).e l ∨ f = (D).keepOn l ∨ f = (P).b (B.pick l) ∨
      f = (P).alt (B.pick l) ∨ f = (P).a (B.pick l)) : LiveLabel (Ps:=L) (B.pick l) f := by
  have cc : (P).C = L.C := W.principal
  obtain ⟨hu,hv⟩ := ends W B.sites (B.pick l)
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact liveLabel_of_final (B.final _ (B.mem l))
  · have hk := (D).keepOn_link l
    rw [cc] at hk
    exact liveLabel_principal hv hk
  · have hb := (P).second (B.pick l)
    rw [cc] at hb
    exact liveLabel_principal hv hb
  · have ha := (P).allowed (B.pick l) _ ((P).cheap _)
    rw [cc] at ha
    exact liveLabel_principal hu ha
  · obtain ⟨u,h₁,v,h₂,h⟩ := (P).pair (B.pick l)
    exact ⟨_,_,L.ends_live hu,L.ends_live hv,u,h₁,v,h₂,h⟩

def Passes : Prop := ∀ l, (D).Crossing l

theorem valid (pass : Passes B full) : SiteValidMix (D) where
  cover := (D).cover_of_card B.card
  disp := by
    intro a l on u v eq
    obtain ⟨p,hp,q,hq,h⟩ := ((D).crossing_mixed pass on).1
    apply (D).disp_of_mix a on
    · rcases Sym2.eq_iff.mp (eq.symm.trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ hp
      · exact mem_union_right _ hq
    · rcases Sym2.eq_iff.mp (eq.symm.trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_right _ hq
      · exact mem_union_left _ hp
  sep := fun l => L.principal_disjoint_V _
  farU := by
    intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).U (B.pick l))
    rw [(rotated W (B.mem l)).1,←W.right]
    exact W.final_missesW (B.final _ (B.mem l))
  farW := by
    intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).W (B.pick l))
    rw [(rotated W (B.mem l)).2.1,←W.left]
    exact W.final_missesU (B.final _ (B.mem l))
  later := by
    intro i l h X hX
    have dec := L.decided_of_lt (B.reverse h)
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (ends W B.sites _).1
      · exact (ends W B.sites _).2
    have nc : ∀ f, LiveLabel (Ps:=L) (B.pick l) f → f ∉ cutEdges X := by
      rintro f ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩
      exact L.not_cross dec hA hY hu hv hXe
    exact ⟨nc _ (live B full l _ (.inl rfl)),nc _ (live B full l _ (.inr (.inl rfl))),
      nc _ (live B full l _ (.inr (.inr (.inl rfl)))),
      nc _ (live B full l _ (.inr (.inr (.inr (.inl rfl))))),
      nc _ (live B full l _ (.inr (.inr (.inr (.inr rfl)))))⟩
  below := by
    intro o i h X hX
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (ends W B.sites _).1
      · exact (ends W B.sites _).2
    obtain ⟨ha,hb,hc⟩ := W.labels_below h hXe
    refine ⟨ha,?_⟩
    change second W.plan B.sites o ∉ cutEdges X
    unfold second
    split; exact hc; exact hb
  locality := by
    intro l o f hf hc
    obtain ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩ := live B full l f hf
    exact L.crossing_index hA hY hu hv (ends W B.sites o).1 hc

end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.valid
