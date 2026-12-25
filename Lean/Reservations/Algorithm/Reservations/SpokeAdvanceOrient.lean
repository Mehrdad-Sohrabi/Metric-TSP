import Reservations.SpokeAdvanceRotationFamily
import Reservations.SpokeAdvanceCutPass
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Independently choose the tested end at every selected site.
The two anchor links exchange roles, leaving the restoring cut test
unchanged. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
variable (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F



theorem unchanged (W : Realized L T) {F : Finset (Fin L.m)} (hi : i ∉ F) :
    (Rotation.plan W F).U i = L.U i ∧ (Rotation.plan W F).W i = L.V i ∧
    (Rotation.plan W F).b i = W.plan.b i ∧ (Rotation.plan W F).alt i = W.plan.alt i := by
  simp only [Rotation.plan,Rotation.second,if_neg hi,W.left,W.right,and_self]

def layout : SiteData (P) B.sitesᶜ.card B.sites.card where
  site := B.pick
  anti := B.reverse
  ord := B.keep
  mono := B.forward
  apart := B.apart
  e := B.displaced
  keepOn := fun l => if B.pick l ∈ F then B.leftLink full l else B.rightLink full l
  reserveOn := fun l => if B.pick l ∈ F then B.rightLink full l else B.leftLink full l
  A := fun l => if B.pick l ∈ F then Rotation.sideA B l else B.sideA l
  B := fun l => if B.pick l ∈ F then Rotation.sideB B l else B.sideB l
  S := fun l => if B.pick l ∈ F then Rotation.allow B l else B.allow l
  base := B.primary
  split := B.split
  keepOn_link := by
    intro l
    have hp : (P).C = L.C := W.principal
    rw [hp]
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).2.1,if_pos h]
      exact L.anchorLink_links (L.final_sub _ _ (B.first full l).final)
    rw [(unchanged W h).2.1,if_neg h]
    exact L.anchorLink_links (L.final_sub _ _ (B.second full l).final)
  linkOn := by
    intro l
    by_cases h : B.pick l ∈ F
    · simp only [if_pos h]
      exact (Rotation.family B full).linkOn l
    simp only [if_neg h]
    exact (B.family full).linkOn l
  linkLeft := by
    intro l
    by_cases h : B.pick l ∈ F
    · simp only [if_pos h]
      exact (Rotation.family B full).linkLeft l
    simp only [if_neg h]
    exact (B.family full).linkLeft l
  linkRight := by
    intro l
    by_cases h : B.pick l ∈ F
    · simp only [if_pos h]
      exact (Rotation.family B full).linkRight l
    simp only [if_neg h]
    exact (B.family full).linkRight l
  allow := by
    intro l s f hf
    by_cases h : B.pick l ∈ F
    · simp only [if_pos h] at hf ⊢
      exact (Rotation.family B full).allow l s f hf
    simp only [if_neg h] at hf ⊢
    exact B.labels _ _ _ hf

open Realized
local notation "D" => layout B full F

theorem live (l : Fin B.sites.card) (f : Label (n+1))
    (hf : f = (D).e l ∨ f = (D).keepOn l ∨ f = (P).b (B.pick l) ∨
      f = (P).alt (B.pick l) ∨ f = (P).a (B.pick l)) : LiveLabel (Ps:=L) (B.pick l) f := by
  have cc : (P).C = L.C := W.principal
  obtain ⟨hu,hv⟩ := Rotation.ends W F (B.pick l)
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


theorem cuts (cut : (B.family full).CutPass) : (D).CutPass := by
  intro K avoid hit
  obtain ⟨l,he,h⟩ := cut K avoid hit
  refine ⟨l,he,?_⟩
  change W.plan.a (B.pick l) ∈ cutEdges K ∨
    (if B.pick l ∈ F then B.leftLink full l else B.rightLink full l) ∈ cutEdges K ∨
    (if B.pick l ∈ F then B.rightLink full l else B.leftLink full l) ∈ cutEdges K
  by_cases test : B.pick l ∈ F
  · rw [if_pos test,if_pos test]
    exact h.imp_right Or.symm
  rw [if_neg test,if_neg test]
  exact h

theorem valid (cut : (B.family full).CutPass) : SiteValidMix (D) where
  cover := (D).cover_of_card B.card
  disp := fun a l _ => (D).cut_disp (cuts B full F cut) a l
  sep := by
    intro l
    by_cases h : B.pick l ∈ F
    · simp only [layout,if_pos h]
      exact L.principal_disjoint_V _
    simp only [layout,if_neg h]
    exact L.principal_disjoint_U _
  farU := by
    intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).U (B.pick l))
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).1,←W.right]
      exact W.final_missesW (B.final _ (B.mem l))
    rw [(unchanged W h).1,←W.left]
    exact W.final_missesU (B.final _ (B.mem l))
  farW := by
    intro l
    change B.edge (B.pick l) ∉ cutEdges ((P).W (B.pick l))
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).2.1,←W.left]
      exact W.final_missesU (B.final _ (B.mem l))
    rw [(unchanged W h).2.1,←W.right]
    exact W.final_missesW (B.final _ (B.mem l))
  later := by
    intro i l h X hX
    have dec := L.decided_of_lt (B.reverse h)
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (Rotation.ends W F _).1
      · exact (Rotation.ends W F _).2
    have nc : ∀ f, LiveLabel (Ps:=L) (B.pick l) f → f ∉ cutEdges X := by
      rintro f ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩
      exact L.not_cross dec hA hY hu hv hXe
    exact ⟨nc _ (live B full F l _ (.inl rfl)),nc _ (live B full F l _ (.inr (.inl rfl))),
      nc _ (live B full F l _ (.inr (.inr (.inl rfl)))),
      nc _ (live B full F l _ (.inr (.inr (.inr (.inl rfl))))),
      nc _ (live B full F l _ (.inr (.inr (.inr (.inr rfl)))))⟩
  below := by
    intro o i h X hX
    have hXe : X ∈ (L.step (B.pick i)).ends := by
      rcases hX with rfl|rfl
      · exact (Rotation.ends W F _).1
      · exact (Rotation.ends W F _).2
    obtain ⟨ha,hb,hc⟩ := W.labels_below h hXe
    refine ⟨ha,?_⟩
    change Rotation.second W.plan F o ∉ cutEdges X
    unfold Rotation.second
    split; exact hc; exact hb
  locality := by
    intro l o f hf hc
    obtain ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩ := live B full F l f hf
    exact L.crossing_index hA hY hu hv (Rotation.ends W F o).1 hc

end Reservations.Assembly.Discount.Cutoff.Orient
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.valid

