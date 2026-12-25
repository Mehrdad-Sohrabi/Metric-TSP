import Reservations.CloudJointBatch
import Reservations.SpokeAdvanceOrient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Static action labels for a dynamic plan. Copies of the pair edge
serve only as indices in the layout. They do not enter the budget or
the actual graph of the schedule. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}

namespace Batch
variable (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (F : Finset (Fin L.m))

def expanded (F : Finset (Fin L.m)) : Plan (n+1) L.m := by
  let P := Rotation.plan W F
  let E := copies univ (fun l => W.plan.a (B.pick l))
  have preserves (A : Finset (Fin L.m)) : Preserves (P.G + copies A P.a + copies A P.b)
      (P.G + E + copies A P.a + copies A P.b) := by
    intro X avoid f hf
    simp only [Multiset.mem_add] at hf
    apply avoid
    simp only [Multiset.mem_add]
    tauto
  exact P.restrictParts id (fun _ _ h => h) (P.G + E)
    (fun j => ⟨(preserves (Iio j)).joined (P.parts j).1,
      (preserves (Iio j)).joined (P.parts j).2.1,(preserves (Iio j)).joined (P.parts j).2.2⟩)
    ((preserves univ).connected P.connected) (by
      intro f hf
      rcases Multiset.mem_add.mp hf with h|h
      · exact P.loopless _ h
      obtain ⟨j,_,rfl⟩ := mem_copies.mp h
      obtain ⟨u,hu,v,hv,eq⟩ := W.plan.pair (B.pick j)
      rw [eq]
      exact fun h => disjoint_left.mp (W.plan.uv _) hu ((Sym2.mk_isDiag_iff.mp h).symm ▸ hv))

def swapSideA (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.V (B.pick l)
  | .offLeft => L.V (B.pick l)
  | .offRight => L.U (B.pick l)

def swapSideB (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.C (B.pick l)
  | .offLeft => L.U (B.pick l) ∪ L.C (B.pick l)
  | .offRight => L.V (B.pick l) ∪ L.C (B.pick l)

def swapAllow (l : Fin B.sites.card) : Action → Labels (n+1)
  | .on => L.finalLabels (B.pick l) (L.V (B.pick l))
  | .offLeft => L.offLabelsW (B.pick l)
  | .offRight => L.offLabels (B.pick l)


local notation "P" => Rotation.plan W F

def layout : SiteData (B.expanded F) B.sitesᶜ.card B.sites.card where
  site := B.pick
  anti := B.reverse
  ord := B.keep
  mono := B.forward
  apart := B.apart
  e := fun l => W.plan.a (B.pick l)
  keepOn := fun l => if B.pick l ∈ F then B.leftLink full l else B.rightLink full l
  reserveOn := fun l => if B.pick l ∈ F then B.rightLink full l else B.leftLink full l
  A := fun l => if B.pick l ∈ F then B.swapSideA l else B.sideA l
  B := fun l => if B.pick l ∈ F then B.swapSideB l else B.sideB l
  S := fun l => if B.pick l ∈ F then B.swapAllow l else B.allow l
  base := W.plan.G
  split := rfl
  keepOn_link := by
    intro l
    have hp : (P).C = L.C := W.principal
    change Links ((P).W (B.pick l)) ((P).C (B.pick l)) _
    rw [hp]
    by_cases h : B.pick l ∈ F
    · rw [(Rotation.rotated W h).2.1,ite_eq_left h]
      exact L.anchorLink_links (L.final_sub _ _ (B.first full l).final)
    rw [(Orient.unchanged W h).2.1,ite_eq_right h]
    exact L.anchorLink_links (L.final_sub _ _ (B.second full l).final)
  linkOn := by
    intro l
    by_cases h : B.pick l ∈ F
    · simp only [ite_eq_left h]
      exact L.anchorLink_links (L.final_sub _ _ (B.second full l).final)
    simp only [ite_eq_right h]
    exact L.anchorLink_links (L.final_sub _ _ (B.first full l).final)
  linkLeft := by
    intro l
    change Links _ _ (W.plan.a (B.pick l))
    have q := W.plan.pair (B.pick l)
    rw [W.left,W.right] at q
    obtain ⟨u,hu,v,hv,eq⟩ := q
    by_cases h : B.pick l ∈ F
    · simp only [ite_eq_left h]
      exact ⟨v,hv,u,mem_union_left _ hu,eq.trans Sym2.eq_swap⟩
    simp only [ite_eq_right h]
    exact ⟨u,hu,v,mem_union_left _ hv,eq⟩
  linkRight := by
    intro l
    change Links _ _ (W.plan.a (B.pick l))
    have q := W.plan.pair (B.pick l)
    rw [W.left,W.right] at q
    obtain ⟨u,hu,v,hv,eq⟩ := q
    by_cases h : B.pick l ∈ F
    · simp only [ite_eq_left h]
      exact ⟨u,hu,v,mem_union_left _ hv,eq⟩
    simp only [ite_eq_right h]
    exact ⟨v,hv,u,mem_union_left _ hu,eq.trans Sym2.eq_swap⟩
  allow := by
    intro l s f hf
    by_cases h : B.pick l ∈ F
    · simp only [ite_eq_left h] at hf ⊢
      cases s with
      | on => exact (mem_filter.mp (Rotation.final_subset L _ hf)).2
      | offLeft => exact (mem_filter.mp hf).2
      | offRight => exact (mem_filter.mp hf).2
    simp only [ite_eq_right h] at hf ⊢
    exact B.labels _ _ _ hf

open Realized
local notation "D" => B.layout full F

theorem live (l : Fin B.sites.card) (f : Label (n+1))
    (hf : f = (D).keepOn l ∨ f = (P).b (B.pick l) ∨
      f = (P).alt (B.pick l) ∨ f = (P).a (B.pick l)) : LiveLabel (Ps:=L) (B.pick l) f := by
  have cc : (P).C = L.C := W.principal
  obtain ⟨hu,hv⟩ := Rotation.ends W F (B.pick l)
  rcases hf with rfl|rfl|rfl|rfl
  · have hk := (D).keepOn_link l
    change Links ((P).W (B.pick l)) ((P).C (B.pick l)) _ at hk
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



end Batch
end Reservations.Assembly.Discount.Cutoff
