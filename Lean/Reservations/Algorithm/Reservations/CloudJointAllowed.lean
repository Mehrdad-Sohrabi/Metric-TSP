import Reservations.CloudJointReplay

/-! Retention of the complete contact test under either deactivation. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData.Staged
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1100000
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k} {lev : Fin M → ℕ}
    {orig : Fin M → Label n} (V : D.Staged lev orig)
include V

theorem allowed_on {a : Fin k → Action} {l : Fin k} (hl : a l = .on) :
    D.timedAllowed (D.place lev) (D.ticket lev) a l = D.S l .on := by
  obtain ⟨X,Y,hX,hY,hres,_,hallow⟩ := V.cross l
  have pass := V.active hl
  have r : Links X Y (D.reserved l (a l)) := by rw [hl]; exact hres
  refine (D.timedAllowed_eq (D.place lev) (D.ticket lev) a l ?_).trans (by rw [hl])
  intro f hf
  rw [hl] at hf
  exact D.links_timed_of_joined (D.place lev) (D.ticket lev) a l
    (joined_of_endsJoined hX pass) (joined_of_endsJoined hY pass) r (hallow f hf)

theorem allowed_offLeft (a : Fin k → Action)
    {l : Fin k} (hl : a l = .offLeft)
    (hS : ∀ f ∈ D.S l (a l), Links (P.U (D.site l)) (P.W (D.site l) ∪ P.C (D.site l)) f) :
    D.timedAllowed (D.place lev) (D.ticket lev) a l = D.S l (a l) := by
  have hoff : a l ≠ .on := by rw [hl]; decide
  obtain ⟨hU,hW,hC⟩ := V.inactive hoff
  have hfix := D.fixed_mem_core a l
  rw [hl] at hfix
  have hWC : Joined (D.atSite lev a l) (P.W (D.site l) ∪ P.C (D.site l)) :=
    joined_union_link hW hC ((D.entered_site lev a V.mon l).core hfix) (P.second _)
  have hres : Links (P.U (D.site l)) (P.W (D.site l) ∪ P.C (D.site l)) (D.reserved l (a l)) := by
    rw [hl]
    obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
    exact ⟨p,hp,q,mem_union_left _ hq,h⟩
  exact D.timedAllowed_eq (D.place lev) (D.ticket lev) a l fun f hf => D.links_timed_of_joined (D.place lev) (D.ticket lev) a l hU hWC hres (hS f hf)

/-- **A connector deactivated on the second side keeps all its allowed labels**: the partner
is tested, `UW` is reserved, the member keeps the repair `alt` to `C₀`, and every label from
the partner to the member or `C₀` joins the two current components at restoration. -/
theorem allowed_offRight (a : Fin k → Action)
    {l : Fin k} (hl : a l = .offRight)
    (hS : ∀ f ∈ D.S l (a l), Links (P.W (D.site l)) (P.U (D.site l) ∪ P.C (D.site l)) f) :
    D.timedAllowed (D.place lev) (D.ticket lev) a l = D.S l (a l) := by
  have hoff : a l ≠ .on := by rw [hl]; decide
  obtain ⟨hU,hW,hC⟩ := V.inactive hoff
  have hfix := D.fixed_mem_core a l
  rw [hl] at hfix
  have hUC : Joined (D.atSite lev a l) (P.U (D.site l) ∪ P.C (D.site l)) :=
    joined_union_link hU hC ((D.entered_site lev a V.mon l).core hfix) (P.allowed _ _ (P.cheap _))
  have hres : Links (P.W (D.site l)) (P.U (D.site l) ∪ P.C (D.site l)) (D.reserved l (a l)) := by
    rw [hl]
    obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
    exact ⟨q,hq,p,mem_union_left _ hp,h.trans Sym2.eq_swap⟩
  exact D.timedAllowed_eq (D.place lev) (D.ticket lev) a l fun f hf => D.links_timed_of_joined (D.place lev) (D.ticket lev) a l hW hUC hres (hS f hf)


end Reservations.Incidence.Plan.SiteData.Staged
