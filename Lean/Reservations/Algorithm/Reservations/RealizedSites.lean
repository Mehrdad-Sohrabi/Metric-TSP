import Reservations.SiteFamilyE

/-!
# Realized connector sites: displaced edges and loopless product plans

Two groups of the hypotheses of `Realized.ofRealizedE` follow from the realized data once the
displaced edges and the anchor links are chosen as in Draft §12.5:

* the displaced edge of a site is a label between two final children of its region
  (lines 5285–5308: the edge displaced by the connector path runs between final classes).
  Final children are in the rest of every step of the region (`Schedule.after`), so such a
  label is live at the site (`LiveLabel`) and misses both members (`farU`, `farW`):
  `liveLabel_of_final`, `final_label_misses`;
* every product graph is loopless (`loop`) as soon as the reserved anchor link joins two
  disjoint endpoint sets: the base and the displaced edges lie in the realized base graph,
  the kept links are realized links or the partner's anchor link into the principal
  component, and the pair is the realized mate link (`graph_loopless`).

`Realized.ofFinal` is `ofRealizedE` with these hypotheses discharged; what remains are the
preservation of the before-graphs (`pres`, `full`) and the joinedness of the endpoint sets
(`joined`).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- A final child of the region of site `i` is in the rest of its step. -/
theorem final_rest {i : Fin P.m} {X : Piece n} (hX : X ∈ (P.localPlan (P.site i)).final) :
    X ∈ (P.step i).rest :=
  (P.localPlan (P.site i)).after _ (P.in_plan i) hX

theorem final_live {i : Fin P.m} {X : Piece n} (hX : X ∈ (P.localPlan (P.site i)).final) :
    X ∈ (P.step i).live :=
  Region.Step.rest_sub _ (P.final_rest hX)

/-- A final child is disjoint from both members of every step of its region. -/
theorem final_disjoint {i : Fin P.m} {X Y : Piece n}
    (hX : X ∈ (P.localPlan (P.site i)).final) (hY : Y ∈ (P.step i).ends) : Disjoint X Y := by
  have cX := P.live_cell (P.final_live hX)
  have cY := P.end_cell hY
  refine cX.1.separate cY.1 fun e => ?_
  rw [e] at hX
  exact disjoint_left.mp (Region.Step.disjoint_ends (P.step i)) hY (P.final_rest hX)

/-- A label between two final children crosses neither member of the site. -/
theorem final_label_misses {i : Fin P.m} {X Y : Piece n}
    (hX : X ∈ (P.localPlan (P.site i)).final) (hY : Y ∈ (P.localPlan (P.site i)).final)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ Y) {Z : Piece n} (hZ : Z ∈ (P.step i).ends) :
    s(u,v) ∉ cutEdges Z := by
  have nu : u ∉ Z := fun h => disjoint_left.mp (P.final_disjoint hX hZ) hu h
  have nv : v ∉ Z := fun h => disjoint_left.mp (P.final_disjoint hY hZ) hv h
  rw [mem_cutEdges_pair]
  rintro (⟨h,_⟩|⟨h,_⟩)
  · exact nu h
  · exact nv h

namespace Realized
variable {P} {T : Labels n} (Q : Realized P T)

/-- A displaced edge between two final children of the site's region. -/
def FinalLabel (i : Fin P.m) (f : Label n) : Prop :=
  ∃ X Y : Piece n, X ∈ (P.localPlan (P.site i)).final ∧ Y ∈ (P.localPlan (P.site i)).final ∧
    ∃ u ∈ X, ∃ v ∈ Y, f = s(u,v)

theorem liveLabel_of_final {i : Fin P.m} {f : Label n} (h : FinalLabel i f) :
    LiveLabel i f := by
  obtain ⟨X,Y,hX,hY,u,hu,v,hv,rfl⟩ := h
  exact ⟨X,Y,P.final_live hX,P.final_live hY,u,hu,v,hv,rfl⟩

theorem final_missesU {i : Fin P.m} {f : Label n} (h : FinalLabel i f) :
    f ∉ cutEdges (Q.plan.U i) := by
  obtain ⟨X,Y,hX,hY,u,hu,v,hv,rfl⟩ := h
  exact P.final_label_misses hX hY hu hv (Q.U_end i)

theorem final_missesW {i : Fin P.m} {f : Label n} (h : FinalLabel i f) :
    f ∉ cutEdges (Q.plan.W i) := by
  obtain ⟨X,Y,hX,hY,u,hu,v,hv,rfl⟩ := h
  exact P.final_label_misses hX hY hu hv (Q.W_end i)

end Realized
end Reservations.Bands.Schedules

namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
variable {n M m k : ℕ}

theorem links_not_diag {A B : Finset (Fin n)} {e : Label n} (h : Links A B e)
    (hd : Disjoint A B) : ¬e.IsDiag := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  rw [Sym2.mk_isDiag_iff]
  rintro rfl
  exact disjoint_left.mp hd hu hv

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)

/-- **Every product graph is loopless** when the reserved anchor links join disjoint sets. -/
theorem graph_loopless (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on)) (a : Fin k → Action) :
    ∀ f ∈ D.graph a, ¬f.IsDiag := by
  have hG : ∀ f ∈ D.base, ¬f.IsDiag := fun f hf =>
    P.loopless f (by rw [D.split]; exact Multiset.mem_add.mpr (.inl hf))
  have he : ∀ l, ¬(D.e l).IsDiag := fun l =>
    P.loopless _ (by rw [D.split]; exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩)))
  have hk : ∀ l, ¬(D.keepOn l).IsDiag := fun l =>
    links_not_diag (D.keepOn_link l) (disjoint_left.mpr fun u hu hc => by
      have := P.wc (D.site l)
      exact disjoint_left.mp this hu hc)
  have hfix : ∀ l s, ¬(D.fixedOf l s).IsDiag := by
    intro l s
    cases s
    · exact hk l
    · exact P.no_loop _ (.inr (.inl rfl))
    · exact P.no_loop _ (.inr (.inr rfl))
  have hres : ∀ l s, ¬(D.reserved l s).IsDiag := by
    intro l s
    cases s
    · exact links_not_diag (D.linkOn l) (hAB l)
    · exact P.no_loop _ (.inl rfl)
    · exact P.no_loop _ (.inl rfl)
  intro f hf
  simp only [graph,core,start,Multiset.mem_add] at hf
  rcases hf with (((hb|hs)|hc)|hp)|hr
  · exact hG f hb
  · obtain ⟨l,_,hl⟩ := Multiset.mem_sum.mp hs
    cases hl' : a l <;> simp [hl',offE] at hl
    all_goals (rw [hl]; exact he l)
  · obtain ⟨l,_,rfl⟩ := mem_copies.mp hc
    exact hfix l (a l)
  · obtain ⟨l,_,rfl⟩ := mem_copies.mp hp
    exact P.no_loop _ (.inl rfl)
  · obtain ⟨l,_,rfl⟩ := mem_copies.mp hr
    exact hres l (a l)

end SiteData
end Reservations.Incidence.Plan

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- **`ofRealizedE` with the displaced edges between final children.** `LiveLabel`, `farU`,
`farW` and `loop` are derived; `pres`, `full` and `joined` remain. -/
theorem ofFinal (D : SiteData Q.plan m k) (hf : ∀ l, FinalLabel (D.site l) (D.e l))
    (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on))
    (pres : ∀ a i, Preserves (before Q.plan.G Q.plan.a Q.plan.b (D.ord i))
      (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i))
    (full : ∀ a, Preserves (Q.plan.G + copies univ Q.plan.a + copies univ Q.plan.b)
      (D.graph a + copies univ (fun i => Q.plan.a (D.ord i)) +
        copies univ (fun i => Q.plan.b (D.ord i))))
    (joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.A l (a l)) ∧ Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.B l (a l))) : SiteValidE D :=
  Q.ofRealizedE D (fun l => liveLabel_of_final (hf l)) pres full (D.graph_loopless hAB) joined
    (fun l => Q.final_missesU (hf l)) (fun l => Q.final_missesW (hf l))

end Reservations.Bands.Schedules.Realized
