import CloudFlexWiringRaw
import Reservations.SiteExtraPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Choosing a requested attachment by rational capacity

A menu includes every eligible candidate with its undirected link
capacity, possibly alongside ineligible rows. The machine returns the
first maximum-capacity eligible row. The site rates are used only to
signal the presence of a request. This choice supports every feasible
amount, even if it was obtained by a noncomputable existence proof.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Assembly Grid Laminar
open SmallCut Flex
set_option maxHeartbeats 1250000
set_option maxRecDepth 7900

abbrev Candidate := (Cell × Cell) × Bool × ℚ
abbrev Demand := ℚ × List Candidate

def leaders (L : List Candidate) :=
  L.filter fun a => (L.filter fun b => decide (a.2.2 < b.2.2)).isEmpty

def assign (D : Demand) := ((leaders (D.2.filter fun c => c.2.1)).headD (([],[]),false,0)).1

theorem leaders_iff (L : List Candidate) (a : Candidate) :
    a ∈ leaders L ↔ a ∈ L ∧ ∀ b ∈ L, b.2.2 ≤ a.2.2 := by
  simp only [leaders,List.mem_filter,List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,
    not_lt]

theorem leaders_best (L : List Candidate) (a : Candidate) (ha : a ∈ L) :
    let b := (leaders L).headD (([],[]),false,0)
    b ∈ L ∧ a.2.2 ≤ b.2.2 := by
  obtain ⟨b,hb,hmax⟩ := L.toFinset.exists_max_image (fun c => c.2.2)
    ⟨a,List.mem_toFinset.mpr ha⟩
  have hu : b ∈ leaders L := (leaders_iff ..).mpr
    ⟨List.mem_toFinset.mp hb,fun c hc => hmax c (List.mem_toFinset.mpr hc)⟩
  have hit : (leaders L).headD (([],[]),false,0) ∈ leaders L := by
    cases h : leaders L with
    | nil => rw [h] at hu; exact (List.not_mem_nil hu).elim
    | cons b l => exact List.mem_cons_self ..
  have ht := (leaders_iff _ _).mp hit
  exact ⟨ht.1,ht.2 _ ha⟩

def assignAll (L : List Demand) := L.map assign

noncomputable section
open scoped Classical
section General
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
    {r : ℝ} {good : Adjacency d → Prop} {D : Demand}

def Available (good : Adjacency d → Prop) (r : ℝ) :=
  ∃ A, good A ∧ r ≤ min 1 (A.parent.link A.U A.V)

structure Offered (good : Adjacency d → Prop) (r : ℝ) (D : Demand) : Prop where
  amount : 0 < D.1 ↔ 0 < r
  sound : ∀ a ∈ D.2, a.2.1 = true → ∃ A, good A ∧
    members n a.1.1 = A.U ∧ members n a.1.2 = A.V ∧
    (a.2.2 : ℝ) = min 1 (A.parent.link A.U A.V)
  complete : ∀ A, good A → ∃ a ∈ D.2, a.2.1 = true ∧
    members n a.1.1 = A.U ∧ members n a.1.2 = A.V ∧
    (a.2.2 : ℝ) = min 1 (A.parent.link A.U A.V)

theorem Offered.award (h : Offered good r D) (ha : Available good r) :
    ∃ A, good A ∧ members n (assign D).1 = A.U ∧ members n (assign D).2 = A.V ∧
      r ≤ min 1 (A.parent.link A.U A.V) := by
  obtain ⟨A,hg,hc⟩ := ha
  obtain ⟨a,hm,ok,_,_,eq⟩ := h.complete A hg
  let b := (leaders (D.2.filter fun c => c.2.1)).headD (([],[]),false,0)
  have best : b ∈ (D.2.filter fun c => c.2.1) ∧ a.2.2 ≤ b.2.2 :=
    leaders_best (D.2.filter fun c => c.2.1) a (List.mem_filter.mpr ⟨hm,ok⟩)
  have hb := List.mem_filter.mp best.1
  obtain ⟨B,hg,hs,ht,he⟩ := h.sound b hb.1 hb.2
  have cap : (a.2.2:ℝ) ≤ (b.2.2:ℝ) := Rat.cast_le.mpr best.2
  rw [eq,he] at cap
  exact ⟨B,hg,hs,ht,hc.trans cap⟩

end General

section Requests
variable {k : ℕ} {c x : Vec (k+1)} {d : Bands c x} {hx : x ∈ subtourLP (k+1)}
    {L : d.Schedules hx} {Z : SiteRequests L}

theorem regular_possible (H : Z.Selection) (j : Z.Index) :
    Available (Z.correctFor j) (Z.mass j) := by
  refine ⟨H.A j,H.valid j,?_⟩
  rw [(H.valid j).1]
  exact le_min (H.link_bound j).1 (H.link_bound j).2

theorem assign_regular (existsH : Nonempty Z.Selection)
    {V : Z.Index → Demand} (hv : ∀ j, Offered (Z.correctFor j) (Z.mass j) (V j)) :
    ∃ H : Z.Selection, ∀ j, members (k+1) (assign (V j)).1 = (H.A j).U ∧
      members (k+1) (assign (V j)).2 = (H.A j).V := by
  obtain ⟨H⟩ := existsH
  choose A hg hs ht hl using fun j => (hv j).award (regular_possible H j)
  choose f hf using fun j => exactDirection hx (A j) (Z.mass_pos j).le
    ((hl j).trans (min_le_left _ _)) ((hl j).trans (min_le_right _ _))
  exact ⟨⟨A,f,hg,hf⟩,fun j => ⟨hs j,ht j⟩⟩

theorem assign_regular_list (existsH : Nonempty Z.Selection)
    {V : Z.Index → Demand} (hv : ∀ j, Offered (Z.correctFor j) (Z.mass j) (V j))
    {I : List Z.Index} (full : ∀ j, j ∈ I) :
    ∃ H : Z.Selection, ∀ (R : d.Region) (u v : Fin R.children.card),
      Identifies (k+1) (assignAll (I.map V)) (R.childAt u) (R.childAt v) ↔
        ∃ i : H.plan.regional R, H.plan.source i.val = R.childAt u ∧
          H.plan.target i.val = R.childAt v := by
  obtain ⟨H,he⟩ := assign_regular existsH hv
  refine ⟨H,fun R u v => ?_⟩
  constructor
  · rintro ⟨e,hm,hs,ht⟩
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hD
    have h₁ := (he j).1.symm.trans hs
    have h₂ := (he j).2.symm.trans ht
    have hR : L.site j.1 = R :=
      (H.valid j).1.symm.trans (Grid.child_unique (H.A j).left
        (by rw [h₁]; exact R.kid_mem _))
    exact ⟨⟨j,hR⟩,h₁,h₂⟩
  · rintro ⟨j,hs,ht⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j.val,full _,rfl⟩,rfl⟩,
      (he j.val).1.trans hs,(he j.val).2.trans ht⟩

end Requests
end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.assign_regular_list
