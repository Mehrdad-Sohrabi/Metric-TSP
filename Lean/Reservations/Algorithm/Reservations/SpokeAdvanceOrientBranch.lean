import Reservations.SpokeAdvanceOrient
import Reservations.SpokeAdvanceRotationLimits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The deficit of a tested U is its principal deficit. For a tested V
the outside difference enters exactly once. -/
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

local notation "D" => layout B full F
local notation "κ" => Windows.clipped d
variable (cut : (B.family full).CutPass)
local notation "V" => valid B full F cut

def loss (L : d.Schedules hx) (F : Finset (Fin L.m)) (i : Fin L.m) :=
  if i ∈ F then Rotation.shortfall L i else L.memberDeficit i

def rates : Terms B.sites.card :=
  ⟨fun l => L.adjustedUnit (B.pick l), fun l => (L.step (B.pick l)).rate x,
   fun l => premiumCap L (B.pick l) (B.displaced l),
   fun l => loss L F (B.pick l) + anchorFee L (B.pick l) ((D).keepOn l) +
     anchorFee L (B.pick l) ((D).reserveOn l)⟩

theorem loss_bound (h : connectorClass L i) :
    0 ≤ loss L F i ∧ loss L F i ≤ 0.145 := by
  unfold loss
  split
  · exact Rotation.shortfall_bound h
  exact ⟨L.memberDeficit_nonneg hx i,(connector_inputs L _ h).1.deficit_small⟩

theorem on_eq (stable : ∀ a l, a l = Action.on → (D).mixAllowed a l = (D).S l .on) (a : Fin B.sites.card → Action)
    (l : Fin B.sites.card) (hon : a l = .on) :
    ((V).tests a).S l ⊆ cutEdges (((V).tests a).U l) ∧
    ((V).tests a).deficit x l ((L.step (B.pick l)).rate x) = loss L F (B.pick l) := by
  have hU : ((V).tests a).U l = (P).U (B.pick l) := by
    change (D).tested l (a l) = _
    rw [hon]
    rfl
  have hS : ((V).tests a).S l = (D).S l .on := stable a l hon
  rw [Ranked.deficit,hU,hS]
  by_cases h : B.pick l ∈ F
  · rw [(Rotation.rotated W h).1,loss,if_pos h]
    have hs : (D).S l .on = L.finalLabels (B.pick l) (L.V (B.pick l)) := by
      simp only [layout,if_pos h] <;> rfl
    rw [hs,Rotation.shortfall_eq]
    exact ⟨(Rotation.final_subset L _).trans (between_sub_cut (L.principal_disjoint_V _)),rfl⟩
  rw [(unchanged W h).1,loss,if_neg h]
  have hs : (D).S l .on = L.finalLabels (B.pick l) (L.U (B.pick l)) := by
    simp only [layout,if_neg h] <;> rfl
  rw [hs]
  exact ⟨(L.finalLabels_sub _).trans (between_sub_cut (L.principal_disjoint_U _)),L.deficit_eq _⟩

theorem off_left_swap (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offLeft) (h : B.pick l ∈ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := Rotation.rotated W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).U (B.pick l))
      ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_pos h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offLeft a (V).cover ((V).disp a) hl hS
  refine Ranked.forbiddenW_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).2.1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact u
  · change (D).mixAllowed a l = _
    rw [heq,hl]
    simp only [layout,if_pos h] <;> rfl

theorem off_left_ordinary (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offLeft) (h : B.pick l ∉ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := unchanged W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).U (B.pick l))
      ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_neg h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offLeft a (V).cover ((V).disp a) hl hS
  refine Ranked.forbidden_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact u
  · change (D).mixAllowed a l = _
    rw [heq,hl]
    simp only [layout,if_neg h] <;> rfl

theorem off_right_swap (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offRight) (h : B.pick l ∈ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := Rotation.rotated W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).W (B.pick l))
      ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_pos h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offRight a (V).cover ((V).disp a) hl hS
  refine Ranked.forbidden_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact v
  · change (D).mixAllowed a l = _
    rw [heq,hl]
    simp only [layout,if_pos h] <;> rfl

theorem off_right_ordinary (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offRight) (h : B.pick l ∉ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := unchanged W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).W (B.pick l))
      ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_neg h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offRight a (V).cover ((V).disp a) hl hS
  refine Ranked.forbiddenW_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).2.1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact v
  · change (D).mixAllowed a l = _
    rw [heq,hl]
    simp only [layout,if_neg h] <;> rfl

end Reservations.Assembly.Discount.Cutoff.Orient
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.on_eq
