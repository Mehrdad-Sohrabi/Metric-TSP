import CloudSoftAdmissions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The locally directed omission contributes a single off-diagonal difference -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {H : Labels q.final.card}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {cs xs : List ℚ} {s : ℚ} {K F : Cells} {E : List Arc}
    {a u : Item} {W : Cell} {L : List Item}
local notation "v₀" => ((n,cs,xs),s)
local notation "t₀" => ((n,E),K)
local notation "M" => members n

theorem Printed.sum_change (pr : Printed b L) (h : Context R cs xs s)
    (m : Lines n E K (q.indexed H) J) (tree : q.OnTree H J l) (ha : a ∈ L)
    (cost : Cells → ℚ) :
    cost [] + (∑ u ∈ L.toFinset, if owner v₀ t₀ a u then cost [u.1] - cost [] else 0)
      = cost (omitted v₀ t₀ L a) := by
  let sub := L.filter (owner v₀ t₀ a)
  have nd : sub.Nodup := (List.Nodup.of_map _ pr.clean).filter _
  have uniq (u : Item) (hu : u ∈ sub) (w : Item) (hw : w ∈ sub) : u = w := by
    obtain ⟨hl,h₁⟩ := List.mem_filter.mp hu
    obtain ⟨hr,h₂⟩ := List.mem_filter.mp hw
    exact List.inj_on_of_nodup_map pr.clean hl hr
      (b.owns_once tree (pr.mem ha) ((pr.owner_iff h m ha hl).mp h₁)
        ((pr.owner_iff h m ha hr).mp h₂))
  have eq : L.toFinset.filter (fun u => owner v₀ t₀ a u) = sub.toFinset := by
    ext u
    simp only [sub,List.mem_toFinset,List.mem_filter,mem_filter]
  rw [←sum_filter,eq]
  change _ = cost (sub.map Prod.fst)
  revert nd uniq
  cases sub with
  | nil => simp
  | cons u rest =>
    intro nd uniq
    revert nd uniq
    cases rest with
    | nil => simp
    | cons w tail =>
      intro nd uniq
      have e := uniq u (List.mem_cons_self ..) w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ((List.nodup_cons.mp nd).1 (e.symm ▸ (List.mem_cons_self .. : w ∈ w::tail))).elim

theorem Printed.row_sum (pr : Printed b L) (h : Context R cs xs s)
    (m : Lines n E K (q.indexed H) J) (tree : q.OnTree H J l) (ha : a ∈ L)
    (cost : Cells → ℚ) :
    (∑ u ∈ L.toFinset, if contact v₀ a u then
      (if equalCity n a.1 u.1 then cost [] else 0) +
        (if owner v₀ t₀ a u then cost [u.1] - cost [] else 0) else 0)
      = cost (omitted v₀ t₀ L a) := by
  rw [←pr.sum_change h m tree ha cost]
  have first : (∑ u ∈ L.toFinset, if a = u then cost [] else 0) = cost [] := by
    rw [sum_ite_eq,ite_eq_left (List.mem_toFinset.mpr ha)]
  conv_rhs => lhs; rw [←first]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have ul := List.mem_toFinset.mp hu
  have same : equalCity n a.1 u.1 = true ↔ a = u :=
    (equalCity_iff n a.1 u.1).trans ⟨List.inj_on_of_nodup_map pr.clean ha ul,fun e => by rw [e]⟩
  simp only [same]
  split
  · rfl
  next no =>
    have ne : a ≠ u := fun e => no ((contact_iff h a u).mpr (.inl (by rw [e])))
    have free : ¬owner v₀ t₀ a u = true := fun own =>
      no ((contact_iff h a u).mpr (.inr ((pr.owner_iff h m ha ul).mp own).2.1.2.1))
    rw [ite_eq_right ne,ite_eq_right free,zero_add]


end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.Printed.row_sum
