import Reservations.SpokeAdvanceOrder
import Reservations.SiteTodayLabels
import Mathlib.Data.Fintype.Sum

/-! Refund entire paths in the original tree, allowing intermediate pieces
and shared segments. Only distinct components at a site need separate charges. -/
noncomputable section
namespace Reservations.Spokes
open Finset Classical SimpleGraph

theorem forest_labels {ι κ σ : Type} [DecidableEq κ] [DecidableEq σ]
    (F : Finset ι) (part : ι → κ) (site : ι → σ) :
    (forestGraph part site F).edgeSet =
      ↑(F.image (fun a => s((Sum.inl (part a) : κ ⊕ σ),Sum.inr (site a)))) := by
  induction F using Finset.induction_on with
  | empty => simp [forestGraph]
  | @insert a F _ ih =>
    rw [insert_forest,edgeSet_sup,ih,spoke,edgeSet_edge_of_ne (by simp),
      image_insert,coe_insert,Set.union_comm,Set.singleton_union]

end Reservations.Spokes

namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {h : ℝ} (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204)

namespace Direct

def pool (L : d.Schedules hx) (h : ℝ) (j : ℤ) (E : Labels n) :=
  L.lowPrefix (ceiling d j h) ∪ E

def destination (A : ∀ j, Board L j) (h : ℝ) (j : ℤ) (E : Labels n) (a : Edge L) :=
  (a.1,spanAt (pool L h j E) ((A j).point a).1)

def destinations (j : ℤ) (E : Labels n) :=
  ((A j).data hh).forest.image (destination A h j E)

end Direct
end Reservations.Assembly.Discount.Cutoff
