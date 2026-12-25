import CloudJointSoftRace
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The minimum endpoint-adjusted packet is a standard answer

The enumerated bypass need only agree on its endpoint cells with a
comparison bypass. Swapping its concrete interval label preserves all
soft admissibility and endpoint prices in the comparison. -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {u : Cell} {K F : Cells} {H : Labels q.final.card} {J : Finset (Piece n)}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {L : List Ribbon.Item} {T : List Row} {U V p t : Piece n}
    {e : Label q.final.card} {r : Row}
local notation "M" => members n

open PriceRun
variable {E : Rows} {w : Basis.Bypass.Choice}
    {choices : List Basis.Bypass.Choice} {f : Basis.Bypass.Choice → Candidate}

structure Eligible (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (U : Piece n) (w : Basis.Bypass.Choice) (v : Candidate) : Prop where
  covers : ∀ y : q.EditJump (q.portion P.tree J) J U,
    members n w.1.2.1 = y.route.a → members n w.1.2.2 = y.route.b →
    ∀ m : SoftEdit y G (members n w.1.1.1) (members n w.1.1.2),
      R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {U} -
        R.price*(Column.B:ℝ)*y.oddEnds G ≤ Retail.budget P J - (v.2:ℝ)
  supplies : P.AboveEdit G J U (Retail.budget P J - (v.2:ℝ)) → Retail.Standard P A G J v.1

theorem eligible (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hk : reads n K = J) (ht : Sections.Plan P J T)
    (hu : M u ∈ J ∩ A.edits G) (copy : Copies G E)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J (M u) (M w.1.1.1) (M w.1.1.2))
    {y : q.EditJump (q.portion P.tree J) J (members n u)}
    (left : M w.1.2.1 = y.route.a) (right : M w.1.2.2 = y.route.b) (nm : Names y.jump.link w.2)
    (m : SoftEdit y G (M w.1.1.1) (M w.1.1.2))
    (pr : Ribbon.Printed m.b L)
    (opt : ∀ m' : SoftEdit y G (M w.1.1.1) (M w.1.1.2),
      P.softScore m'.r {M u} ≤ P.softScore m.r {M u}) :
    Eligible P A G J (M u) w (row z K T E u w L) := by
  obtain ⟨D,file,ends,price⟩ := bypass_spec h sz hc hx hj hk ht hu a nm m pr
  have amt := row_price h copy left right file
  constructor
  · intro y' left' right' m'
    have ea := left.symm.trans left'
    have eb := right.symm.trans right'
    have mask : y.mask (M w.1.1.1) (M w.1.1.2) = y'.mask (M w.1.1.1) (M w.1.1.2) := by
      rw [EditJump.mask,EditJump.mask,ea,eb]
    have pos (V) (hv : V ∈ m'.b.selected) :
        0 < y.gain G (M w.1.1.1) (M w.1.1.2) V := by
      rw [EditJump.gain,mask]
      exact m'.positive V hv
    have eq : y.oddEnds G = y'.oddEnds G := by rw [EditJump.oddEnds,EditJump.oddEnds,ea,eb]
    rw [amt,eq]
    exact sub_le_sub (le_trans (add_le_add le_rfl (opt ⟨m'.b,m'.r,pos⟩)) price) le_rfl
  intro won
  refine Retail.edited_standard file hx hq ha hj hu a m opt price ?_
  have nn : 0 ≤ R.price * (Column.B:ℝ) :=
    mul_nonneg (d.positive _).le (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.B))
  rw [amt] at won
  exact fun _ _ a' y' m' => (won a' y' m').trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ends nn) _)

theorem winner (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (ok : Basis.Bypass.Listed q (q.portion P.tree J) J U choices)
    (ready : ∀ w ∈ choices, Eligible P A G J U w (f w)) :
    Retail.Standard P A G J (take (choices.map f)).1 := by
  have live : choices ≠ [] := by
    obtain ⟨_,_,_,p,t,a⟩ := A.edited_test G (mem_filter.mp hj).1 hu
    obtain ⟨y⟩ := q.min_jump hj (P.atTree (mem_filter.mp hj).1) a
    obtain ⟨_,hit,_⟩ := ok.complete p t a y
    exact List.ne_nil_of_mem hit
  obtain ⟨mem,low⟩ := least (v:=choices.map f) (mt List.map_eq_nil_iff.mp live)
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
  rw [←eq]
  apply (ready _ hw).supplies
  intro p t a y m
  obtain ⟨v,hv,rfl,rfl,left,right⟩ := ok.complete p t a y
  have lt : (f w).2 ≤ (f v).2 := eq.symm ▸ low (f v) (List.mem_map_of_mem hv)
  exact ((ready _ hv).covers y left right m).trans (sub_le_sub_left (by exact_mod_cast lt) _)

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.winner
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.eligible
