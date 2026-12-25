import CloudSoftObjective
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordinary and prescribed-bypass winners -/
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

variable {D mask : Cells} {steps : List Location} {G : Edges n} {es : Cable.Rows}
    {U V : Cell}
local notation "p₀" => ((v₀,D),steps)
local notation "r₀" => (p₀,K,E)

variable {T : List Row} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {ledger : Ledger}
    {b₀ : q.HardChoice (q.portion P.tree J) J}
local notation "z₀" => (p₀, ledger)
local notation "links₀" => Sections.links T
local notation "trail₀" => ((n,links₀),K)

theorem optimal_ordinary (hi : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ht : Sections.Plan P J T) (hk : reads n K = J) (nd : (K.map (members n)).Nodup)
    (hj : J ∈ q.cyclic) (copies : Cable.Copies G es) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, Printed b (optimize z K T es [] []) ∧
      (∀ V ∈ b.selected, Even (crossings V G)) ∧
      ∀ (b' : q.HardChoice (q.portion P.tree J) J) (r' : b'.Release),
        (∀ V ∈ b'.selected, Even (crossings V G)) → P.softScore r' ∅ ≤ P.softScore r ∅ := by
  have ok : Admitted q (q.portion P.tree J) J G (reads n []) (reads n []) =
      (fun V => Even (crossings V G)) := by
    funext V
    simp [Admitted,reads]
  simpa only [show reads n [] = ∅ by simp [reads]] using
    optimal hi sz ht hk nd hj (by simp [reads]) copies [] ok (by simp [reads])

theorem admitted_edit (hx : x ∈ subtourLP n)
    {U p t : Piece n} (y : q.EditJump H J U) :
    Admitted q H J G {U} (y.mask p t) = (fun V => 0 < y.gain G p t V) := by
  funext V
  have flip : q.bond q.F V U = q.bond q.F U V := by
    rw [bond,bond,pairSum_comm x V U]
    by_cases e : (q.indexed q.F).Adj V U
    · rw [ite_eq_left e,ite_eq_left e.symm]
    rw [ite_eq_right e,ite_eq_right (fun a => e a.symm)]
  simp only [Admitted,singleton_ne_empty,false_or,sum_singleton,flip]
  apply propext
  constructor
  · rintro ⟨even,off,cheap⟩
    rw [EditJump.gain,ite_eq_right off,trim,eligibleAt,ite_eq_left even]
    exact lt_max_of_lt_right (sub_pos.mpr cheap)
  intro pos
  obtain ⟨off,even,_,eq⟩ := y.gain_info hx pos
  exact ⟨even,off,sub_pos.mp (eq ▸ pos)⟩

theorem optimal_edited (hi : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (ht : Sections.Plan P J T) (hk : reads n K = J) (nd : (K.map (members n)).Nodup)
    (hj : J ∈ q.cyclic) (copies : Cable.Copies G es) (hx : x ∈ subtourLP n)
    {u p t A C : Cell}
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J (M u) (M p) (M t))
    (odd : Odd (crossings (M u) G)) {y : q.EditJump (q.portion P.tree J) J (M u)}
    (ha : M A = y.route.a) (hb : M C = y.route.b) :
    ∃ m : SoftEdit y G (M p) (M t), Printed m.b (optimize z K T es [u] [p,t,A,C]) ∧
      ∀ m' : SoftEdit y G (M p) (M t), P.softScore m'.r {M u} ≤ P.softScore m.r {M u} := by
  have read : reads n [u] = {M u} := by simp [reads]
  have maskEq : reads n [p,t,A,C] = y.mask (M p) (M t) := by
    simp [reads,EditJump.mask,ha,hb]
  have sub : reads n [u] ⊆ q.final := by
    rw [read]
    exact singleton_subset_iff.mpr (q.blocks.sub _ (mem_filter.mp hj).1 a.inside)
  have valid := admitted_edit (p:=M p) (t:=M t) (G:=G) hx y
  rw [←read,←maskEq] at valid
  have safe (b : q.HardChoice (q.portion P.tree J) J) (r : b.Release)
      (pos : ∀ V ∈ b.selected, 0 < y.gain G (M p) (M t) V) (V) (hv : V ∈ b.selected) :
      b.after V ∉ reads n [u] := by
    rw [read]
    exact (show SoftEdit y G (M p) (M t) from ⟨b,r,pos⟩).after_ne hx
      (P.atTree (mem_filter.mp hj).1) a odd hv
  obtain ⟨b,r,pr,pos,win⟩ := optimal hi sz ht hk nd hj sub copies [p,t,A,C] valid safe
  rw [read] at win
  exact ⟨⟨b,r,pos⟩,pr,fun m' => win _ m'.r m'.positive⟩

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.optimal_ordinary
#print axioms Reservations.Paper.Ribbon.optimal_edited
