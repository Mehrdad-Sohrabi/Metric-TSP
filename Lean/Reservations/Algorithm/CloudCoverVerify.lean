import CloudCoverPackage
import CloudCoverPrinted
import CloudKeepColumns
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Any prescribed menu of pool walls is covered by the program.
Runtime inputs use neither the presumed budget nor the proof-side
representation of the original wall columns. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover
open SmallCut Flex MetricTSP Paths.Graphic Twins
set_option maxHeartbeats 4100000
set_option maxRecDepth 15000

noncomputable section
open scoped Classical
variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
    {T T₀ : Finset (Label n)} {hx : x ∈ subtourLP n}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges (realCost c) T).card) → Label n → ℝ}
    {r : Fin n} {K : Flex.Cells} {cs : List ℚ} {es : Edges} {U : List Route}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {budget : ℝ}
local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "R" => Ret d hn keep htop hsingle
local notation "Z" => zeroEdges (realCost c) T
local notation "Q" => (((((n,r.val),K),cs),U),table c,es)



variable {R₀ : List Flex.Record} {amount : Piece n → ℝ}

theorem checkout_spec {solve : Solver} (hs : Exact solve)
    (ht : IsKruskal (-realCost c) T) (h : Represents es T.val)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d)
    (hm : IsMetric (realCost c)) (h₀ : IsKruskal (-realCost c) T₀)
    (L A : d.Schedules hx) (hn₂ : 2 ≤ n)
    (hr : Flex.Records (T:=T) hn C por r amount R₀)
    {pool : PrimaryFlow (offer r (H ht r) (fullLabels d C (T:=T))) x (realCost c)
      ((C.fullPrescription T).links A hm h₀).s}
    (cheap : ∀ l, 0 < pool.weight l → Cover.p * twinCost (realCost c) r s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links A hm h₀).s l.1.1)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C A hm h₀ r pool)
    (paid : Supported ((offer r (H ht r) (fullLabels d C (T:=T))).withAux (fun a =>
        (poolSpsWith hn₂ ht (chainHeads_spec hn (htop:=htop) (hsingle:=hsingle) C por ht r)
          cheap walls a).col (realCost c))) (R).cells
      (headTests hn C hm hn₂ ht r (chainHeads_spec hn (htop:=htop) (hsingle:=hsingle) C por ht r))
      (realCost c) budget) :
    let least := ((C.fullPrescription T).links L hm h₀).least
    LinkedCover (realCost c) least
      (budget + (2-3*p)*(∑ i, realCost c (least i))) (linked solve (Q,R₀)) := by
  let least := ((C.fullPrescription T).links L hm h₀).least
  let price := (2-3*p)*(∑ i, realCost c (least i))
  have good := chainHeads_spec hn (htop:=htop) (hsingle:=hsingle) C por ht r
  obtain ⟨a,hd,hv,paidFor⟩ :=
    shop_spec (budget:=budget+price) hs ht h hk hu hc tie hm h₀ L hn₂
  obtain ⟨J,inst,Y,hw,matchCol⟩ :=
    columns_spec hn hm hn₂ ht r good hk hd hv hr cheap walls
  have buys := paidFor Y (poolSpsWith hn₂ ht good cheap walls) hw matchCol
  have matched := repairs_listed ht hc hm h₀ L tie hd
  refine link_aux (diagramWith_nested hn r _ good hn₂ ht hm)
    (all_with hn r _ good hn₂ ht hm) (C.full_count hn hm ht)
    (fun i j he => a.injective (Fin.ext he)) Y matched (buys ?_)
  rw [show budget+price-price = budget by ring]
  exact paid

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.checkout_spec
