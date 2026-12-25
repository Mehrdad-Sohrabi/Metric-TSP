import CloudJointMateTests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Complete the emitted program from the final switch multiset.
The legality and piece parity obligations are discharged by the
dynamic switch algorithm independently of the order of instructions. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false


noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}


attribute [local irreducible] special specials receipts retained purchases Receipt.tariff
  ordinary replay

theorem assemble {P : Plan (n+1) m} {X : Interleaved P k} (S : MixedSwitches X)
    (rates : Receipt.Tariff c (Receipt.tariff b.1.1.1))
    (sales : Sales P (purchases b.1 Y))
    (tests : ∃ row, specials b E agenda = (List.finRange k).map row ∧
      ∀ i, ChoicesAt.Good (X.edge i) (X.U i) (X.S i) (row i))
    {F : Fin k → Label (n+1)} (legal : seqLegal X S.step F)
    (record : Copies (seqCur X S.step F k) es)
    (pcs : ∀ i, Odd (crossings (X.U i)
      (seqCur X S.step F k + copies univ (causalPairs (seqCur X S.step F k) P.a P.b P.U)))) :
    ∃ w : S.Printed c (finish b E Y agenda es).1 (finish b E Y agenda es).2,
      w.F = F := by
  let G := seqCur X S.step F k
  let K := causalPairs G P.a P.b P.U
  let R := causalReserved G P.a P.b P.U
  have sw : P.swapped K R :=
    causalPairs_swapped _ _ _ _ (fun i h => P.away i ((show P.a i = P.b i from h) ▸ P.across i))
  have odd := causalPairs_odd G P.a P.b P.U P.across P.away P.earlier
  obtain ⟨total,g,geq,good⟩ := ordinary_paid sales rates record
  obtain ⟨f,feq,left⟩ := tests
  refine ⟨⟨F,K,R,legal,sw,odd,pcs,total,?_⟩,rfl⟩
  simp only [finish,feq,geq]
  exact ChoicesAt.sum_list _ _ left good

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT

theorem finish_spec (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) (listed : Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z) (S : (ℛ v).switches.Rule)
    (order : ∃ g, agenda = (List.finRange _).map g ∧
      ∀ i, Due.Assigned J A hh hc hT (g i) (σ i))
    {F : Fin (ℛ v).k → Label (n+1)}
    (legal : seqLegal (ℛ v).extra S.step F)
    (record : Copies (seqCur (ℛ v).extra S.step F (ℛ v).k) es)
    (pcs : ∀ i, Odd (crossings ((ℛ v).extra.U i)
      (seqCur (ℛ v).extra S.step F (ℛ v).k + copies univ
        (causalPairs (seqCur (ℛ v).extra S.step F (ℛ v).k)
          (ℛ v).plan.a (ℛ v).plan.b (ℛ v).plan.U)))) :
    ∃ w : S.switches.Printed c (finish b E Y agenda es).1 (finish b E Y agenda es).2,
      w.F = F := by
  have rates : Receipt.Tariff c (Receipt.tariff b.1.1.1) := by
    rw [←Prod.eta (p:=b.1.1.1),ok.count]
    exact Receipt.from_vectors ok.cost
  exact assemble S.switches rates (sales (v:=v) ok listed)
    (special_list (v:=v) stock ok sim order) legal record pcs
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.finish_spec
