import CloudSecondAwardBill
import CloudAwardPairCost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Unconditional and conditioned acceptance by the same calculation
for both types of represented mark. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m q k : J} {u v b : Bool}

include H g hb

theorem single_result (p : D.SinglePair j) (b : Bool) : ForcedResult C μ j b := by
  have he := p.pair.trans (add_comm _ _)
  have hT : ∀ c ∈ C.δ.red j b, Tariff C μ j p.k p.i p.c p.b c :=
    fun _ hc => single_tariff H g hb p hc
  have hB := (ordinary_bill C p b).weaken (G:=lost C j b) (fun _ h => ⟨h.1,.inl h.2⟩)
  refine ⟨?_,fun l _ => cond_le H g hb p.earlier he hB hT l,
    fun l hl nc _ => sharp_le H g hb p.earlier he hB hT hl.symm nc,
    approved H g hb p.earlier he hB hT⟩
  exact (mono H none (fun z h => ⟨h.1,Or.inl h.2⟩)).trans (single_le H g hb p b)

theorem duo_result (hd : D.Double j) (b : Bool) (hc : (D.forcedW (C.δ.red j b) j).card ≠ 2) :
    ForcedResult C μ j b := by
  obtain ⟨m,q,t,u,v,w,hq,ht,hqt,hA,hB,hF,hE⟩ := duo C hd b hc
  have hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c :=
    fun _ h => double_tariff H g hb hq ht hqt hA hB h hF
  have he : Bill C j b (lost C j b) (basic D m q u v) := hE
  refine ⟨basic_le H g hb hq hA he hT ?_,fun l _ => cond_le H g hb hq hA he hT l,
    fun l hl nc _ => sharp_le H g hb hq hA he hT hl.symm nc,
    approved H g hb hq hA hE hT⟩
  intro h
  exact double_ordinary C hA hB h rfl

theorem single_accept (p : D.SinglePair j) (b : Bool) (t : J) (e : Bool)
    (h : (t = p.k ∧ e = p.c) ∨ (t = p.i ∧ e = p.b)) :
    15/128 ≤ μ (fun z => ind (C.inSpan z (D.value j b)) *
      (1 - miss (D.mark t) z.x * ind (z.s t = e))) := by
  have below : D.ht t < D.ht j := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact p.below
    exact p.earlier.trans p.below
  have ge : ∀ z, wants D t e z → basic D p.k p.i p.c p.b z := by
    intro z h₁
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl h₁
    exact Or.inr h₁
  have le : cost μ none (denied C j b (wants D t e)) ≤ 17/64 := by
    refine (mono H none (G:=denied C j b (basic D p.k p.i p.c p.b)) ?_).trans (single_le H g hb p b)
    exact fun z hz => ⟨hz.1,hz.2.imp_right (ge z)⟩
  have eq := slot_cut H g hb (narrow_none D).good (j:=j) (by simp [ValidAt]) b
    (knows_wants C _ t e) (by decide) (fun z => by
      simp [wants,dry,Selection.flip,(D.ht_ne below).symm])
  have rw₁ (z : Outcome J A) :
      ind (pass C j b z ∧ ¬wants D t e z) =
        ind (C.inSpan z (D.value j b)) * (1 - miss (D.mark t) z.x * ind (z.s t = e)) := by
    rw [ind_and]
    by_cases h₁ : z.x (D.mark t) = 0 <;> by_cases h₂ : z.s t = e <;>
      by_cases h₃ : C.inSpan z (D.value j b) <;> simp [pass,wants,dry,ind,miss,h₁,h₂,h₃]
  rw [cost_none,funext rw₁] at eq
  linarith only [eq,le]

theorem conditional_id (j k : J) (b : Bool) (h : k ≠ j) :
    4 * μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value j b))) =
      1/2 - cost μ (some (D.mark k)) (lost C j b) := by
  have e := slot_id H g hb (narrow_mark D k).good (valid_mark C.hh h) b
  rw [cost_some H,←mul_assoc] at e
  norm_num only [Nat.ofNat_pos,show (2:ℝ)*2 = 4 by norm_num] at e
  exact e

theorem special_Z (p : D.SinglePair j) (b : Bool) (jk : j ≠ k)
    (hs : D.mark p.k + D.mark p.i ∈ C.δ.red j b) :
    7/128 ≤ μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value j b))) := by
  have le : cost μ (some (D.mark k)) (lost C j b) ≤ 9/32 :=
    (mono H _ (fun z h => ⟨h.1,Or.inl h.2⟩)).trans (special_cond H g hb p b hs k)
  linarith only [le,conditional_id H g hb j k b jk.symm]

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.duo_result
#print axioms Reservations.Paper.Fair.Search.Select.Award.single_accept
#print axioms Reservations.Paper.Fair.Search.Select.Award.special_Z
