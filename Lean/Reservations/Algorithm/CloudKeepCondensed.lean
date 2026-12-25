import CloudKeepLocal
import CloudKeepFlags
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Eliminating two unnecessary input flags

At low rates, an endpoint has a low assignment exactly when its
ordinary request is positive. In a principal step all positive rises
are in its designated component, so the second branch cannot occur.
In all other cases the corresponding bit is ignored by both tests.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1600000
set_option maxRecDepth 8200

def automatic (P : Cells) (g : Evaluation) :=
  siteData g P ((listedIn g.1.1.1 P g.2.1.1.1,listedIn g.1.1.1 P g.2.1.1.2),false)

def generate (P : Cells) (G : List Evaluation) := G.map (automatic P)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}
    {rx : RationalData x} {P : Cells} {p t l w : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}

local notation "Z" => fundedRequests L p q t l w
local notation "Q" => L.localPlan (L.site i)

theorem primary_first (hp : L.Principal i) : highSecond L i = false := by
  have sub : (Q).highPositive (L.step i) ⊆ (L.step i).C := by
    intro V hv
    obtain ⟨hV,rise⟩ := mem_filter.mp hv
    have rest := (Q).after _ (L.in_plan i) (mem_filter.mp hV).1
    by_contra out
    have cut {U} (hu : U ∈ (L.step i).ends) : ¬(L.site i).graph.Adj U V :=
      fun a => out ((L.avail i).single hp rest hu a.symm)
    have a := cut (mem_insert_self _ _)
    have b := cut (mem_insert_of_mem (mem_singleton_self _))
    simp [Region.Schedule.rise,Region.load,(L.site i).link_zero a,
      (L.site i).link_zero b,Incidence.increase] at rise
  exact decide_eq_false (not_not.mpr sub)

theorem low_request (hp : ListsPool Z P) (hq : LowDirections L rx q)
    (hz : (L.trial i).z < (k0:ℝ)) (U : Cell) (hu : members (n+1) U ∈ (L.step i).ends) :
    listedIn (n+1) P U = (Q).hasLow (L.step i) (members (n+1) U) := by
  apply Bool.eq_iff_iff.mpr
  rw [listedIn_iff,hp _ _ hu,low_pool_eq _ _ _ _ _ hz,hasLow,decide_eq_true_eq]
  rcases ((hq i).2 hz).1 _ hu with ⟨zero,none⟩|⟨V,hv,_,pos,_⟩
  · simp [zero,none]
  have nn : (0:ℝ) < Sites.aStar := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Sites.aStar)
  exact iff_of_true (nn.trans pos) ⟨V,hv⟩

def realBits (L : d.Schedules hx) (i : Fin L.m) :=
  (((Q).hasLow (L.step i) (L.U i),(Q).hasLow (L.step i) (L.V i)),highSecond L i)

theorem bit_independent (g : Evaluation) (P : Cells) (r : ℕ)
    (x y : (Bool × Bool) × Bool)
    (low : trialRate g < k0 → x.1 = y.1) (pri : opened g = true → x.2 = y.2) :
    Sign.sources (siteData g P x) = Sign.sources (siteData g P y) ∧
    Sign.targets r (siteData g P x) = Sign.targets r (siteData g P y) := by
  have upper : Sign.upper (siteData g P x) = Sign.upper (siteData g P y) := by
    by_cases h : opened g = true
    · simp only [Sign.upper,siteData,pri h]
      rfl
    simp [Sign.upper,siteData,h]
  have enable (b) : Sign.enabled (siteData g P x) b = Sign.enabled (siteData g P y) b := by
    rw [Sign.enabled,Sign.enabled,upper]
    by_cases h : trialRate g < k0
    · simp only [siteData,low h]
      rfl
    have z (t) : Sign.low (siteData g P t) = false := by simp [Sign.low,siteData,h]
    simp only [Sign.mate,z,Bool.false_and,Bool.or_false]
    rfl
  have pos (b) : Sign.positive r (siteData g P x) b = Sign.positive r (siteData g P y) b := by
    simp only [Sign.positive,Sign.grant,upper]
    by_cases h : trialRate g < k0
    · simp only [siteData,low h]
      rfl
    have z (t) : Sign.low (siteData g P t) = false := by simp [Sign.low,siteData,h]
    simp only [Sign.mate,Sign.available,z,Bool.false_and,Bool.or_false]
    cases b <;> rfl
  simp only [Sign.sources,Sign.targets,enable,pos]
  exact ⟨rfl,rfl⟩

theorem Snapshot.automatic_correct (h : Snapshot L i g)
    (hp : ListsPool Z P) (hq : LowDirections L rx q) :
    ∃ a, Sign.Describes rx Z i a ∧ Sign.sources (automatic P g) = Sign.sources a ∧
      Sign.targets n (automatic P g) = Sign.targets n a := by
  refine ⟨siteData g P (realBits L i),h.siteData_spec rx hp rfl rfl rfl,?_⟩
  apply bit_independent
  · intro hz
    have ht : (L.trial i).z < (k0:ℝ) := by
      rw [← h.trialRate_eq,Rat.cast_lt]
      exact hz
    have hu := low_request hp hq ht g.2.1.1.1 (h.atStep.first.symm ▸
      (show (L.step i).U ∈ (L.step i).ends from mem_insert_self _ _))
    have hv := low_request hp hq ht g.2.1.1.2 (h.atStep.second.symm ▸
      (show (L.step i).V ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _)))
    rw [h.atStep.first] at hu
    rw [h.atStep.second] at hv
    simp only [h.size,realBits,hu,hv]
    rfl
  exact fun op => (primary_first (h.opened_iff.mp op).1).symm

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.automatic_correct
