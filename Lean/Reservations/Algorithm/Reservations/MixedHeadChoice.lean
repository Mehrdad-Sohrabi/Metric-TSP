import Reservations.MixedHeadPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# An eligible tariff at every parent
A minimum over three choices gives a single split schedule. All
later comparisons can test that schedule against any admissible
price, including the two parts of a half assignment.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules HeadPole
open Exterior.Controls.Region (Stage mixedBill mixedExtra phiBill)
open scoped Classical
set_option maxHeartbeats 3500000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)

def admitted (m : Stage.Split) :=
  (eligibleRegion P → m.allowed (Grid.excess x P.P)) ∧ (¬eligibleRegion P → m = .plain)

theorem plain_admitted : admitted P .plain := ⟨fun _ => trivial,fun _ => rfl⟩

def offer (m : Stage.Split) := priceChange L (fun _ => m) P

theorem minimum_offer :
    ∃ m : Stage.Split, admitted P m ∧ ∀ v, admitted P v → offer L P m ≤ offer L P v := by
  let S := ({.plain,.full,.half} : Finset Stage.Split).filter (admitted P)
  have hs (v : Stage.Split) : v ∈ S ↔ admitted P v := by
    have h : v ∈ ({.plain,.full,.half} : Finset Stage.Split) := by cases v <;> simp
    exact (mem_filter.trans (and_iff_right h))
  obtain ⟨m,hm,hle⟩ := exists_min_image S (offer L P) ⟨.plain,(hs _).mpr (plain_admitted P)⟩
  exact ⟨m,(hs _).mp hm,fun v hv => hle v ((hs _).mpr hv)⟩

def bestSplit : Stage.Split := Classical.choose (minimum_offer L P)

theorem best_ok : EligibleSplit (bestSplit L) :=
  fun Q => (Classical.choose_spec (minimum_offer L Q)).1

theorem best_le (v : Stage.Split) (hv : admitted P v) :
    priceChange L (bestSplit L) P ≤ offer L P v :=
  (Classical.choose_spec (minimum_offer L P)).2 v hv

theorem plain_offer :
    offer L P .plain = (cQ:ℝ)*phiBill (Grid.excess x P.P) - mixedRoom L P.P := by
  simp only [offer,priceChange,tariffBase,Stage.Split.penalty,Stage.Split.fraction,
    zero_mul,sub_zero,add_zero]

theorem best_nonpos : priceChange L (bestSplit L) P ≤ 0 := by
  refine (best_le L P _ (plain_admitted P)).trans ?_
  rw [plain_offer]
  exact sub_nonpos.mpr (mixedRoom_ge L P)

theorem outside_eq : L.outsideD P = candidateD L P := by
  refine sum_congr rfl fun U hU => ?_
  have hb : P.outer U < 1 := (mem_filter.mp hU).2.2.2
  rw [candidateUnit,max_eq_right (sub_nonneg.mpr hb.le)]

theorem candidateD_nn : 0 ≤ candidateD L P :=
  sum_nonneg fun U _ => le_min (P.outer_nn hx U) (le_max_left _ _)

theorem full_low {e z : ℝ} (hy : e ≤ (y:ℝ)) :
    (cStar:ℝ)*(mixedBill e + mixedExtra e z) = remainingPrice e := by
  rw [remaining_low hy]
  have hb : mixedBill e = phiBill e := by
    unfold mixedBill phiBill
    split
    · rfl
    rfl
  rw [hb,mixedExtra,ite_eq_left hy]
  split_ifs <;> first | rfl | linarith

def lowParent : Prop :=
  Fin.last n ∉ P.P ∧ P.P ∉ L.removals ∧ Grid.excess x P.P ≤ (y:ℝ)

theorem best_low (h : lowParent L P) :
    priceChange L (bestSplit L) P ≤ -(headCoeff * candidateD L P) := by
  have hy : Grid.excess x P.P ≤ 0.4 := h.2.2.trans (by norm_num [y])
  have hp : eligibleRegion P := ⟨h.1,hy.trans_lt (by norm_num)⟩
  have ha : admitted P .full := ⟨fun _ => hy,fun nh => (nh hp).elim⟩
  refine (best_le L P .full ha).trans ?_
  simp only [offer,priceChange,tariffBase,Stage.Split.penalty,Stage.Split.fraction,
    add_zero,one_mul,outside_eq,full_low h.2.2]
  rw [mixedRoom,ite_eq_right h.2.1,sub_self,zero_sub]

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.best_low
