import Reservations.SiteOrdinary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordinary and fixed reimbursement at the manuscript rates (§12)

Medium sites and high sites with two small members are settled here.
For a high site with a single small member, the additional direct and
head payments are separated from its assignment and witness payments.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule SiteRequests
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {C : ChildTrees D}

local notation "𝒵" => fundedRequests L p q t l w

theorem medium_covered (rx : RationalData x) (p : Fin L.m → ℝ)
    (q : Fin L.m → Piece (n+1) → ℝ) (t l w : Fin L.m → ℝ)
    {i : Fin L.m} (hi : isMedium L i) :
    lowerNetSiteCost L rx p q t l i + componentFees L i ≤
      (fundedRequests L p q t l w).ordinary i := by
  let Z := fundedRequests L p q t l w
  have hh : ¬ highSingle L i := fun h => hi.2.not_ge h.1
  have he : Z.pool i (smallerEnd L i) = p i := by
    simp only [Z,fundedRequests,withLargePool,hh,false_and,ite_false,allContactPool,
      contactPool,ite_eq_right hi.1.not_gt,ite_true]
  have hb : p i ≤ Z.total i := by
    rw [← he,total_eq]
    have hz := le_max_left (0:ℝ) (Z.witness i)
    apply le_add_of_le_of_nonneg _ hz
    have h := (smallerEnd_spec L i).1
    rcases mem_insert.mp h with h|h
    · rw [h]
      exact le_add_of_le_of_nonneg (le_max_right ..) (le_max_left ..)
    rw [mem_singleton.mp h]
    exact le_add_of_nonneg_of_le (le_max_left ..) (le_max_right ..)
  have ha := mul_le_mul_of_nonneg_left hb gamma_nn
  have h1 := mul_nonneg gamma_nn (high_small_nn L i)
  have h2 := mul_nonneg gamma_nn (Z.inTotal_nn i)
  change _ ≤ Z.ordinary i
  rw [lowerNetSiteCost,ite_eq_right hh,allSiteCost,ite_eq_right hi.1.not_gt,
    ite_eq_left hi.2,componentFees,SiteRequests.ordinary]
  linarith only [ha,h1,h2,Paths.Global.improvement_nn L i]

theorem high_two_covered (rx : RationalData x) (p : Fin L.m → ℝ)
    (q : Fin L.m → Piece (n+1) → ℝ) (t l w : Fin L.m → ℝ)
    {i : Fin L.m} (hi : (fH:ℝ) ≤ (L.trial i).z) (hl : largeEx L i ≤ (y:ℝ)) :
    lowerNetSiteCost L rx p q t l i ≤ (fundedRequests L p q t l w).ordinary i := by
  have hh : ¬ highSingle L i := fun h => hl.not_gt h.2
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi
  rw [lowerNetSiteCost,ite_eq_right hh,allSiteCost,ite_eq_right hk.not_gt,
    ite_eq_right hi.not_gt,ite_eq_right hl.not_gt]
  exact (sub_le_self _ (Paths.Global.improvement_nn L i)).trans (ordinary_nn _ _)

theorem high_small_pool (p : Fin L.m → ℝ)
    (q : Fin L.m → Piece (n+1) → ℝ) (t l w : Fin L.m → ℝ)
    {i : Fin L.m} (hi : highSingle L i) :
    let Z := fundedRequests L p q t l w
    Z.pool i (smallerEnd L i) = t i ∧ Z.pool i (largerEnd L i) = l i ∧
      t i ≤ Z.inTotal i ∧ t i + l i + w i ≤ Z.total i ∧ t i ≤ Z.total i := by
  let Z := fundedRequests L p q t l w
  have hp := high_pair L i hi
  have hs : Z.pool i (smallerEnd L i) = t i := by
    simp [Z,fundedRequests,withLargePool,hp.ne,allContactPool,hi]
  have hl : Z.pool i (largerEnd L i) = l i := by
    simp [Z,fundedRequests,withLargePool,hi]
  have he : Z.total i = max 0 (t i) + max 0 (l i) + max 0 (w i) := by
    rw [Z.total_eq,← hs,← hl]
    change max 0 (Z.pool i (L.step i).U) + max 0 (Z.pool i (L.step i).V) + max 0 (w i) = _
    unfold smallerEnd largerEnd
    split
    · rfl
    rw [add_comm (max 0 (Z.pool i (L.step i).U))]
  refine ⟨hs,hl,?_,?_,?_⟩
  · have hy : cutSum x (smallerEnd L i)-2 ≤ (Sites.yPlus:ℝ) := le_trans hp.small y_le_plus
    refine le_trans ?_ (Z.incoming_le_total i hp.left)
    rw [incoming,ite_eq_left ⟨hy,.inr ⟨hi,rfl⟩⟩,hs]
    exact le_max_right ..
  · rw [he]
    exact add_le_add (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_right ..)
  rw [he]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_max_right ..) (le_max_left ..))
    (le_max_left ..)

def assignedA (L : D.Schedules hx) (i : Fin L.m) : ℝ :=
  if highCount L i = 0 then 0 else Sites.Astar

theorem high_ordinary (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ht : HighDirections L t) {i : Fin L.m} (hi : highSingle L i) :
    (Sites.r:ℝ)*t i + (gamma:ℝ)*l i + (gamma:ℝ)*w i + assignedA L i ≤
      (𝒵).ordinary i + H.fixed E i := by
  obtain ⟨_,_,hi',hm,htm⟩ := high_small_pool p q t l w hi
  apply add_le_add
  · have hr : (Sites.r:ℝ) = 3*(gamma:ℝ)/2 := by
      exact_mod_cast (by decide +kernel : Sites.r = 3*gamma/2)
    rw [hr,SiteRequests.ordinary]
    linarith only [mul_le_mul_of_nonneg_left hi' gamma_nn,mul_le_mul_of_nonneg_left hm gamma_nn]
  rw [assignedA]
  split
  · exact H.fixed_nn E i
  next hn =>
    have hstar : (Sites.aStar:ℝ) ≤ t i := by
      rcases (ht i).1 hi with ⟨_,h0⟩|⟨_,_,_,hh,_⟩
      · exact (hn (card_eq_zero.mpr h0)).elim
      exact hh.le
    have hA : (Sites.Astar:ℝ) = (Sites.σ:ℝ)*Sites.aStar := by
      exact_mod_cast (by decide +kernel : Sites.Astar = Sites.σ*Sites.aStar)
    rw [hA]
    exact (mul_le_mul_of_nonneg_left (hstar.trans htm) sigma_nn).trans (H.fixed_min E i)

end Reservations.Assembly
