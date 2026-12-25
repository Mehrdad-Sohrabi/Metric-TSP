import Reservations.CloudCyclePrimary
import Reservations.CloudAcyclicNearV
import Reservations.SiteDenseSecond
import Reservations.SiteCountCover
import Reservations.SiteAssignedVolume
import Reservations.SiteOrdinaryPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The silent high-rate mate. When both ends touch the unique other
component, the strict competing trial forces a positive small offer on V. -/
noncomputable section
namespace Reservations.Assembly.Mate
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {g : ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem quiet (H : (𝒵).Selection) (ha : FarDirections L a)
    (ht : HighDirections L t) (hi : highSingle L i)
    (muted : H.outgoing i (L.V i) + farPortion L a i (L.V i) = 0) : silent L i := by
  intro hv
  have h := H.assigned_le i (high_pair L i hi).left
  rw [(high_small_pool p q t l w hi).1,hv] at h
  rcases (ht i).1 hi with hh|⟨v,hv',_,hpos,_⟩
  · exact card_eq_zero.mpr hh.2
  have pos : (0:ℝ) < Sites.aStar := by exact_mod_cast (by decide +kernel : 0 < Sites.aStar)
  change t i ≤ H.outgoing i (L.V i) at h
  linarith only [hpos,pos,h,muted,far_nonnegative ha i (L.V i)]

theorem missed (full : (L.localPlan (L.site i)).Full)
    (positive : 0 < (L.trial i).x) (hi : highSingle L i) (hm : silent L i)
    (hs : highSecond L i = true ∨ large L i) (h1 : (L.step i).increase (L.site i) = 1) :
    MissesSide (L.site i) (L.step i) := by
  by_contra bad
  let s := L.step i
  have h := L.avail i
  have hmax := (L.step_chosen full).maximal_of_not_preferred (fun h => hi.2.not_ge h.1)
  have hh := bad
  unfold MissesSide at hh
  push Not at hh
  obtain ⟨A,ha,he,hna⟩ := hh s.U (mem_insert_self _ _)
  obtain ⟨F,hf,hek,hnf⟩ := hh s.V (mem_insert_of_mem (mem_singleton_self _))
  have ht := h.off_strict hx hmax (L.selected i).eligible.2.1 hi.1 positive h1 ha hna he hf hnf hek
  have hn : ¬(L.trial i).left ≤ (L.trial i).right :=
    fun hl => ht.1.not_ge ((L.selected i).eligible.1.elim id (fun hv => hl.trans hv))
  rcases hs with hs|hs
  · exact (strict_second_support L full hi positive ⟨hs,h1,bad⟩).1 (hm (ite_eq_right hn))
  rw [large,largerEnd,ite_eq_right hn] at hs
  exact h.adj.ne hs

theorem quoted (ha : FarDirections L a) (full : (L.localPlan (L.site i)).Full)
    (hl : CountDirections L rx l) (positive : 0 < (L.trial i).x) (hi : highSingle L i)
    (hd : (L.trial i).z < mateDifference x (L.step i)) (hm : silent L i) (he : eligible L C i g) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i + (gamma:ℝ)*a i + (gamma:ℝ)*l i := by
  have hln : 0 ≤ l i := by
    by_cases h : countLarge L rx i
    · rcases ((hl i).1 h).1 with h|⟨v,hv,_,_,hp,_⟩
      · exact h.1.ge
      exact hp.le
    exact ((hl i).2 h).ge
  have ga := mul_nonneg gamma_nn (ha i).1
  have gl := mul_nonneg gamma_nn hln
  by_cases hn : highSecond L i = false ∧ ¬large L i ∧ (L.trial i).z ≤ 0.260
  · have stop : largerEnd L i = (L.step i).U := by
      rw [largerEnd]
      split
      next h => exact (hn.2.1 (ite_eq_left h)).elim
      rfl
    have paid (h : ¬2 ≤ (L.step i).increase (L.site i)) :
        (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*l i :=
      ((hl i).1 (.inr ⟨⟨hi,hn.2.2,hn.1,h⟩,.inr stop⟩)).2
    linarith only [near full hi hn.1 hd hm he hn.2.1 hn.2.2 hln paid,ga]
  have easy : highSecond L i = false → ¬(¬large L i ∧ (L.trial i).z ≤ 0.260) :=
    fun h h' => hn ⟨h,h'⟩
  by_cases hp : (L.step i).increase (L.site i) = 0
  · have hs : highSecond L i = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have h1 := (L.localPlan _).branch_strong hx full (L.in_plan i) hh
      exact zero_ne_one (((L.localPlan _).sideCredit_primary hx (L.in_plan i) hp).symm.trans h1)
    by_cases hD : 0 < (L.localPlan (L.site i)).D
    · have h := margin full hi rx
      simp [penalty,hp] at h
      exact le_add_of_le_of_nonneg (primary_pos ha hi hs hd hm he hp hD (easy hs) h.1 h.2) gl
    linarith only [zero_primary full rx hi hs hd hm he hp (not_lt.mp hD),ga,gl]
  linarith only [secondary full rx hi hd hm he hp (missed full positive hi hm) easy,ga,gl]

theorem price_eligible (C : ChildTrees D) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    eligible L C i (min (HeadT1.restore (Grid.excess x (L.V i)))
      (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i))) := by
  have hv := (sc_cut L i).2
  have hh : 0 ≤ removedVolume L C i := by
    rw [removedVolume, HeadSite.atChild]
    exact sum_nonneg fun _ _ => HeadSite.edge_nn _ hx _ _
  rw [max_eq_right (sub_nonneg.mpr hd.le)]
  refine ⟨le_min (HeadT1.restore_nn _) (le_min (sub_nonneg.mpr hd.le) hh),
    (min_le_left _ _).trans ?_,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [endpoint_excess x (L.V i) (j := (L.trial i).right) rfl hv]
  exact HeadT1.restore_half hv

end Reservations.Assembly.Mate
#print axioms Reservations.Assembly.Mate.quoted
