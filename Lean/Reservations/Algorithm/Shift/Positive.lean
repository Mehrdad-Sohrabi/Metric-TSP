import Shift.Move
import Shift.Shores

/-! # The positive-site decision as an exact rational computation -/
namespace Reservations.ShiftMachine
open MetricTSP Bands Region Finset

def unitMarkup (t q : ℚ) :=
  max 0 (q/t - 1 - Column.u) / (1 + Column.u)

def unitScore (z e p : ℚ) :=
  (1 + Column.u)*z - Column.ds*(1+2*z) - Column.ds*e/2 +
    (1+Column.u)*z*(Column.ds/(1+Column.u)-p)

def pairMinimum (m : MatrixInput) (a : Event) :=
  value m (cheapest m (Prim.pairs (countCities m),a.2.2.1))

def siteGain (p : Raw) (a : Event) :=
  let w := values p a.2.2
  a.1 * unitScore (rate w) (w.2.2.1+w.2.2.2) (unitMarkup a.1 (pairMinimum p.1 a))

def positiveRows (p : Raw) (data : Layout) :=
  (historyRows data).filter fun a => decide (0 ≤ siteGain p a)

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {R : Bands.Region d}
  {hw : edgeVec n xs ∈ TSPGap.subtourLP n} {P : Schedules d hw}
  {s : Step n} {a : Event} {data : Layout}

lemma unitMarkup_eq (t q : ℚ) :
    (unitMarkup t q:ℝ) = surcharge t q := by
  simp only [unitMarkup,surcharge,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_max,
    Rat.cast_sub,Rat.cast_zero]

lemma unitScore_eq (z e p : ℚ) :
    (unitScore z e p:ℝ) = Incidence.sitePrice (Column.u:ℝ) (Column.ds:ℝ) ratio z e p := by
  unfold unitScore Incidence.sitePrice ratio
  push_cast
  rfl

lemma pairMinimum_eq (hc : Metric c) (ha : Carries R s a) (hs : s.Available R) :
    (pairMinimum (input c) a : ℝ) = least (realCost c) (TSPGap.betweenEdges s.U s.V) := by
  obtain ⟨e,he⟩ := hs.adj.2
  have hu : decode n a.2.2.1.1 = s.U := congrArg Step.U ha.2
  have hv : decode n a.2.2.1.2 = s.V := congrArg Step.V ha.2
  have h := cheapest_spec hc (names_all n) a.2.2.1.1 a.2.2.1.2
    ⟨e,mem_univ _,by rw [hu,hv]; exact (mem_inter.mp he).1⟩
  rw [hu,hv] at h
  obtain ⟨f,_,hf,hn,hmin⟩ := h
  rw [pairMinimum,count_eq,least_eq hf (fun e => hmin e (mem_univ _))]
  exact congrArg (fun z : ℚ => (z:ℝ)) (named_value hc hn)

lemma siteGain_eq (h : ReplayInput c xs) (ha : Carries R s a) (hs : s.Available R) :
    (siteGain (input c,xs) a : ℝ) = R.value s := by
  have hv := values_spec (h.ready ha) (L := a.2.1) (p := a.2.2) (ha.2.symm ▸ hs)
  rw [ha.2] at hv
  have hp : (a.1 : ℝ) = R.price := ha.1
  have he : (((values (input c,xs) a.2.2).2.2.1 + (values (input c,xs) a.2.2).2.2.2 : ℚ) : ℝ) =
      (s.trial (edgeVec n xs)).left + (s.trial (edgeVec n xs)).right := by
    rw [Rat.cast_add,← hv]
    rfl
  dsimp only [siteGain]
  rw [Rat.cast_mul,unitScore_eq,he,rate_eq,hv,unitMarkup_eq,hp,pairMinimum_eq h.metric ha hs]
  rfl

noncomputable def positives (P : Schedules d hw) : Selection d :=
  fun R => (P.localPlan R).positive R

lemma positives_subset (P : Schedules d hw) (R : Bands.Region d) :
    positives P R ⊆ (P.localPlan R).steps := (P.localPlan R).positive_subset R

theorem positives_spec (h : ReplayInput c xs) (hr : Coverage P data) :
    Retained P (positives P) (positiveRows (input c,xs) data) := by
  refine ⟨positives_subset P,?_,?_⟩
  · intro a ha
    obtain ⟨hm,hg⟩ := List.mem_filter.mp ha
    obtain ⟨R,s,hs,ha'⟩ := hr.all.sound _ hm
    have hge := Rat.cast_nonneg (K := ℝ) |>.mpr (of_decide_eq_true hg)
    rw [siteGain_eq h ha' ((P.localPlan R).selected s hs).toAvailable] at hge
    exact ⟨R,s,mem_filter.mpr ⟨hs,hge⟩,ha'⟩
  · intro R s hs
    obtain ⟨hs',hg⟩ := mem_filter.mp hs
    obtain ⟨a,ha,ha'⟩ := hr.all.complete R s hs'
    refine ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true ?_⟩,ha'⟩
    exact Rat.cast_nonneg.mp ((siteGain_eq h ha' ((P.localPlan R).selected s hs').toAvailable).symm ▸ hg)

end Reservations.ShiftMachine
