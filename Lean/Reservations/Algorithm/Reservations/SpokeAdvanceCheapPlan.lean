import Reservations.SpokeAdvanceCheapest
import Reservations.SpokeAdvanceSupplementPrice
import Reservations.SiteExtraCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! On a diffuse pair with a sufficiently cheap final label, replace the
single optional direction by a fixed contact with no directional request.
All incoming masses, enabled flags and mate requests are preserved. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
namespace Cheap
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}

def support (L : D.Schedules hx) (i : Fin L.m) : Prop :=
  CheapestSpread L i ∧ ∃ V ∈ (L.localPlan (L.site i)).final,
    ∃ e ∈ L.contactEdges i (L.U i) V, c e / L.price i - 1 ≤ 0.0045

def take (L : D.Schedules hx) (i : Fin L.m) :=
  if support L i then L.price i * 0.0205 else 0

def due (L : D.Schedules hx) (i : Fin L.m) :=
  if support L i then sideReceipt L i else 0

theorem take_nonneg (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ take L i :=
  ite_nonneg (mul_nonneg (sitePrice_nonneg L i) (by norm_num)) le_rfl

theorem due_le_take (L : D.Schedules hx) (i : Fin L.m) : due L i ≤ take L i := by
  rw [due,take]
  split
  next hi =>
    rw [sideReceipt]
    refine mul_le_mul_of_nonneg_left ?_ (sitePrice_nonneg L i)
    have hg : (gamma:ℝ) ≤ 0.5 := by
      have h := Grid.sc_le (by decide +kernel : gamma ≤ 1/2)
      push_cast at h
      linarith only [h]
    by_cases hs : sideAvailable L i
    · obtain ⟨hu,V,hv,_,hm⟩ := side_source_spec hs
      have hb := (L.localPlan _).bounded hx (L.in_plan i)
      have hl : sideBest L i ≤ 0.041 := by
        linarith only [hm,hi.1.light _ hu V hv,hb.1.trans hb.2]
      rw [sideRefund,side_output_sum hs]
      linarith only [mul_le_mul_of_nonneg_left hl gamma_nn,hg]
    simp only [sideRefund,sideOutput,hs,false_and,ite_false,add_zero,mul_zero]
    norm_num
  exact le_rfl

theorem due_le (L : D.Schedules hx) (i : Fin L.m) :
    due L i ≤ sideReceipt L i + take L i :=
  (due_le_take L i).trans (le_add_of_nonneg_left (side_receipt_nn L i))

def plan (L : D.Schedules hx) (rx : RationalData x) : ExtraAttachments L :=
  { fundedSupplement L rx with
    out := fun i U => if support L i then freeOutput L i U else (fundedSupplement L rx).out i U }

theorem exact_head (L : D.Schedules hx) (rx : RationalData x) :
    (plan L rx).inc = (fundedSupplement L rx).inc ∧
    (plan L rx).pair rx = (fundedSupplement L rx).pair rx ∧
    (plan L rx).en rx = (fundedSupplement L rx).en rx := ⟨rfl,rfl,rfl⟩

theorem off (rx : RationalData x) (hi : support L i) (U : Piece (n+1)) :
    (plan L rx).out i U = 0 :=
  by
    simp only [plan,ite_eq_left hi,(cheapest_sharing hi.1.primary).2.2.1]

theorem valid (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) : (plan L rx).Valid H := by
  have base := fundedSupplement_valid H hq hw
  have weak := supplement_valid H hq hw
  have sub (i U) : (plan L rx).out i U ≤ (fundedSupplement L rx).out i U := by
    by_cases hi : support L i
    · rw [off rx hi]
      exact (base.bounds i U).1.trans (base.bounds i U).2.1
    simp only [plan,ite_eq_right hi,le_refl]
  refine ⟨?_,?_,?_,weak.incoming,?_⟩
  · intro i U
    have h : (plan L rx).inc i U ≤ (plan L rx).out i U := by
      by_cases hi : support L i
      · rw [off rx hi]
        exact ((cheapest_sharing hi.1.primary).2.2.1 U).le
      simp only [plan,ite_eq_right hi]
      exact (base.bounds i U).2.1
    exact ⟨(base.bounds i U).1,h,(sub i U).trans (base.bounds i U).2.2.1,
      (base.bounds i U).2.2.2⟩
  · intro i U h
    exact base.active i U (h.imp_left fun hn => hn.trans_le (sub i U))
  · intro i U h
    obtain ⟨⟨V,hV,ha,hm⟩,h₁,h₂⟩ := base.attach i U (h.trans_le (sub i U))
    exact ⟨⟨V,hV,ha,(sub i U).trans hm⟩,h₁,h₂⟩
  intro i hk
  obtain ⟨h,h'⟩ := base.compatible i hk
  exact ⟨h,fun U V hU hV => h' _ _ (hU.trans_le (add_le_add le_rfl (sub i U)))
    (hV.trans_le (add_le_add le_rfl (sub i V)))⟩

open Laminar.HeadSite.Access HeadPole

theorem same_low (H : (𝒵).Selection) (en : Fin L.m → Piece (n+1) → Prop)
    {a b : Fin L.m → Piece (n+1) → ℝ} (eq : a i U = b i U) :
    H.lowAt a en i U = H.lowAt b en i U := by
  let z := fun r : ℝ =>
    if Fin.last n ∉ U ∧ geometricStop L U ∧ (en i U ∨ H.outgoing i U + r ≠ 0)
    then (gamma:ℝ)*HeadT1.restore (Grid.excess x U) else 0
  exact congrArg z eq

theorem same_enabled (H : (𝒵).Selection) (en : Fin L.m → Piece (n+1) → Prop)
    (pair : Fin L.m → Piece (n+1) → ℝ)
    {a b : Fin L.m → Piece (n+1) → ℝ} (eq : a i U = b i U) :
    H.enabledAdd a en pair i U = H.enabledAdd b en pair i U := by
  let z := fun r : ℝ =>
    if Fin.last n ∈ U then 0 else
      (if H.outgoing i U + r = 0 ∧ ¬ en i U then 0 else
        (gamma:ℝ)*HeadT1.restore (Grid.excess x U)) +
        (chi:ℝ)*HeadSite.surcharge (Grid.excess x U) ((𝒵).incoming i U + pair i U)
  exact congrArg z eq

theorem price_same (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) {A B : ExtraAttachments L}
    (inc : A.inc = B.inc) (mate : A.mate = B.mate)
    (out : ∀ U, A.out i U = B.out i U) :
    revisedPrice rx H E far A i = revisedPrice rx H E far B i := by
  have pair : A.pair rx = B.pair rx := by
    funext j U
    rw [ExtraAttachments.pair,ExtraAttachments.pair,mate]
  have en : A.en rx = B.en rx := by
    funext j U
    rw [ExtraAttachments.en,ExtraAttachments.en,mate]
  rw [revisedPrice,revisedPrice,inc,pair,en]
  let pairAt := fun j U => B.inc j U + B.pair rx j U
  have ha (U : Piece (n+1)) :
      H.enabledAdd (A.far far) (B.en rx) pairAt i U =
      H.enabledAdd (B.far far) (B.en rx) pairAt i U := by
    apply same_enabled
    simp only [ExtraAttachments.far,out]
  have hb (U : Piece (n+1)) :
      H.lowAt (A.far far) (B.en rx) i U =
      H.lowAt (B.far far) (B.en rx) i U := by
    apply same_low
    simp only [ExtraAttachments.far,out]
  dsimp only [pairAt] at ha
  unfold enabledNet lowRefund
  rw [ha,ha,hb,hb]
  simp only [ExtraAttachments.far,out]

theorem cost (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :
    Discount.rest rx W (revisedPrice rx H E far (plan L rx)) i =
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i + due L i := by
  by_cases hi : support L i
  · rw [due,ite_eq_left hi,fundedSupplement_rest rx H E far W i]
    have he : revisedPrice rx H E far (plan L rx) i = revisedPrice rx H E far (supplement L rx) i :=
      price_same rx H E far rfl rfl (fun _ => ite_eq_left hi)
    rw [Discount.rest,Discount.rest,he]
  have he : revisedPrice rx H E far (plan L rx) i =
      revisedPrice rx H E far (fundedSupplement L rx) i :=
    price_same rx H E far rfl rfl (fun _ => ite_eq_right hi)
  rw [due,ite_eq_right hi,add_zero,Discount.rest,Discount.rest,he]

theorem cost_sum (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (W : Realized L T) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (plan L rx)) i) =
     (∑ i, Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i) +
       ∑ i, due L i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => cost rx H E far W i

theorem refund (rx : RationalData x) (H : (𝒵).Selection)
    (far : Fin L.m → ℝ) :
    H.lowRefund ((plan L rx).far far) ((plan L rx).en rx) =
      H.lowRefund ((fundedSupplement L rx).far far) ((fundedSupplement L rx).en rx) := by
  funext i
  have one (U : Piece (n+1)) (hu : U ∈ (L.step i).ends) :
      H.lowAt ((plan L rx).far far) ((plan L rx).en rx) i U =
        H.lowAt ((fundedSupplement L rx).far far) ((plan L rx).en rx) i U := by
    by_cases hi : support L i
    · have he : (plan L rx).en rx i U := side_labels rx (cheapest_sharing hi.1.primary) hu
      simp [lowAt,he]
    have hout : (plan L rx).out i U = (fundedSupplement L rx).out i U := ite_eq_right hi
    apply same_low
    simp only [ExtraAttachments.far,hout]
  exact congrArg₂ HAdd.hAdd (one (L.U i) (mem_insert_self ..))
    (one (L.V i) (mem_insert_of_mem (mem_singleton_self _)))

end Cheap
end Reservations.Assembly
#print axioms Reservations.Assembly.Cheap.cost_sum
