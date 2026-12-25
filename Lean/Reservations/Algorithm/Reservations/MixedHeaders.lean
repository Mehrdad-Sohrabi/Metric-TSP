import Reservations.MixedFloors
import Reservations.MixedTarget
/-! # Mixed pressure limits, increments and exact intercepts -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open PanelChart
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
structure Header (E : Endpoint) (v : Knot) : Prop where
  pmin : E.pmin = 200
  pmax : E.pmax = 240
  e₁ : E.e1 = 500000
  e₂ : E.e2 = 100000
  low : E.lowT = 20
  pos : 0 < E.hD
  intercept : (E.hN:ℝ) / E.hD = 100000000 * price 0.516 v.b v.r v.w v.bonus
  slope : E.hB = 0

structure ValidInput (E : Endpoint) (v : Knot) : Prop where
  hdr : Header E v
  first : E.tab0.low = 0
  mass : 0 ≤ v.b
  cap : 0 ≤ v.a
  floor : ∀ T ∈ E.tab0 :: E.tabs, AtFloor v T

def Metadata (p : Spec × Endpoint) : Prop :=
  Header p.2 (decodeM p.1) ∧ p.2.tab0.low = 0 ∧
    0 ≤ (decodeM p.1).b ∧ 0 ≤ (decodeM p.1).a

private def AllMeta : List (Spec × Endpoint) → Prop
  | [] => True
  | p::rest => Metadata p ∧ AllMeta rest

private theorem each_meta {r : List (Spec × Endpoint)} (h : AllMeta r) :
    ∀ p ∈ r, Metadata p := by
  induction r with
  | nil => simp
  | cons p r ih =>
    rw [AllMeta] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

private theorem meta00 : Metadata (spec00, data00) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((49900000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec00]
  · norm_num [decodeM,spec00]
  · norm_num [decodeM,spec00]

private theorem meta01 : Metadata (spec01, data01) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((86712000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec01]
  · norm_num [decodeM,spec01]
  · norm_num [decodeM,spec01]

private theorem meta02 : Metadata (spec02, data02) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((76938480:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec02]
  · norm_num [decodeM,spec02]
  · norm_num [decodeM,spec02]

private theorem meta03 : Metadata (spec03, data03) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((76671200:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec03]
  · norm_num [decodeM,spec03]
  · norm_num [decodeM,spec03]

private theorem meta04 : Metadata (spec04, data04) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((75845600:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec04]
  · norm_num [decodeM,spec04]
  · norm_num [decodeM,spec04]

private theorem meta05 : Metadata (spec05, data05) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((75415416:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec05]
  · norm_num [decodeM,spec05]
  · norm_num [decodeM,spec05]

private theorem meta06 : Metadata (spec06, data06) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((75212112:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec06]
  · norm_num [decodeM,spec06]
  · norm_num [decodeM,spec06]

private theorem meta07 : Metadata (spec07, data07) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((75448568:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec07]
  · norm_num [decodeM,spec07]
  · norm_num [decodeM,spec07]

private theorem meta08 : Metadata (spec08, data08) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((73027496:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec08]
  · norm_num [decodeM,spec08]
  · norm_num [decodeM,spec08]

private theorem meta09 : Metadata (spec09, data09) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((71646000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec09]
  · norm_num [decodeM,spec09]
  · norm_num [decodeM,spec09]

private theorem meta10 : Metadata (spec10, data10) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((70098000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec10]
  · norm_num [decodeM,spec10]
  · norm_num [decodeM,spec10]

private theorem meta11 : Metadata (spec11, data11) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((69154040:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec11]
  · norm_num [decodeM,spec11]
  · norm_num [decodeM,spec11]

private theorem meta12 : Metadata (spec12, data12) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((67826630:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec12]
  · norm_num [decodeM,spec12]
  · norm_num [decodeM,spec12]

private theorem meta13 : Metadata (spec13, data13) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((67182050:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec13]
  · norm_num [decodeM,spec13]
  · norm_num [decodeM,spec13]

private theorem meta14 : Metadata (spec14, data14) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((62254000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec14]
  · norm_num [decodeM,spec14]
  · norm_num [decodeM,spec14]

private theorem meta15 : Metadata (spec15, data15) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((63980000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec15]
  · norm_num [decodeM,spec15]
  · norm_num [decodeM,spec15]

private theorem meta16 : Metadata (spec16, data16) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((59010000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec16]
  · norm_num [decodeM,spec16]
  · norm_num [decodeM,spec16]

private theorem meta17 : Metadata (spec17, data17) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((56275000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec17]
  · norm_num [decodeM,spec17]
  · norm_num [decodeM,spec17]

private theorem meta18 : Metadata (spec18, data18) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((59540000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec18]
  · norm_num [decodeM,spec18]
  · norm_num [decodeM,spec18]

private theorem meta19 : Metadata (spec19, data19) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((51748000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec19]
  · norm_num [decodeM,spec19]
  · norm_num [decodeM,spec19]

private theorem meta20 : Metadata (spec20, data20) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((53865000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec20]
  · norm_num [decodeM,spec20]
  · norm_num [decodeM,spec20]

private theorem meta21 : Metadata (spec21, data21) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((48950000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decodeM,spec21]
  · norm_num [decodeM,spec21]
  · norm_num [decodeM,spec21]

private theorem metadata : AllMeta inputs := ⟨meta00,meta01,meta02,meta03,meta04,meta05,meta06,meta07,meta08,meta09,meta10,meta11,meta12,meta13,meta14,meta15,meta16,meta17,meta18,meta19,meta20,meta21,trivial⟩

theorem valid {p : Spec × Endpoint} (hp : p ∈ inputs) : ValidInput p.2 (decodeM p.1) := by
  obtain ⟨h,f,b,a⟩ := each_meta metadata p hp
  exact ⟨h,f,b,a,floors p hp⟩
#print axioms valid
end Reservations.Exterior.CertKernel.Mixed
