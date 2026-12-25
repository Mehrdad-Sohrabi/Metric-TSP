import Reservations.CertPrice
import Reservations.CertData00
import Reservations.CertData01
import Reservations.CertData02
import Reservations.CertData03
import Reservations.CertData04
import Reservations.CertData05
import Reservations.CertData06
import Reservations.CertData07
import Reservations.CertData08
import Reservations.CertData09
import Reservations.CertData10
import Reservations.CertData11
import Reservations.CertData12
import Reservations.CertData13
import Reservations.CertData14
import Reservations.CertData15
import Reservations.CertData16
import Reservations.CertData17
import Reservations.CertData18
import Reservations.CertData19
import Reservations.CertData20

/-!
# Metadata for the frozen nonmixed calculation

Each numerical endpoint is paired with the corresponding specification
in the exact order of the checker. The price intercept and slope, margins,
two cutoffs and initial floor are verified independently of the charge
entries and the results of the Boolean checks.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open PanelChart
set_option maxHeartbeats 700000
set_option maxRecDepth 5500

def frozen : List (Spec × Endpoint) := [
  (⟨1, 1, 0, 1, 0, 1, 1, 1, 53, 100, false⟩, data00),
  (⟨11, 40, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩, data01),
  (⟨2, 5, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩, data02),
  (⟨1, 5, 1, 10, 3, 50, 2, 5, 53, 100, true⟩, data03),
  (⟨17, 50, 17, 100, 17, 200, 2, 5, 53, 100, true⟩, data04),
  (⟨11, 40, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩, data05),
  (⟨3, 10, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩, data06),
  (⟨3, 10, 9, 50, 21, 200, 2, 5, 53, 100, false⟩, data07),
  (⟨33, 100, 9, 50, 21, 200, 2, 5, 53, 100, false⟩, data08),
  (⟨33, 100, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩, data09),
  (⟨71, 200, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩, data10),
  (⟨71, 200, 1, 5, 31, 250, 2, 5, 53, 100, false⟩, data11),
  (⟨2, 5, 1, 5, 31, 250, 2, 5, 53, 100, false⟩, data12),
  (⟨2, 5, 1, 5, 389, 4000, 1, 2, 53, 100, false⟩, data13),
  (⟨1, 2, 1, 5, 23, 250, 1, 2, 53, 100, false⟩, data14),
  (⟨1, 2, 1, 5, 23, 250, 3, 5, 53, 100, false⟩, data15),
  (⟨3, 5, 1, 5, 159, 2000, 3, 5, 53, 100, false⟩, data16),
  (⟨3, 5, 1, 5, 159, 2000, 1, 1, 53, 100, false⟩, data17),
  (⟨9, 10, 1, 5, 79, 2000, 1, 1, 53, 100, false⟩, data18),
  (⟨9, 10, 1, 8, 9, 200, 1, 1, 53, 100, false⟩, data19),
  (⟨1, 1, 1, 8, 7, 200, 1, 1, 53, 100, false⟩, data20)]

theorem frozen_order : frozen.map Prod.fst = specs := rfl

def Metadata (p : Spec × Endpoint) : Prop :=
  Header p.2 (decode p.1) ∧ p.2.tab0.low = 0 ∧
    0 ≤ (decode p.1).b ∧ 0 ≤ (decode p.1).a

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

private theorem meta00 : Metadata (⟨1, 1, 0, 1, 0, 1, 1, 1, 53, 100, false⟩, data00) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((47000000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((160000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta01 : Metadata (⟨11, 40, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩, data01) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((86002500:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((44000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta02 : Metadata (⟨2, 5, 0, 1, 0, 1, 2, 5, 509, 1000, false⟩, data02) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((79640000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((64000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta03 : Metadata (⟨1, 5, 1, 10, 3, 50, 2, 5, 53, 100, true⟩, data03) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((86460000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((28800:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta04 : Metadata (⟨17, 50, 17, 100, 17, 200, 2, 5, 53, 100, true⟩, data04) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((76543400:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((45152:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta05 : Metadata (⟨11, 40, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩, data05) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((81300725:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((36828:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta06 : Metadata (⟨3, 10, 163, 1000, 49, 500, 2, 5, 53, 100, false⟩, data06) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((80191700:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((40176:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta07 : Metadata (⟨3, 10, 9, 50, 21, 200, 2, 5, 53, 100, false⟩, data07) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((79462000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((39360:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta08 : Metadata (⟨33, 100, 9, 50, 21, 200, 2, 5, 53, 100, false⟩, data08) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((78158200:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((43296:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta09 : Metadata (⟨33, 100, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩, data09) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((78158000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((42240:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta10 : Metadata (⟨71, 200, 1, 5, 243, 2000, 2, 5, 53, 100, false⟩, data10) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((77098000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((45440:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta11 : Metadata (⟨71, 200, 1, 5, 31, 250, 2, 5, 53, 100, false⟩, data11) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((77348000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((45440:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta12 : Metadata (⟨2, 5, 1, 5, 31, 250, 2, 5, 53, 100, false⟩, data12) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((75440000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((51200:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta13 : Metadata (⟨2, 5, 1, 5, 389, 4000, 1, 2, 53, 100, false⟩, data13) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((72765000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((51200:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta14 : Metadata (⟨1, 2, 1, 5, 23, 250, 1, 2, 53, 100, false⟩, data14) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((68000000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((64000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta15 : Metadata (⟨1, 2, 1, 5, 23, 250, 3, 5, 53, 100, false⟩, data15) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((68000000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((64000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta16 : Metadata (⟨3, 5, 1, 5, 159, 2000, 3, 5, 53, 100, false⟩, data16) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((62510000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((76800:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta17 : Metadata (⟨3, 5, 1, 5, 159, 2000, 1, 1, 53, 100, false⟩, data17) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((62510000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((76800:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta18 : Metadata (⟨9, 10, 1, 5, 79, 2000, 1, 1, 53, 100, false⟩, data18) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((45790000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((115200:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta19 : Metadata (⟨9, 10, 1, 8, 9, 200, 1, 1, 53, 100, false⟩, data19) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((50262500:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((126000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

private theorem meta20 : Metadata (⟨1, 1, 1, 8, 7, 200, 1, 1, 53, 100, false⟩, data20) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_⟩
  · change 0 < 1
    decide
  · change ((44625000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [price,decode]
  · change ((140000:ℕ):ℝ)/(1:ℕ) = _
    norm_num [decode]
  · norm_num [decode]
  · norm_num [decode]

theorem frozen_metadata : ∀ p ∈ frozen, Metadata p := by
  apply each_meta
  exact ⟨meta00,meta01,meta02,meta03,meta04,meta05,meta06,meta07,meta08,meta09,meta10,
    meta11,meta12,meta13,meta14,meta15,meta16,meta17,meta18,meta19,meta20,trivial⟩

end Reservations.Exterior.CertKernel
