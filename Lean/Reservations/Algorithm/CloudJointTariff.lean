import CloudJointReceiptTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Repair quotes from the original cost vector

Use the same vector as the quotient shop. The reservation test
chooses the cheaper label at the original cost. The analytic
upper bound may independently charge either clipped price. -/
namespace Reservations.Paper.Cable.Receipt
open MetricTSP SmallCut TSPGap Finset Market Flex ChoicesAt Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 880000
set_option maxRecDepth 8600

def tariff (v : Vectors) : Quotes :=
  (pairs (List.range v.1) (List.range v.1)).map (quoteAt v)

section
attribute [local irreducible] encNat encRat encUnary encPair encList
theorem tariff_poly : ComputableInPolyTime tariff fullCode quotesCode := by
  have p := (fst encUnary encUnary).prod (snd encUnary encUnary)
  have side := mapWith p (snd (encList encUnary) encUnary) (fst (encList encUnary) encUnary)
  have all := ComputableInPolyTime.range.comp (fst encUnary (encPair ratListEnc ratListEnc))
  exact mapWith quoteAt_poly id' (flatMapWith side all all)
end

variable {n : ℕ} {cs xs : List ℚ} {u : Index} {e : Label n} {qs : Quotes} {d : Vec n}

theorem head_mem {α : Type} {l : List α} (a : α) (x : α) (h : x ∈ l) : l.getD 0 a ∈ l := by
  cases l with
  | nil => simp at h
  | cons => simp [List.getD_eq_getElem?_getD]

theorem quote_value (name : Names e u) :
    price (tariff (n,cs,xs)) u = vector n cs e := by
  obtain ⟨a,b,rfl,rfl⟩ := name
  let v : Vectors := (n,cs,xs)
  let i := (a.val,b.val)
  have h : i ∈ pairs (List.range n) (List.range n) := by
    simp [pairs,i,a.isLt,b.isLt]
  have hit : quoteAt v i ∈ (tariff v).filter fun q => equal i q.2 := by
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem h,by simp [quoteAt,equal]⟩
  obtain ⟨m,hi⟩ := List.mem_filter.mp (head_mem (0,(0,0)) (quoteAt v i) hit)
  unfold price
  obtain ⟨j,_,eq⟩ := List.mem_map.mp m
  rw [←eq] at hi ⊢
  change equal i j = true at hi
  rw [equal,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hi
  rcases hi with e|e
  · rw [←e]
    rfl
  have swap : j = i.swap := by rw [e];rfl
  rw [swap]
  exact edgeEntry_comm ..

theorem from_vectors (ok : edgeVec n cs = d) : Tariff d (tariff (n,cs,xs)) := by
  refine ⟨fun e f u v hu hv => ?_⟩
  rw [quote_value hu,quote_value hv,←ok,←vector_cast,←vector_cast]
  exact Rat.cast_le.symm

end Reservations.Paper.Cable.Receipt
#print axioms Reservations.Paper.Cable.Receipt.tariff_poly
#print axioms Reservations.Paper.Cable.Receipt.from_vectors
