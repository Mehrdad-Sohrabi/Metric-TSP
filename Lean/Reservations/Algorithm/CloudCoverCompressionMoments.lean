import CloudCoverCompressionPivot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every printed observation and the total mass acquire the
same strictly positive factor in one elimination. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

noncomputable section

def tally (L : Table) (t : List Bool → Bool) :=
  (L.map fun x => if t x.2 then (x.1.2:ℝ) else 0).sum

def preserved (L R : Table) (n : ℕ) :=
  ∃ a : ℝ, 0 < a ∧ tally R (fun _ => true) = a * tally L (fun _ => true) ∧
    ∀ k < n, tally R (fun v => v.getD k false) = a * tally L (fun v => v.getD k false)

theorem preserved_refl (L : Table) (n : ℕ) : preserved L L n :=
  ⟨1,one_pos,(one_mul _).symm,fun _ _ => (one_mul _).symm⟩

theorem preserved.trans {L R S : Table} {n : ℕ}
    (h : preserved L R n) (k : preserved R S n) : preserved L S n := by
  obtain ⟨a,ha,he,ht⟩ := h
  obtain ⟨b,hb,hf,hu⟩ := k
  exact ⟨b*a,mul_pos hb ha,by rw [hf,he,mul_assoc],fun i hi => by rw [hu i hi,ht i hi,mul_assoc]⟩

theorem tally_filter (L : Table) (t : List Bool → Bool) :
    tally (L.filter fun x => !(x.1.2 == 0)) t = tally L t := by
  unfold tally
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : x.1.2 = 0
    · simp [List.filter_cons,h,ih]
    simp [List.filter_cons,h,ih]

theorem enumerated (q : Pivot) : (List.range q.1.length).map (cell q) = q.1 := by
  apply List.ext_getElem
  · simp
  intro i ha hb
  simp [cell,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb]

theorem scaled {x y z : ℕ → ℝ} {a b : ℝ} (L : List ℕ)
    (h : ∀ i ∈ L, x i = a*y i-b*z i) :
    (L.map x).sum = a*(L.map y).sum-b*(L.map z).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
    ring

theorem Proper.preserved_sum {q : Pivot} (h : Proper q) (t : List Bool → Bool)
    (ht : ((List.range q.1.length).map fun i =>
      if t (cell q i).2 then diffAt q.2 i else 0).sum = 0) :
    tally (reduce q) t = diffAt q.2 (best q) * tally q.1 t := by
  have l : tally q.1 t =
      ((List.range q.1.length).map fun i => if t (cell q i).2 then (wt q i:ℝ) else 0).sum := by
    have e := congrArg (fun L => tally L t) (enumerated q)
    simpa only [tally,List.map_map,Function.comp_def,wt] using e.symm
  rw [reduce,tally_filter,l]
  unfold tally
  simp only [List.map_map,Function.comp_def]
  let d := fun i => if t (cell q i).2 then diffAt q.2 i else 0
  have hz : ((List.range q.1.length).map d).sum = 0 := ht
  have e := scaled (x:=fun i => if t (cell q i).2 then (revised q (best q) i:ℝ) else 0)
    (y:=fun i => if t (cell q i).2 then (wt q i:ℝ) else 0)
    (z:=d) (a:=diffAt q.2 (best q)) (b:=(wt q (best q):ℝ)) (List.range q.1.length)
    (fun i hi => by cases ht' : t (cell q i).2 <;> simp [d,ht',h.revised_eq i (List.mem_range.mp hi)])
  rw [hz,mul_zero,sub_zero] at e
  exact e

theorem drop_one {d : Direction} (hd : DirectionExact d) {n : ℕ} {L : Table}
    (hv : valid n L = true) (hs : n+1 < L.length) :
    (step d n L).length < L.length ∧ preserved L (step d n L) n := by
  let v := L.map Prod.snd
  have ok : ∀ t ∈ v, t.length = n := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact (valid_iff _ _).mp hv a ha
  obtain ⟨_,ex,tot,obs⟩ := hd.valid n v (by simpa [v]) ok
  have hl : v.length = L.length := List.length_map _
  rw [hl] at ex tot obs
  let q : Pivot := (L,d n v)
  have good : Proper q := proper q ex
  rw [step,ite_eq_left hv,ite_eq_left hs]
  refine ⟨good.shrink,_,good.positive,good.preserved_sum _ ?_,?_⟩
  · simpa only [ite_true] using tot
  intro k hk
  apply good.preserved_sum
  refine Eq.trans ?_ (obs k hk)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hb : i < L.length := List.mem_range.mp hi
  have he : (cell q i).2 = v.getD i [] := by
    change (L.getD i default).2 = (L.map Prod.snd).getD i []
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hb,
      Option.map_some,Option.getD_some]
  rw [he]

end
end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.drop_one
