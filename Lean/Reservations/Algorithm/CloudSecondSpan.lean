import CloudSecondDivision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Correctness of the downward pass for all sums of rows in the matrix. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

open scoped Classical

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {S : Finset I} {a : A} {L : Rows} {k : ℕ} {P : Bits}

theorem divides_aux (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hs : Separated D S) (hl : ∀ q, q ∈ L ↔ ∃ i ∈ S, q = query D i)
    (ha : D.Below D.n a) (k : ℕ) :
    ((List.range k).reverse.foldl (divideStep (D.n+m,L)) (queryAt D D.n a)).isEmpty = true ↔
      a ∈ pins D.raw (cut D S k) := by
  induction k generalizing a with
  | zero => exact (query_zero hc ha).trans (cut_zero hc).symm
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    cases hz : L.filter (leading k) with
    | nil =>
      have he : ¬ ∃ i ∈ S, D.Top k (D.raw i) := by
        rintro ⟨i,hi,t⟩
        have h : query D i ∈ L.filter (leading k) := List.mem_filter.mpr
          ⟨(hl _).mpr ⟨i,hi,rfl⟩,(query_leading (hb _) _).mpr t⟩
        rw [hz] at h
        exact List.not_mem_nil h
      have zero : queryAt D D.n (0:A) = [] := by simp [queryAt]
      have eq : xorBits (D.n+m) (queryAt D D.n a) [] = queryAt D D.n a := by
        simpa only [zero,add_zero] using (query_sum (m:=m) ha
          (show D.Below D.n (0:A) from fun _ _ => map_zero _))
      simp only [divideStep,hz,List.headD_nil,eq,ite_self,cut_skip he]
      exact ih ha
    | cons q R =>
      have h : q ∈ L.filter (leading k) := by rw [hz]; exact List.mem_cons_self
      obtain ⟨hq,hq'⟩ := List.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := (hl _).mp hq
      have ht := (query_leading (hb i) k).mp hq'
      rw [cut_pivot hs hi ht]
      simp only [divideStep,hz,List.headD_cons,query_contains ha,query,query_sum ha (hb i)]
      split
      · exact ih (below_sum ha (hb i))
      exact ih ha

theorem Reads.lanes_iff (h : Reads p D e B edge w r row own)
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (q : Bits) :
    q ∈ lanes p P ↔ ∃ i ∈ S, q = query D i := by
  simp only [lanes,List.mem_map,List.mem_filter,h.rows.mem_iff,List.mem_map,
    mem_toList,mem_univ,true_and,List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨⟨i,rfl⟩,hi⟩,rfl⟩
    exact ⟨i,(hq i).mp hi,h.form i⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨⟨i,rfl⟩,(hq i).mpr hi⟩,h.form i⟩

theorem Reads.divides_iff (h : Reads p D e B edge w r row own)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (hs : Separated D S) (ha : D.Below D.n a) :
    divides p.1.1 (lanes p P) (queryAt D D.n a) = true ↔ a ∈ pins D.raw S := by
  have e : cut D S (D.n+m) = S := filter_true_of_mem fun i _ k hk => hb i k (by omega)
  rw [divides,h.width,divides_aux hc hb hs (h.lanes_iff hq) ha,e]

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.divides_iff
