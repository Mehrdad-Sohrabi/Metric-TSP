import CloudJointBands
import CloudJointResult
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Building a reconstructed kit from band and ordinary records

A sheet contains the original forest, the current ticket lists,
the ordinary slot and extra attachments for each ordinary row, and
the three candidate fixed links at every connector. -/
namespace Reservations.Paper.Cable
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 570000
set_option maxRecDepth 8500

abbrev OutputRow := PairRow × Rows
abbrev Sheet := Rows × List Band × List OutputRow × Entries

def keepBase (base killed : Rows) := base.filter fun e => !(killed.contains e)
def startEdges (D : Sheet) := keepBase D.1 (collect D.2.1) ++ D.2.2.1.flatMap Prod.snd
def unpack (D : Sheet) : Routine := ((startEdges D,D.2.2.1.map Prod.fst),D.2.2.2)
def runBatch {α : Type} (count : α → ℕ) (data : α × History → Sheet) :=
  result count (unpack ∘ data)

variable {n k : ℕ} {L M : Rows} {G : Edges n} {Q F : Labels n}

theorem Copies.subtract (base : Copies G L) (removed : Records Q M) :
    Copies (G.filter fun e => e ∉ Q) (keepBase L M) := by
  induction base with
  | nil => simp [keepBase]; exact .nil
  | @cons G L u v _ ih =>
    unfold keepBase at ih ⊢
    by_cases hit : s(u,v) ∈ Q
    · have mem := (removed u v).mpr hit
      simpa [Multiset.filter_cons,List.filter_cons,mem,hit] using ih
    have miss := mt (removed u v).mp hit
    simpa [Multiset.filter_cons,List.filter_cons,miss,hit] using Copies.cons u v ih

theorem remove_spec (base : Copies F.val L) (removed : Records Q M) :
    Copies (F \ Q).val (keepBase L M) := by
  have eq : F \ Q = F.filter fun e => e ∉ Q := by ext e; simp
  rw [eq,filter_val]
  exact base.subtract removed

theorem descending_eq (k : ℕ) (t : ℕ) (lt : t ≤ k) :
    (descending k t : Multiset (Fin k)) = (suffixSet k t).val := by
  induction t with
  | zero =>
    have h : suffixSet k 0 = ∅ := by ext; simp [suffixSet]
    rw [h,descending,empty_val];rfl
  | succ t ih =>
    have small : t < k := lt
    let i : Fin k := ⟨k-(t+1),by omega⟩
    have step : suffixSet k (t+1) = insert i (suffixSet k t) := by
      ext j
      simp only [suffixSet,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
      omega
    have miss : i ∉ suffixSet k t := by
      simp only [suffixSet,mem_filter,mem_univ,true_and,i]
      omega
    rw [descending,dite_eq_left small,step,insert_val_of_notMem miss]
    change (descending k t : Multiset (Fin k)) + {i} = _
    rw [ih small.le,add_comm,Multiset.singleton_add]

theorem flat_rows (idx : List (Fin k)) (parts : Fin k → OutputRow) (edges : Fin k → Edges n)
    (good : ∀ i, Copies (edges i) (parts i).2) :
    Copies (((idx : Multiset (Fin k)).map edges).sum) ((idx.map parts).flatMap Prod.snd) := by
  induction idx with
  | nil => exact .nil
  | cons i l ih =>
    change Copies (((i ::ₘ (l : Multiset (Fin k))).map edges).sum) _
    rw [Multiset.map_cons,Multiset.sum_cons,List.map_cons,List.flatMap_cons]
    exact (good i).append ih

theorem extra_rows (parts : Fin k → OutputRow) (edges : Fin k → Edges n)
    (good : ∀ i, Copies (edges i) (parts i).2) :
    Copies (∑ i, edges i) (((descending k k).map parts).flatMap Prod.snd) := by
  have all : suffixSet k k = univ := by ext i; simp [suffixSet]
  have result := flat_rows (descending k k) parts edges good
  rw [descending_eq k k le_rfl,all] at result
  exact result

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.remove_spec
#print axioms Reservations.Paper.Cable.extra_rows
