import CloudFlexForkTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Removing pairs of identical previous labels

The compressed history contains each ordered pair at most once. For a
genuine history, every cut has the same parity before and after the scan.
-/
namespace Reservations.Paper.Basis.Parity
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 9200

def domain (n : ℕ) : Rows := (List.range n).product (List.range n)

def keep (es : Rows) (a : Index) : Bool :=
  !decide ((es.filter (· == a)).length % 2 = 0)

def normalize (n : ℕ) (es : Rows) : Rows := (domain n).filter (keep es)

variable {n : ℕ} {G : Edges n} {es : Rows}

theorem domain_nodup (n : ℕ) : (domain n).Nodup :=
  List.nodup_range.product List.nodup_range

theorem domain_valid (copy : Copies G es) : ∀ a ∈ es, a ∈ domain n := by
  induction copy with
  | nil => simp
  | cons u v _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact List.mem_product.mpr ⟨List.mem_range.mpr u.isLt,List.mem_range.mpr v.isLt⟩
    exact ih _ h

theorem total (p : Index → Bool) (he : ∀ a ∈ es, a ∈ domain n) :
    (es.filter p).length = ∑ a ∈ ((domain n).filter p).toFinset, es.count a := by
  rw [← List.sum_toFinset_count_eq_length]
  have sub : (es.filter p).toFinset ⊆ ((domain n).filter p).toFinset := by
    intro a ha
    obtain ⟨m,t⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he a m,t⟩)
  refine (sum_subset sub ?_).trans (sum_congr rfl ?_)
  · intro a _ h
    exact List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr h)
  intro a ha
  exact List.count_filter (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

theorem normalized_count (a : Index) (ha : a ∈ domain n) :
    (normalize n es).count a = es.count a % 2 := by
  have h : a ∈ normalize n es ↔ es.count a % 2 ≠ 0 := by
    simp only [normalize,List.mem_filter,ha,true_and,keep,Bool.not_eq_true',← Bool.not_eq_true,
      decide_eq_true_eq,List.count_eq_length_filter]
  by_cases hz : es.count a % 2 = 0
  · rw [hz]
    exact List.count_eq_zero_of_not_mem (fun m => h.mp m hz)
  rw [normalize,((domain_nodup n).filter _).count_of_mem (h.mpr hz)]
  omega

theorem parity_eq (copy : Copies G es) (p : Index → Bool) :
    ((normalize n es).filter p).length % 2 = (es.filter p).length % 2 := by
  have he : ∀ a ∈ normalize n es, a ∈ domain n :=
    fun _ h => (List.mem_filter.mp h).1
  rw [total p he,total p (domain_valid copy)]
  have lemma' (s : Finset Index) (sub : ∀ a ∈ s, a ∈ domain n) :
      (∑ a ∈ s, (normalize n es).count a) % 2 = (∑ a ∈ s, es.count a) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,normalized_count a (sub a (mem_insert_self ..))]
      have eq := ih (fun b hb => sub b (mem_insert_of_mem hb))
      omega
  exact lemma' _ (fun _ ha => (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)

theorem odd_eq (copy : Copies G es) (X : City) :
    Cable.odd X (normalize n es) = Cable.odd X es := by
  rw [Cable.odd,Cable.odd,parity_eq copy]

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary

theorem domain_poly : ComputableInPolyTime domain encUnary linksCode :=
  Receipt.pairs_poly.comp (binary_range.prod binary_range)

theorem keep_poly :
    ComputableInPolyTime (fun p : Rows × Index => keep p.1 p.2)
      (encPair linksCode indexCode) encBool := by
  have test := decide_eq' (snd indexCode indexCode) (fst indexCode indexCode)
  have c := filterWith test (snd linksCode indexCode) (fst linksCode indexCode)
  have count := (length_list indexCode).comp c
  have two : ComputableInPolyTime (fun _ : Rows × Index => 2)
      (encPair linksCode indexCode) encUnary := const 2
  exact bool_not.comp (decide_eq' (unary_mod' count two) (const 0))

theorem normalize_poly :
    ComputableInPolyTime (fun p : ℕ × Rows => normalize p.1 p.2)
      (encPair encUnary linksCode) linksCode :=
  filterWith keep_poly (snd encUnary linksCode) (domain_poly.comp (fst encUnary linksCode))

end
end Reservations.Paper.Basis.Parity
#print axioms Reservations.Paper.Basis.Parity.odd_eq
#print axioms Reservations.Paper.Basis.Parity.normalize_poly
