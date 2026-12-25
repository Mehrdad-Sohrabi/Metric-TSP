import CloudBlockOpeningTime
import CloudKeepEntriesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Insert a region by comparing the rational prices. Equal levels
can be processed in any order. -/
namespace Reservations.Paper.Basis
open Cable Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 8100

variable {α : Type} (price : α → ℚ)

def addJob (xs : List α) (a : α) :=
  (xs.filter fun b => decide (price a ≤ price b)) ++
    (a :: xs.filter fun b => !decide (price a ≤ price b))

def orderJobs (xs : List α) := xs.foldl (addJob price) []

theorem addJob_perm (xs : List α) (a : α) :
    (addJob price xs a).Perm (a::xs) := by
  let check := fun b => decide (price a ≤ price b)
  exact (List.perm_middle (a:=a) (l₁:=xs.filter check)
    (l₂:=xs.filter fun b => !check b)).trans ((List.filter_append_perm check xs).cons a)

theorem addJob_sorted {xs : List α} (a : α)
    (h : xs.Pairwise (fun i j => price j ≤ price i)) :
    (addJob price xs a).Pairwise (fun i j => price j ≤ price i) := by
  rw [addJob,List.pairwise_append,List.pairwise_cons]
  have low (j) (hj : j ∈ xs.filter fun b => !decide (price a ≤ price b)) : price j ≤ price a := by
    have v := (List.mem_filter.mp hj).2
    simp at v
    exact v.le
  refine ⟨h.filter _,⟨low,h.filter _⟩,?_⟩
  intro i hi j hj
  have high := of_decide_eq_true (List.mem_filter.mp hi).2
  rcases List.mem_cons.mp hj with rfl | h'
  · exact high
  exact (low j h').trans high

theorem orderJobs_spec (xs : List α) :
    (orderJobs price xs).Perm xs ∧
    (orderJobs price xs).Pairwise (fun i j => price j ≤ price i) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨.rfl,.nil⟩
  | append_singleton xs a ih =>
    have eq : orderJobs price (xs ++ [a]) = addJob price (orderJobs price xs) a := by
      simp [orderJobs]
    rw [eq]
    exact ⟨(addJob_perm _ _ _).trans ((ih.1.cons a).trans (by simpa using (List.perm_middle (a:=a) (l₁:=xs) (l₂:=[])).symm)),
      addJob_sorted _ _ ih.2⟩

variable {e : α ↪ List Bool}
section
attribute [local irreducible] encList encPair encRat

theorem addJob_time (hp : ComputableInPolyTime price e encRat) :
    ComputableInPolyTime (fun p : List α × α => addJob price p.1 p.2)
      (encPair (encList e) e) (encList e) := by
  have a := snd (encList e) e
  have xs := fst (encList e) e
  have check := rat_le' (hp.comp (fst e e)) (hp.comp (snd e e))
  have hi := filterWith check a xs
  have lo := filterWith (bool_not.comp check) a xs
  exact (listAppend e).comp (hi.prod ((cons e).comp (a.prod lo)))

theorem orderJobs_time (hp : ComputableInPolyTime price e encRat) :
    ComputableInPolyTime (orderJobs price) (encList e) (encList e) := by
  have step := (addJob_time price hp).comp ((fst (encPair encBool (encList e)) e).snd'.prod (snd _ _))
  refine foldlWith_of_bounded_growth (step:=fun (_ : Bool) => addJob price)
    (const false) id' (const ([] : List α)) step PolyBounded.self ?_
  intro xs state a ha
  have hb : 2*(e a).length+1 ≤ (encList e xs).length := by
    rw [length_encList]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)
  rw [length_encList,length_encList e state,((addJob_perm price state a).map _).sum_eq,
    List.map_cons,List.sum_cons]
  omega

end

noncomputable section
open Finset TSPGap Bands Classical

variable {n : ℕ} {c x : Vec n} {d : Bands c x}
    {I : List d.Region} {f : d.Region → α}

theorem orderJobs_real (nd : I.Nodup) (all : I.toFinset = univ)
    (rate : ∀ R, (price (f R):ℝ) = R.price) :
    ∃ J : List d.Region, J.Nodup ∧ J.toFinset = univ ∧
      J.Pairwise (fun R S => R.level ≤ S.level) ∧
      orderJobs price (I.map f) = J.reverse.map f := by
  obtain ⟨h,k⟩ := orderJobs_spec price (I.map f)
  have he : ∃ J : List d.Region, orderJobs price (I.map f) = J.map f ∧ J.Perm I := by
    change Relation.Comp (· = List.map f ·) List.Perm (orderJobs price (I.map f)) I
    rw [List.eq_map_comp_perm f]
    exact h
  obtain ⟨J,hj,hp⟩ := he
  rw [hj,List.pairwise_map] at k
  refine ⟨J.reverse,(by simpa using hp.nodup_iff.mpr nd),?_,?_,by rw [List.reverse_reverse,hj]⟩
  · rw [List.toFinset_reverse,←all]
    ext R
    simp only [List.mem_toFinset,hp.mem_iff]
  rw [List.pairwise_reverse]
  exact k.imp fun {i j} h => d.strict_price.le_iff_le.mp
    (show j.price ≤ i.price by rw [← rate i,← rate j]; exact_mod_cast h)

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.orderJobs_real
#print axioms Reservations.Paper.Basis.orderJobs_time
