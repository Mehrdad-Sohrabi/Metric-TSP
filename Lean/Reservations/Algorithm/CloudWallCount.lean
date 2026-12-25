import CloudWallChosen
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Counting each physical contact once, including when the graph is empty. -/
noncomputable section
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500

variable {α β M : Type} [AddCommMonoid M] {P : α → β → Prop} {K : List α} {D : Finset β}

structure Matches (K : List α) (D : Finset β) (P : α → β → Prop) : Prop where
  sound : ∀ a ∈ K, ∃ b ∈ D, P a b
  complete : ∀ b ∈ D, ∃ a ∈ K, P a b
  functional : ∀ a ∈ K, ∀ b ∈ D, ∀ c ∈ D, P a b → P a c → b = c
  injective : ∀ a ∈ K, ∀ b ∈ K, ∀ y ∈ D, P a y → P b y → a = b
  nodup : K.Nodup

theorem Matches.sum (pr : Matches K D P) {f : α → M} {g : β → M}
    (eq : ∀ a ∈ K, ∀ b ∈ D, P a b → f a = g b) :
    (∑ a ∈ K.toFinset, f a) = ∑ b ∈ D, g b := by
  have r (a) (ha : a ∈ K.toFinset) := pr.sound a (List.mem_toFinset.mp ha)
  refine sum_bij (fun a ha => (r a ha).choose) (fun a ha => (r a ha).choose_spec.1) ?_ ?_ ?_
  · intro a ha b hb h
    have e := (r a ha).choose_spec
    rw [h] at e
    exact pr.injective a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) _ e.1
      e.2 (r b hb).choose_spec.2
  · intro b hb
    obtain ⟨a,ha,v⟩ := pr.complete b hb
    have k := List.mem_toFinset.mpr ha
    exact ⟨a,k,pr.functional a ha _ (r a k).choose_spec.1 b hb (r a k).choose_spec.2 v⟩
  exact fun a ha => eq a (List.mem_toFinset.mp ha) _ (r a ha).choose_spec.1 (r a ha).choose_spec.2

theorem Matches.select (pr : Matches K D P) (test : α → Bool) (Q : β → Prop)
    [DecidablePred Q] (ok : ∀ a ∈ K, ∀ b ∈ D, P a b → (test a = true ↔ Q b)) :
    Matches (K.filter test) (D.filter Q) P := by
  refine ⟨?_,?_,?_,?_,pr.nodup.filter _⟩
  · intro a h
    obtain ⟨ha,sel⟩ := List.mem_filter.mp h
    obtain ⟨b,hb,w⟩ := pr.sound a ha
    exact ⟨b,mem_filter.mpr ⟨hb,(ok a ha b hb w).mp sel⟩,w⟩
  · intro b h
    obtain ⟨hb,v⟩ := mem_filter.mp h
    obtain ⟨a,ha,w⟩ := pr.complete b hb
    exact ⟨a,List.mem_filter.mpr ⟨ha,(ok a ha b hb w).mpr v⟩,w⟩
  · exact fun a h b m c n => pr.functional a (List.mem_filter.mp h).1 b
      (mem_filter.mp m).1 c (mem_filter.mp n).1
  exact fun a h b m c n => pr.injective a (List.mem_filter.mp h).1 b
    (List.mem_filter.mp m).1 c (mem_filter.mp n).1

variable {n : ℕ}

theorem matched_copies {f : α → Rows} {g : α → Edges n} (nd : K.Nodup)
    (ok : ∀ a ∈ K, Copies (g a) (f a)) :
    Copies (∑ a ∈ K.toFinset, g a) (K.flatMap f) := by
  induction K with
  | nil => simpa using (Copies.nil (n:=n))
  | cons a K ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using ne),List.flatMap_cons]
    exact (ok a List.mem_cons_self).append (ih nd (fun b hb => ok b (List.mem_cons_of_mem a hb)))

theorem Matches.copies (pr : Matches K D P) {f : α → Rows} {g : β → Edges n}
    (ok : ∀ a ∈ K, ∀ b ∈ D, P a b → Copies (g b) (f a)) :
    Copies (∑ b ∈ D, g b) (K.flatMap f) := by
  let z (a : α) := if h : a ∈ K then g (pr.sound a h).choose else 0
  have eq : (∑ a ∈ K.toFinset, z a) = ∑ b ∈ D, g b := by
    refine pr.sum ?_
    intro a ha b hb w
    simp only [z,dif_pos ha]
    rw [pr.functional a ha _ (pr.sound a ha).choose_spec.1 b hb
      (pr.sound a ha).choose_spec.2 w]
  rw [←eq]
  refine matched_copies pr.nodup ?_
  intro a ha
  simp only [z,dif_pos ha]
  exact ok a ha _ (pr.sound a ha).choose_spec.1 (pr.sound a ha).choose_spec.2
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Matches.copies
