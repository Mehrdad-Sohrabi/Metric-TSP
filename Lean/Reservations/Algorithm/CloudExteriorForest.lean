import CloudExteriorIssue
import CloudJointTables
import Reservations.Panel
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The same greedy forest implementation used for cable exchanges
can preserve the original labels on each side of a repair. There is
only one priority set here, consisting of those original labels. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.Cable Paths.Graphic
open MetricTSP (edgePairs)
set_option maxHeartbeats 1050000
set_option maxRecDepth 7600
variable {n : ℕ} {D A E : Finset (Label n)} {O M : List Pair}

theorem ordered_filter {test : Pair → Bool}
    (render : Renders test D) (wf : D ⊆ TSPGap.edgeFinset n) :
    Ordered D.val ((edgePairs n).filter test) := by
  let z := (order n).filter (test ∘ code)
  have all : z.toFinset = D := by
    ext e
    simp only [z,List.mem_toFinset,List.mem_filter,Function.comp_apply,render e,in_order]
    exact and_iff_right_of_imp fun h => wf h
  have nd : z.Nodup := by
    have h : ((order n).map code).Nodup := (code_order n).symm ▸ MetricTSP.nodup_edgePairs _
    exact h.of_map.filter _
  refine ⟨z,?_,?_⟩
  · rw [←all,List.toFinset_val,List.dedup_eq_self.mpr nd]
  rw [←code_order,List.filter_map]

def twin (L : List Pair) := L ++ L.map Prod.swap

theorem twin_records (h : Marks A O) : Records A (twin O) := by
  intro u v
  rw [←h u v,twin,List.mem_append,List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨⟨i,j⟩,hij,e⟩
    change (j,i) = (u.val,v.val) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hij
  exact fun h => ⟨_,h,rfl⟩

theorem recorded {R : Rows} (r : Records A R) (e : Label n) :
    code e ∈ R ↔ e ∈ A := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u.val v.val with h|h
    · rw [code_mk,min_eq_left h,max_eq_right h,r u v]
    rw [code_mk,min_eq_right h,max_eq_left h,r v u,Sym2.eq_swap (a:=v) (b:=u)]

def patchJob (n : ℕ) (O M : List Pair) : Job :=
  (((List.range n).map (fun _ => ([] : Cell)), twin O ++ twin M),[canonical n (twin O)])

def patch (n : ℕ) (O M : List Pair) :=
  (edgePairs n).filter fun e => (Paper.Cable.select (patchJob n O M)).contains e && !(twin O).contains e

theorem patch_spec (wf : A ∪ E ⊆ TSPGap.edgeFinset n)
    (acyc : (edgeGraph A).IsAcyclic) (old : Marks A O) (extra : Marks E M) :
    ∃ T, Forest T (A ∪ E) ∧ A ⊆ T ∧ Ordered (T \ A).val (patch n O M) := by
  have h := select_spec (J:=patchJob n O M) (S:=[A]) wf write_spec (by simp)
    ((twin_records old).append (twin_records extra)) (by simp [patchJob])
    (by simp [patchJob,canonical_spec (twin_records old)])
  rw [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at h
  have sub : ∀ D ∈ ({A} : Finset _), D ⊆ A ∪ E := by
    intro D hD
    rw [mem_singleton.mp hD]
    exact subset_union_left
  have chain : comparable ({A} : Finset _) := by
    intro D hD R hR
    rw [mem_singleton.mp hD,mem_singleton.mp hR]
    exact Or.inl Subset.rfl
  obtain ⟨f,span⟩ := Scan.basis wf sub chain
  refine ⟨_,f,f.contains wf subset_union_left (span _ (mem_singleton_self _)) acyc,?_⟩
  refine ordered_filter ?_ (sdiff_subset.trans (f.sub.trans wf))
  intro e
  simp only [Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,
    recorded h,recorded (twin_records old),mem_sdiff]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.patch_spec
