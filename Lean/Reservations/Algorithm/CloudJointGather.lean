import CloudJointProbeSearch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Constructing both path forests from contact lists

Scan the top forest and keep just those edges which separate two
specified contact vertices in one tree. A second connectivity test
uses the whole tree after deleting the candidate edge. -/
namespace Reservations.Paper.Cable.PathBoard
open Flex TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
set_option maxHeartbeats 540000
set_option maxRecDepth 8200

abbrev PathJob := ℕ × Rows × Rows × City

def blocked (n : ℕ) (tree : Rows) (e : Index) (u : ℕ) : City :=
  search n (tree.filter (fun f => !(decide (f = e) || decide (f = e.swap)))) u

def reachesOther (t : PathJob) (e : Index) (u : ℕ) : Bool :=
  let top := search t.1 t.2.2.1 u
  let reduced := blocked t.1 t.2.1 e u
  !((List.range t.1).filter fun v =>
    t.2.2.2.contains v && top.contains v && !(reduced.contains v)).isEmpty

def separates (t : PathJob) (e : Index) : Bool :=
  !((List.range t.1).filter fun u =>
    t.2.2.2.contains u && reachesOther t e u).isEmpty

def paths (t : PathJob) : Rows := t.2.2.1.filter (separates t)

variable {n : ℕ} {T G : Labels n} {tree : Rows} {t : PathJob}

theorem blocked_spec (wf : T ⊆ TSPGap.edgeFinset n) (rep : Records T tree)
    (a b u v : Fin n) :
    (blocked n tree (a.val,b.val) u.val).contains v.val = true ↔
      (edgeGraph (T.erase s(a,b))).Reachable u v := by
  apply search_spec (F:=T.erase s(a,b)) ((Finset.erase_subset _ _).trans wf)
  intro i j
  simp only [List.mem_filter,rep i j,Bool.not_eq_true',←Bool.not_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Prod.swap_prod_mk,Prod.mk.injEq,mem_erase,ne_eq,Sym2.eq_iff,Fin.ext_iff]
  tauto

theorem paths_spec (ht : T ⊆ TSPGap.edgeFinset n) (hg : G ⊆ TSPGap.edgeFinset n)
    (size : t.1 = n) (tr : Records T t.2.1) (sub : Records G t.2.2.1)
    {C : Finset (Finset (Fin n))}
    (contact : ∀ u : Fin n, u.val ∈ t.2.2.2 ↔ ∃ K ∈ C, u ∈ K) :
    Records (G.filter fun e => ∃ K ∈ C, ∃ M ∈ C, ∃ u ∈ K, ∃ v ∈ M,
      (edgeGraph G).Reachable u v ∧ ¬(edgeGraph (T.erase e)).Reachable u v)
      (paths t) := by
  intro a b
  have hit (u : Fin n) : reachesOther t (a.val,b.val) u.val = true ↔
      ∃ v : Fin n, (∃ M ∈ C, v ∈ M) ∧ (edgeGraph G).Reachable u v ∧
        ¬(edgeGraph (T.erase s(a,b))).Reachable u v := by
    simp only [reachesOther,size,any_vertex]
    simp only [Bool.and_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,List.contains_iff_mem,contact]
    apply exists_congr
    intro v
    have on := search_spec hg sub u v
    have off := blocked_spec ht tr a b u v
    rw [List.contains_iff_mem] at on off
    rw [on,off,and_assoc]
  rw [paths,List.mem_filter,sub,mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [separates,size,any_vertex,Bool.and_eq_true,List.contains_iff_mem,contact,hit]
  constructor
  · rintro ⟨u,⟨K,hK,hu⟩,v,⟨M,hM,hv⟩,e⟩
    exact ⟨K,hK,M,hM,u,hu,v,hv,e⟩
  rintro ⟨K,hK,M,hM,u,hu,v,hv,e⟩
  exact ⟨u,⟨K,hK,hu⟩,v,⟨M,hM,hv⟩,e⟩

end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.paths_spec
