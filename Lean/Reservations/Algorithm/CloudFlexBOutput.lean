import CloudFlexBProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of the regional solver and its child-edge output -/

noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic Attach Flex Cable
open SmallCut Flex.Measure Laminar Bands
set_option maxHeartbeats 2500000
set_option maxRecDepth 9400

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {cs xs : List ℚ} {s : ℚ} {F : Cells}
    {P : List Location} {H : History} {σ : Equiv.Perm (Fin q.final.card)}

theorem Reading.lift (r : Reading q H σ) (T : Labels q.final.card) :
    ListsEdges R (q.liftEdges T) ((writeRows (encoded σ T)).map (arc H)) := by
  have take (u v : Fin q.final.card) (he : s(σ u,σ v) ∈ T) :
      Identifies n ((writeRows (encoded σ T)).map (arc H)) (q.U (σ u)) (q.U (σ v)) := by
    have hm := (write_spec (encoded σ T) u v).mpr ((encoded_edge σ T u v).mpr he)
    exact ⟨_,List.mem_map_of_mem hm,r.names u,r.names v⟩
  intro i j
  constructor
  · rintro ⟨p,hp,h₁,h₂⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h₃,h₄⟩ := rows_bounds he
    let u : Fin q.final.card := ⟨e.1,h₃⟩
    let v : Fin q.final.card := ⟨e.2,h₄⟩
    have hit := (encoded_edge σ T u v).mp ((write_spec (encoded σ T) u v).mp he)
    have left : q.reinsert (σ u) = i := R.childAt_inj
      ((q.reinsert_eq _).trans ((r.names u).symm.trans h₁))
    have right : q.reinsert (σ v) = j := R.childAt_inj
      ((q.reinsert_eq _).trans ((r.names v).symm.trans h₂))
    exact mem_image.mpr ⟨_,hit,by rw [Sym2.map_mk,left,right]⟩
  intro h
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨u,rfl⟩ := σ.surjective u
    obtain ⟨v,rfl⟩ := σ.surjective v
    rw [Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with ⟨hu,hv⟩|⟨hu,hv⟩
    · rw [← hu,← hv,q.reinsert_eq,q.reinsert_eq]
      exact take u v he
    rw [← hu,← hv,q.reinsert_eq,q.reinsert_eq]
    exact take v u (by rw [Sym2.eq_swap];exact he)

theorem solve_spec (hx : x ∈ subtourLP n) (h : Context R cs xs s)
    (hf : reads n F = q.final) (hp : StepsFor q P) :
    ∃ A : q.BlockTrees, Optimal q A ∧
      ListsEdges R (q.liftEdges A.all) (solve ((((n,cs,xs),s),F),P)) := by
  obtain ⟨σ,r⟩ := obtain_reading (cs:=cs) (xs:=xs) (s:=s) (P:=P) hf
  obtain ⟨rows,bd⟩ := r.rows h
  obtain ⟨T,fit,eq⟩ := packet_result (r.prices h) q.F_sub
    (filter_subset _ _) (filter_subset _ _) rows bd (r.pool h hf hp) (r.core h hf hp) r.size
  obtain ⟨A,all,ok⟩ := blocks q hx fit
  refine ⟨A,ok,?_⟩
  rw [all,solve,instanceFor,eq]
  exact r.lift T

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.solve_spec

