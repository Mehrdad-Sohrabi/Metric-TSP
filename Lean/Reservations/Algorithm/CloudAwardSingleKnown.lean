import CloudAwardSingleXYZ
import CloudSecondEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}


def prePass (C : Source D) (q : D.SinglePair j) : Price J A :=
  fun z => ind (D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c)

theorem Knows.prePass' (C : Source D) (q : D.SinglePair j) :
    Knows C (D.ht q.i) 700 (prePass C q) := by
  obtain ⟨U,hU,sU,mU⟩ := common_menu C q.k
  obtain ⟨V,hV,sV,mV⟩ := witness_menu C q.k
  obtain ⟨W,hW,sW,mW⟩ := opp_menu C q.k q.c
  let L := [D.mark q.k] ++ U ++ V ++ W
  have hL : ∀ v ∈ L, Short D widthLimit v := by
    intro v hv
    simp only [L,List.mem_append,List.mem_singleton] at hv
    rcases hv with (((rfl|h)|h)|h)
    · exact (Short.mark D q.k).mono (by decide)
    · exact (sU _ h).mono (by decide)
    · exact (sV _ h).mono (by decide)
    exact (sW _ h).mono (by decide)
  refine ⟨(.extra q.k q.c) :: L.map (beforeTest D q.i),by simp [L]; omega,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · trivial
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    unfold beforeTest
    split
    · exact ⟨hL _ hv,by assumption⟩
    trivial
  intro x y h
  have aux : TrialWords.includeExtra x.ω q.k q.c ↔ TrialWords.includeExtra y.ω q.k q.c := by
    have e := h (.extra q.k q.c) (by simp)
    rw [Bool.eq_iff_iff] at e
    simpa only [Source.read,decide_eq_true_eq] using e
  have hw : (C.δ.tests C.hh x.ω).wit q.k q.c = (C.δ.tests C.hh y.ω).wit q.k q.c := by
    simp only [Descending.tests]
    split
    · next hd =>
        cases hx : (D.doubled C.hh hd).some.supplement (D.forcedW (C.δ.red q.k q.c) q.k) with
        | none => simp only [Doubled.witnesses,hx]
        | some z =>
          cases z
          simp only [Doubled.witnesses,hx,aux]
    rfl
  have pre (v : A) (hv : v ∈ L) :
      v ∈ D.LR (C.rule x) x.x x.s (D.ht q.i) ↔ v ∈ D.LR (C.rule y) y.x y.s (D.ht q.i) :=
    before_iff (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩)))
  unfold prePass hgD
  rw [hw]
  apply congrArg ind
  apply propext
  refine and_congr (not_congr (pre _ (by simp [L])))
    (and_congr (forall_congr' fun S => forall_congr' fun hS => not_congr ?_)
      (and_congr (forall_congr' fun v => forall_congr' fun hv => not_congr ?_)
        (forall_congr' fun v => forall_congr' fun hv => forall_congr' fun _ => not_congr ?_)))
  · exact forall_congr' fun v => forall_congr' fun hv =>
      pre v (by simp [L,mU S hS v hv])
  · exact pre v (by simp [L,mV y.ω q.c v hv])
  · exact pre _ (by simp [L,mW v hv])

end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Knows.prePass'
