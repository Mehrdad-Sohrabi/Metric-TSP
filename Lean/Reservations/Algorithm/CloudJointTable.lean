import CloudJointLookup
import CloudJointInstructions
import CloudJointMarkerAnswer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Selecting the repair instructions

Each connector is represented by three possible tests and each
ordinary removal by two. We read the parity choices and compare
the retained edge with the first candidate in either orientation.
The comparison works even if another row retained the same edge. -/
namespace Reservations.Paper.Cable.ChoicesAt
open Flex

abbrev Special := ℕ × Source × Source × Source
abbrev Normal := ℕ × Index × Source × Source
abbrev Menu := List Special × List Normal

def special (s : History) (t : Special) : Source :=
  let a := s.reverse.getD t.1 (false,false)
  if a.1 then t.2.2.1 else if a.2 then t.2.2.2 else t.2.1

def equal (u v : Index) := decide (u = v) || decide (u = v.swap)

def normal (es : Rows) (t : Normal) : Source :=
  if equal (es.getD t.1 (0,0)) t.2.1 then t.2.2.1 else t.2.2.2

def select (b : Menu) (ans : History × Rows) :=
  b.1.map (special ans.1) ++ b.2.map (normal ans.2)

noncomputable section
open Finset TSPGap RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 780000
set_option maxRecDepth 8200
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  {pos rk : (Fin k → Action) → Fin k → ℕ}
  {b : MarkerPass.Program} {s : History} {menu : Menu} {d : Vec n}

def Good (e : Label n) (U : Finset (Fin n)) (S : Finset (Label n)) (x : Source) :=
  Names e x.1 ∧ Side U x.2.1 ∧ Marks S x.2.2

def point (t : Special) : Action → Source
  | .on => t.2.1
  | .offLeft => t.2.2.1
  | .offRight => t.2.2.2

def cheaper (d : Vec n) (e f : Label n) := if d e ≤ d f then e else f

structure Static (D : SiteData P m k) (d : Vec n) (menu : Menu) : Prop where
  sites : ∃ t, menu.1 = (List.finRange k).map t ∧
    ∀ i, (t i).1 = i.val ∧ ∀ a, Good (D.reserved i a) (D.tested i a) (D.S i a) (point (t i) a)
  ordinary : ∃ r, menu.2 = (List.finRange m).map r ∧
    ∀ j, (r j).1 = j.val ∧ Names (P.a (D.ord j)) (r j).2.1 ∧
      Good (cheaper d (P.b (D.ord j)) (P.alt (D.ord j))) (P.U (D.ord j)) (P.S (D.ord j)) (r j).2.2.1 ∧
      Good (cheaper d (P.a (D.ord j)) (P.alt (D.ord j))) (P.U (D.ord j)) (P.S (D.ord j)) (r j).2.2.2

theorem equal_iff {u v : Index} {e f : Label n} (hu : Names e u) (hv : Names f v) :
    equal u v = true ↔ e = f := by
  obtain ⟨a,b,rfl,rfl⟩ := hu
  obtain ⟨i,j,rfl,rfl⟩ := hv
  simp only [equal,Bool.or_eq_true,decide_eq_true_eq,Prod.mk.injEq,
    Prod.swap_prod_mk,Sym2.eq_iff,Fin.ext_iff]

theorem special_eq (s : History) (i : Fin k) (t : Special) (rank : t.1 = i.val) :
    special s t = point t (read k s i) := by
  simp only [special,rank,read,decode]
  split
  · rfl
  split <;> rfl

theorem sum_list {f : Fin k ⊕ Fin m → Label n}
    {U : Fin k ⊕ Fin m → Finset (Fin n)} {S : Fin k ⊕ Fin m → Finset (Label n)}
    (left : Fin k → Source) (right : Fin m → Source)
    (L : ∀ i, Good (f (.inl i)) (U (.inl i)) (S (.inl i)) (left i))
    (R : ∀ j, Good (f (.inr j)) (U (.inr j)) (S (.inr j)) (right j)) :
    Instructions univ f U S ((List.finRange k).map left ++ (List.finRange m).map right) := by
  let z := ((List.finRange k).map (@Sum.inl (Fin k) (Fin m))) ++
    ((List.finRange m).map (@Sum.inr (Fin k) (Fin m)))
  refine ⟨z,Sum.elim left right,?_,?_,?_,?_⟩
  · unfold z
    rw [List.nodup_append]
    exact ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective,by simp⟩
  · ext i
    cases i <;> simp [z]
  · simp only [z,List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  rintro (i|j) _
  · exact L i
  exact R j

variable (V : SiteValidTimed D pos rk)

theorem marker_lookup (ok : MarkerPass.Inputs D b) (i : Fin m) :
    Names (V.family.KC (read k (MarkerPass.run b).1) i)
      ((MarkerPass.run b).2.getD i.val (0,0)) := by
  obtain ⟨p,rows,list⟩ := ok.ordinary
  let s := (MarkerPass.run b).1
  exact replay_lookup (D:=(prepare (MarkerPass.build (b,s)) s).1) (ok.core s) rows list i

theorem marker_tests (ok : MarkerPass.Inputs D b) (data : Static D d menu)
    (all : ∀ a i, (V.tests a).S i = D.S i (a i)) :
    let ans := MarkerPass.run b
    let a := read k ans.1
    let r := causalReserved (V.tests a).core (V.plan a).a (V.plan a).b (V.plan a).U
    Instructions univ (Sum.elim (V.tests a).edge (fun j =>
      cheaper d (r j) ((V.plan a).alt j))) (Sum.elim (V.tests a).U (V.plan a).U)
      (V.tests a).restoreSet (select menu ans) := by
  let ans := MarkerPass.run b
  let a := read k ans.1
  obtain ⟨t,ts,good⟩ := data.sites
  obtain ⟨r,rs,normalRows⟩ := data.ordinary
  dsimp only
  rw [select,ts,rs,List.map_map,List.map_map]
  refine sum_list _ _ ?_ ?_
  · intro i
    change Good (D.reserved i (a i)) (D.tested i (a i)) ((V.tests a).S i)
      (special ans.1 (t i))
    rw [all,special_eq ans.1 i (t i) (good i).1]
    exact (good i).2 _
  intro j
  obtain ⟨rank,name,l,r'⟩ := normalRows j
  change Good (cheaper d (if V.family.KC a j = P.a (D.ord j) then P.b (D.ord j) else P.a (D.ord j))
    (P.alt (D.ord j))) (P.U (D.ord j)) (P.S (D.ord j)) (normal ans.2 (r j))
  have same : equal (ans.2.getD j.val (0,0)) (r j).2.1 = true ↔
      V.family.KC a j = P.a (D.ord j) := equal_iff (marker_lookup V ok j) name
  rw [normal,rank,if_congr same rfl rfl]
  split
  · exact l
  exact r'

end
end Reservations.Paper.Cable.ChoicesAt
#print axioms Reservations.Paper.Cable.ChoicesAt.marker_tests
