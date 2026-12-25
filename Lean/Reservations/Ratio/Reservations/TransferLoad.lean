import Reservations.TransferLocal
import Reservations.TransferSourceCases

/-!
# The local load inequality at a marked type-zero owner

A full-regime payment costs exactly 1/4. The remaining triple union
costs one quarter of the conditional triple rate. Only equal-top
singletons outside those events can add any charge. Bounding their
maximum by their sum gives the edge-load test in §13.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j i k M : J} {b : Bool} {x : Mask A} {s : J → Bool}

theorem full_equiv (top : D.Top (D.ht M) (D.mark j)) (x : Mask A) :
    full D j x ↔ x (D.mark j) = 0 ∧ x (D.mark j + D.value M true) = 0 ∧ x (D.mark M) = 0 := by
  constructor
  · rintro ⟨act,N,c,ht,eq,h⟩
    have e := D.inj (D.unique_top ht top)
    subst N
    refine ⟨act,?_,h⟩
    cases c
    · have he : D.mark M + D.value M false = D.value M true := (add_comm _ _).trans (D.mark_partner M false)
      rw [← he,map_add,map_add,h,zero_add]
      exact (map_add x _ _).symm.trans eq
    exact eq
  rintro ⟨act,h,e⟩
  exact ⟨act,M,true,top,h,e⟩

theorem fresh_three (reg : D.Regular) {r t v : A} (fr : D.Fresh ![r,t,v]) :
    D.mean (fun x _ => ind (x r = 0 ∧ x t = 0 ∧ x v = 0)) = 1/8 := by
  have h := D.uniform_table reg.complete fr
    (fun w => ind (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0))
  have count : (∑ w : Fin 3 → F, ind (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0)) = 1 := by
    rw [Fintype.sum_eq_single (0 : Fin 3 → F)]
    · simp [ind]
    intro w hw
    have no : ¬(w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) := by
      rintro ⟨h0,h1,h2⟩
      apply hw
      funext i
      fin_cases i <;> simp [h0,h1,h2]
    simp [ind,no]
  rw [D.mean_ignore]
  change D.E 0 (fun x => (fun (w : Fin 3 → F) => ind (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0))
    (observe ![r,t,v] x)) = 1/8
  rw [h]
  have hc : (Fintype.card (Fin 3 → F) : ℝ) = 8 := by simp [F,ZMod.card]
  convert (show (1:ℝ)/8=1/8 from rfl) using 2
  · convert count
  · convert hc

theorem cost_full (reg : D.Regular) (hh : D.Distinct) (top : D.Top (D.ht M) (D.mark j)) :
    D.chargeMean j (fun x _ => ind (full D j x)) = 1/4 := by
  have eq : (fun x (_ : J → Bool) => miss (D.mark j) x * ind (full D j x)) =
      fun x _ => ind (x (D.mark j) = 0 ∧ x (D.mark j + D.value M true) = 0 ∧ x (D.mark M) = 0) := by
    funext x s
    by_cases hit : x (D.mark j) = 0 <;> simp [full_equiv top,miss,ind,hit]
  rw [chargeMean,eq,fresh_three reg (full_regime_fresh hh true top)]
  norm_num

theorem single_marked (reg : D.Regular) (top : D.Top (D.ht M) (D.mark j))
    (event : D.SingleEvent x s j) : full D j x := by
  obtain ⟨act,i,c,z,⟨r,rfl⟩,ns,eq,hit⟩ := event
  have e : i = M := by
    apply D.inj
    rcases lt_trichotomy (D.ht i) (D.ht M) with lt|same|gt
    · have h := top_add_below top (value_below_of_lt (D:=D) c lt)
      rw [cancel_left eq] at h
      obtain ⟨b,hb⟩ := reg.only M r h
      exact (ns ⟨_,b,hb⟩).elim
    · exact same
    have h := top_add_below (D.top i c)
      (show D.Below (D.ht i) (D.mark j) from fun l hl => top.1 l (by omega))
    rw [add_comm,cancel_left eq] at h
    obtain ⟨b,hb⟩ := reg.only i r h
    exact (ns ⟨_,b,hb⟩).elim
  subst M
  exact ⟨act,i,c,top,by rw [map_add,act,hit.2.1,zero_add],hit.1⟩

theorem strict_full (reg : D.Regular) (hh : D.Distinct)
    (ev : D.PairEventAt x s j k i b) (lt : level D k < level D j) : full D j x := by
  have h := strict_top reg hh ev.2.2.1 lt
  have top : D.Top (D.ht i) (D.mark j) := by rw [h];exact D.height_top reg (hh.nz j)
  exact ⟨ev.1,i,b,top,by rw [map_add,ev.1,ev.2.2.2.2.1,zero_add],ev.2.2.2.1⟩

def outsideTriple (D : System I J A) (j : J) : Draw J A :=
  fun x s => ind (D.TripleEvent x s j ∧ ¬full D j x)

def tripleRate (D : System I J A) (j : J) := 4 * D.chargeMean j (outsideTriple D j)

theorem stage_sum {B : Type} (S : Finset B) (f : B → Draw J A) (j : J) (b C pos : Bool) :
    D.stageMean j b C pos (fun x s => ∑ r ∈ S, f r x s) =
      ∑ r ∈ S, D.stageMean j b C pos (f r) := by
  simp only [stageMean,mul_sum]
  rw [D.mean_sum S (fun r x s => D.stage j b C pos x s * f r x s),mul_sum]

namespace Allocation
variable (u : Allocation Z) (a : Tickets D)

/-- Cost of one assigned equal-top singleton outside the primary events. -/
def tied (j : J) (r : J × J × Bool) : Draw J A := fun x s =>
  if level D r.1 = level D j ∧ ¬upfront Z j x s then u.edgeCharge j r x s else 0

theorem tied_nn (j : J) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ u.tied j r x s := by
  unfold tied
  split
  · exact (u.edge_limits _ _ _ _).1
  exact le_rfl

theorem outside_tied (reg : D.Regular) (hh : D.Distinct)
    (missed : ¬full D j x) (off : ¬upfront Z j x s) :
    u.edgeMax j x s ≤ ∑ r, u.tied j r x s := by
  have nn := fun r (_ : r ∈ (univ : Finset (J × J × Bool))) => u.tied_nn j r x s
  apply Real.iSup_le _ (sum_nonneg nn)
  rintro ⟨k,i,b⟩
  rcases lt_trichotomy (level D k) (level D j) with lt|eq|gt
  · have no : ¬D.PairEventAt x s j k i b := fun h => missed (strict_full reg hh h lt)
    simp only [edgeCharge,no,false_and,ite_false]
    exact sum_nonneg nn
  · have h := single_le_sum nn (mem_univ (k,i,b))
    simpa only [tied,eq,off,not_false_eq_true,and_self,ite_true] using h
  have eq0 : u.edgeCharge j (k,i,b) x s = 0 := by
    unfold edgeCharge
    split
    next ev => exact u.later _ _ _ _ ev.1.2.2.1 gt _ _
    exact rfl
  rw [eq0]
  exact sum_nonneg nn

theorem zero_load (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) :
    u.due a j x s ≤ ind (full D j x) + outsideTriple D j x s + ∑ r, u.tied j r x s := by
  have max := (u.due_limits a j x s).2
  have nn := sum_nonneg (s:=univ) (fun r _ => u.tied_nn j r x s)
  have mk : ¬unmarked D j :=
    fun h => h M (D.unique_top top (D.height_top reg (hh.nz j)))
  by_cases paid : full D j x
  · have h := one_le_ind paid
    have n : 0 ≤ outsideTriple D j x s := ind_nonneg _
    linarith only [h,max,n,nn]
  by_cases hit : D.TripleEvent x s j
  · have h : 1 ≤ outsideTriple D j x s := one_le_ind ⟨hit,paid⟩
    linarith only [h,max,ind_nonneg (full D j x),nn]
  have off : ¬upfront Z j x s := fun h => h.2.elim paid hit
  have no : ¬main Z j x s := fun h => h.elim off (fun t =>
    t.elim (fun e => paid (single_marked reg top e)) (fun e => hit e.event))
  rw [due,ite_eq_right mk]
  simp only [outsideTriple,hit,false_and,ind,paid,no,ite_false,add_zero,zero_add]
  split
  · exact nn
  exact max_le nn (u.outside_tied reg hh paid off)

/-- Local load inequality (donor:cost), with the singleton terms
measured on the actual split. -/
def costs (j : J) (b C : Bool) :=
  ∑ r, 32 * D.stageMean j b C false (u.tied j r)

theorem zero_budget (reg : D.Regular) (hh : D.Distinct) (top : D.Top (D.ht M) (D.mark j))
    (b C : Bool) (cost : 8 * tripleRate D j + u.costs j b C ≤ 8) :
    D.stageMean j b C false (u.due a j) ≤ 1/2 := by
  have hfull := full_at reg hh (top_le reg hh j)
  have htriple := triple_at reg hh (top_le reg hh j)
  let f : Draw J A := fun x _ => ind (full D j x)
  have hf : D.early j f := early_of_readable (hfull.comp ind)
  have ht : D.early j (outsideTriple D j) :=
    early_of_readable ((htriple.comp₂ (hfull.comp Not) And).comp ind)
  have h := D.stage_mono j b C false (g:=u.due a j)
    (h:=fun x s => f x s + outsideTriple D j x s + ∑ r, u.tied j r x s)
    (fun _ _ => u.zero_load a reg hh top)
  rw [D.stage_add j b C false (fun x s => f x s + outsideTriple D j x s)
    (fun x s => ∑ r, u.tied j r x s),
    D.stage_add j b C false f (outsideTriple D j),stage_charge hf,stage_charge ht,
    stage_sum univ (u.tied j)] at h
  have he : D.chargeMean j f = 1/4 := cost_full reg hh top
  rw [tripleRate,costs,← mul_sum] at cost
  linarith only [he,h,cost]
end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.zero_budget
