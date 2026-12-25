import Reservations.TransferCategory
import Reservations.TransferTable

/-!
# Applying the table to actual source estimates

A free type-zero lower donor supplies both means in full. When the
upper donor is unrepresented and its mark has the lower slot's top,
the entire C panel is funded. These conclusions include the exceptional
table values. The n = 0, l > m case uses the assigned singleton lists.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {w : OwnerPlan Z}
    (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)

/-- The two sides of the source estimates for one row and one orientation. -/
def cSide (w : OwnerPlan Z) (q : D.SinglePair j) (b C : Bool) :=
  (w.numbers j).takeC ≤ D.stageMean j b C (!C)
    (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b))

def bSide (w : OwnerPlan Z) (q : D.SinglePair j) (b C : Bool) :=
  (w.numbers j).takeB ≤ D.stageMean j b C false
    (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b))

def paidBoth (w : OwnerPlan Z) (q : D.SinglePair j) : Prop :=
  ∀ b C, cSide w q b C ∧ bSide w q b C

theorem no_code {k : J} (no : ¬D.Represented (D.mark k)) : number (Z k).code = 0 := by
  cases Z k with
  | empty h => exact code_empty h
  | single r => exact (no ⟨r.k,r.i,r.c,r.b,r.earlier,r.pair.trans (add_comm _ _)⟩).elim
  | double p => exact (no ⟨p.i,p.k,p.d,p.b,p.lt,p.left⟩).elim

theorem empty_B (hβ : (w.numbers j).β = 0) (b C : Bool) : bSide w q b C := by
  have h1 := w.src_range j q.k q.c
  have h2 := w.src_range j q.i q.b
  have nn (x s) := (panelExcess_range (Profile.single q) 33
    (fun x s => (h1 x s).1) (fun x s => (h2 x s).1) x s).1
  rw [bSide,Totals.takeB,hβ,mul_zero,zero_div,stageMean]
  exact mul_nonneg (by norm_num) ((D.mean_const 0).symm.le.trans (D.mean_mono (fun x s => mul_nonneg (ind_nonneg _) (nn x s))))

include reg hh hw hfr hpc in
theorem fully_funded_C (eq : D.height (D.mark q.k) = D.ht q.i)
    (no : ¬D.Represented (D.mark q.k)) (b C : Bool) : cSide w q b C := by
  have top := D.height_top reg (hh.nz q.k)
  rw [eq] at top
  have paid : panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) =
      (Profile.single q).event 55 := by
    funext x s
    unfold panelExcess
    by_cases he : ((Profile.single q).item x s).key = 55
    · obtain ⟨a,d⟩ := (key55_iff q x s).mp he
      obtain ⟨mk,hb,_⟩ := symbol_five.mp a
      obtain ⟨act,_,neg⟩ := symbol_five.mp d
      have f1 : x (D.mark q.k + D.value q.i q.b) = 0 := by rw [map_add,act,hb,zero_add]
      have h := src_upper_one reg hh Z w hw hfr q q.b top (no_code no) act neg f1 mk
      have h' : 1 ≤ w.src j q.k q.c x s + w.src j q.i q.b x s :=
        h.trans (le_add_of_nonneg_right (w.src_range j _ _ _ _).1)
      rw [clipSum,min_eq_left h',mul_one]
    simp [Profile.event,ind,he]
  rw [cSide,paid,(Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)]
  unfold Totals.takeC
  linarith only [(w.numbers j).alpha]

variable {P₀ : J → ℕ} (hz : Z j = .single q)
    (hn : w.numbers = tableNumbers Z reg hh P₀)

include hn hz in
theorem targets_eq : (w.numbers j).α = (sourceTarget q (P₀ j)).α ∧
    (w.numbers j).β = (sourceTarget q (P₀ j)).β := by
  rw [hn,tableNumbers,numbers_single q _ hz]
  exact ⟨rfl,rfl⟩

include hh reg hw hpc hn hz

theorem free_zero (lt : D.ht q.i < D.height (D.mark q.k))
    (rep : D.Represented (row q)) (np : ¬paired q)
    (no : ¬D.Represented (D.mark q.i)) : paidBoth w q := by
  obtain ⟨a,b⟩ := targets_eq reg hh q hz hn
  have bound : (w.numbers j).α ≤ 176 ∧ (w.numbers j).β ≤ 120 := by
    rw [a,b]
    norm_num [sourceTarget,rep,lt,np,no,targets]
  exact means_zero_lower reg hh Z w hw q hpc (no_code no) (D.height_top reg (hh.nz _))
    lt bound.1 bound.2

theorem free_marked (lt : D.ht q.i < D.height (D.mark q.k))
    (un : ¬D.Represented (row q)) (rep : D.Represented (D.mark q.k)) :
    paidBoth w q := by
  obtain ⟨x,y⟩ := targets_eq reg hh q hz hn
  have le : (w.numbers j).α ≤ 64 ∧ (w.numbers j).β ≤ 56 := by
    rw [x,y]
    norm_num [sourceTarget,un,lt.not_gt,lt,rep,targets]
  exact meanBounds_lower_free reg hh Z w hw q hpc (D.height_top reg (hh.nz _))
    lt le.1 le.2

include hfr in
theorem same_one (eq : D.height (D.mark q.k) = D.ht q.i)
    (no : ¬D.Represented (D.mark q.k))
    (single : ¬twice D (row q)) (enough : D.Represented (row q) → D.Represented (D.mark q.i)) :
    paidBoth w q := by
  have hβ : (w.numbers j).β = 0 := by
    rw [(targets_eq reg hh q hz hn).2]
    by_cases r : D.Represented (row q)
    · have l := enough r
      simp [sourceTarget,r,eq,no,l,single,targets]
    simp [sourceTarget,r,eq,targets]
  exact fun b C => ⟨fully_funded_C reg hh hw hfr q hpc eq no b C,empty_B q hβ b C⟩

include hfr ha in
theorem no_representation_high (lt : D.height (D.mark q.k) < D.ht q.i)
    (un : ¬D.Represented (row q)) : paidBoth w q := by
  obtain ⟨x,y⟩ := targets_eq reg hh q hz hn
  have le : (w.numbers j).α ≤ 64 ∧ (w.numbers j).β = 0 := by
    rw [x,y]
    norm_num [sourceTarget,un,lt,targets]
  exact meanBounds_category_four_assigned reg hh Z w hw hfr ha q hpc
    (D.height_top reg (hh.nz _)) (D.height_top reg (hh.nz _)) lt le.1 le.2
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.free_zero
#print axioms Reservations.Selection.System.Transfer.fully_funded_C
#print axioms Reservations.Selection.System.Transfer.no_representation_high
