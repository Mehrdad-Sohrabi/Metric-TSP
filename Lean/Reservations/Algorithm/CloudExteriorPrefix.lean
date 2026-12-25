import CloudExteriorEvent
import CloudExteriorQueries

/-! A reverse query prefix is one exact additive constraint on the tree.
For a required edge, count all other edges. The value is at least n−2
and reaches this lower bound precisely when the edge is present. A
forbidden edge contributes its ordinary zero-or-one indicator instead. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees
set_option maxHeartbeats 1250000
abbrev Bit := Query × Bool
variable {n : ℕ}

def tags (q : Bit) := !(decide (q.1.1 = 0) || decide (q.1.1 = 1))

def agree (a b : Pair) (q : Bit) :=
  if q.1.1 = 0 then decide (decide (a = q.1.2) = q.2)
  else if q.1.1 = 1 then decide (decide (b = q.1.2) = q.2)
  else true

def required (q : Bit) := tags q && q.2

def wrong (e : Pair) (q : Bit) := tags q && !(decide (decide (e = q.1.2) = q.2))

def impose (n : ℕ) (a b : Pair) (s : List Bit) : Event :=
  ⟨fun e => (s.filter (wrong e)).length,(s.filter required).length * (n-2),s.all (agree a b)⟩

def prefixEvent (n : ℕ) (a b : Pair) (s : List Bool) :=
  impose n a b ((queries n).zip s.reverse)

theorem stat_eq_bit (p : Pair) (T : Sample n) :
    stat (fun e => (decide (e = p)).toNat) T = (decide (p ∈ T.val.image code)).toNat := by
  by_cases h : p ∈ T.val.image code
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have eq (e : Edge n) : (decide (code e = code a)).toNat = if e = a then 1 else 0 := by
      by_cases he : e = a <;> simp [he,(code_injective n).eq_iff]
    unfold stat
    simp only [eq,sum_ite_eq',ha,ite_true,mem_image_of_mem,decide_true,Bool.toNat_true]
  have eq (e) (he : e ∈ T.val) : (decide (code e = p)).toNat = 0 := by
    have no : code e ≠ p := fun u => h (mem_image.mpr ⟨_,he,u⟩)
    simp [no]
  rw [stat,sum_eq_zero eq]
  simp [h]

theorem stat_complement (p : Pair) (T : Sample n) :
    stat (fun e => (!decide (e = p)).toNat) T + (decide (p ∈ T.val.image code)).toNat = n-1 := by
  rw [← stat_eq_bit,stat,stat,←sum_add_distrib]
  have eq (e : Edge n) : (!decide (code e = p)).toNat + (decide (code e = p)).toNat = 1 := by
    cases decide (code e = p) <;> rfl
  simp only [eq,sum_const,smul_eq_mul,mul_one,(mem_treeFamily.mp T.property).2.1]

theorem wrong_spec (hn : 2 ≤ n) (o : Outcome n) (q : Bit) :
    let d := stat (fun e => (wrong e q).toNat) o.1
    let t := (required q).toNat * (n-2)
    t ≤ d ∧ (agree (code o.2.1.val) (code o.2.2.val) q = true ∧ d = t ↔
      answer o q.1 = q.2) := by
  by_cases h : q.1.1 = 0
  · simp [wrong,tags,required,h,stat,agree,answer]
  by_cases h' : q.1.1 = 1
  · simp [wrong,tags,required,h',stat,agree,answer]
  have heq := stat_eq_bit q.1.2 o.1
  have hne := stat_complement q.1.2 o.1
  cases hb : q.2
  · simp [wrong,tags,required,h,h',agree,answer,hb,heq]
  · have w (e) : wrong e q = !decide (e = q.1.2) := by
      by_cases he : e = q.1.2 <;> simp [wrong,tags,h,h',hb,he]
    have r : required q = true := by simp [required,tags,h,h',hb]
    have y : agree (code o.2.1.val) (code o.2.2.val) q = true := by simp [agree,h,h']
    have eq : answer o q.1 = decide (q.1.2 ∈ o.1.val.image code) := by simp [answer,h,h']
    simp only [w,r,y,eq,Bool.toNat_true,one_mul,true_and]
    cases hh : decide (q.1.2 ∈ o.1.val.image code) <;> rw [hh] at hne <;>
      simp only [Bool.toNat_false,Bool.toNat_true] at hne <;> simp only [Bool.false_eq_true,
        iff_false,iff_true] <;> omega

theorem impose_iff (hn : 2 ≤ n) (o : Outcome n) (s : List Bit) :
    let E := impose n (code o.2.1.val) (code o.2.2.val) s
    E.goal ≤ stat E.degree o.1 ∧ (E.Holds o.1 ↔ ∀ q ∈ s, answer o q.1 = q.2) := by
  induction s with
  | nil => simp [impose,Event.Holds,stat]
  | cons q s ih =>
    let a := code o.2.1.val
    let b := code o.2.2.val
    let E := impose n a b s
    have len (p : Bit → Bool) :
        ((q::s).filter p).length = (p q).toNat + (s.filter p).length := by
      cases hp : p q <;> simp [hp,Nat.add_comm]
    have rise : stat (impose n a b (q::s)).degree o.1 =
        stat (fun e => (wrong e q).toNat) o.1 + stat E.degree o.1 := by
      simp only [stat,E,impose,len,sum_add_distrib]
    have goal : (impose n a b (q::s)).goal = (required q).toNat * (n-2) + E.goal := by
      simp only [E,impose,len,add_mul]
    obtain ⟨lo,ok⟩ := wrong_spec hn o q
    have prev : E.goal ≤ stat E.degree o.1 := ih.1
    change (impose n a b (q::s)).goal ≤ stat (impose n a b (q::s)).degree o.1 ∧
      ((impose n a b (q::s)).Holds o.1 ↔ _)
    rw [Event.Holds,rise,goal,List.forall_mem_cons,← ok,← ih.2]
    refine ⟨Nat.add_le_add lo prev,?_⟩
    change ((agree a b q && E.good) = true ∧ _ ↔ (_ ∧ _) ∧ E.Holds o.1)
    rw [Bool.and_eq_true,Event.Holds]
    constructor
    · rintro ⟨⟨l,r⟩,eq⟩
      exact ⟨⟨l,by omega⟩,r,by omega⟩
    rintro ⟨⟨l,eg⟩,r,eq⟩
    exact ⟨⟨l,r⟩,congrArg₂ (·+·) eg eq⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.impose_iff
