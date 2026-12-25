import CloudExteriorEvent
import CloudExteriorQueries
import Reservations.SingleExit

/-! Converting cuts on the original graph to constraints on the
internal tree. The two draws are charged separately, including when
they name the same root label. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange
open Paper.SmallCut
set_option maxHeartbeats 1050000
variable {n : ℕ}

def inside (P : List ℕ) (e : Pair) :=
  !(decide (e.1 = e.2)) && P.contains e.1 && P.contains e.2

def bridge (V I : List ℕ) (e : Pair) :=
  (V.contains e.1 && I.contains e.2) || (V.contains e.2 && I.contains e.1)

def inward (P U : List ℕ) (e : Pair) :=
  inside P e && !(decide (U.contains e.1 = U.contains e.2))

def outward (P U : List ℕ) (e : Pair) :=
  (U.contains e.1 && !P.contains e.2) || (U.contains e.2 && !P.contains e.1)

def size (n : ℕ) (P : List ℕ) := ((List.range n).filter P.contains).length

theorem size_eq (n : ℕ) (P : List ℕ) : size n P = (members n P).card := by
  have ok : ((List.range n).filter P.contains).toFinset = (members n P).image Fin.val := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,List.contains_iff_mem,
      mem_image,mem_members]
    exact ⟨fun h => ⟨⟨i,h.1⟩,h.2,rfl⟩,by rintro ⟨j,hj,rfl⟩; exact ⟨j.isLt,hj⟩⟩
  rw [size,←List.toFinset_card_of_nodup ((List.nodup_range (n:=n)).filter _),
    ok,card_image_of_injective _ Fin.val_injective]

def Renders (test : Pair → Bool) (D : Finset (Label n)) : Prop :=
  ∀ e, test (code e) = true ↔ e ∈ D

theorem inside_renders (n : ℕ) (P : List ℕ) :
    Renders (inside P) (internalEdges (members n P)) := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u.val v.val with h|h
    · simp [inside,min_eq_left h,max_eq_right h,mem_internalEdges_pair,mem_members,Fin.ext_iff] <;> tauto
    · simp [inside,min_eq_right h,max_eq_left h,mem_internalEdges_pair,mem_members,Fin.ext_iff] <;> grind

theorem bridge_renders (n : ℕ) (V I : List ℕ) :
    Renders (bridge V I) (betweenEdges (members n V) (members n I)) := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u.val v.val with h|h
    · simp [bridge,min_eq_left h,max_eq_right h,mem_betweenEdges_pair,mem_members]
    · simp [bridge,min_eq_right h,max_eq_left h,mem_betweenEdges_pair,mem_members,or_comm]

theorem inward_renders (n : ℕ) (P U : List ℕ) :
    Renders (inward P U) (Exchange.inner (members n P) (members n U)) := by
  intro e
  rw [inward,Bool.and_eq_true,inside_renders n P e,Exchange.inner,mem_inter,and_comm]
  induction e using Sym2.ind with
  | _ u v =>
    by_cases i : u.val ∈ U <;> by_cases j : v.val ∈ U <;>
      rcases le_total u.val v.val with h|h
    all_goals first
      | solve | simp [min_eq_left h,max_eq_right h,mem_cutEdges_pair,mem_members,i,j]
      | solve | simp [min_eq_right h,max_eq_left h,mem_cutEdges_pair,mem_members,i,j]

theorem outward_renders (n : ℕ) (P U : List ℕ) :
    Renders (outward P U) (outer (members n P) (members n U)) := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u.val v.val with h|h
    · simp [outward,outer,min_eq_left h,max_eq_right h,mem_betweenEdges_pair,mem_members]
    · simp [outward,outer,min_eq_right h,max_eq_left h,mem_betweenEdges_pair,mem_members,or_comm]

def adjustment (a b : Pair) (test : Pair → Bool) := (test a).toNat + (test b).toNat

theorem count_eq {test : Pair → Bool} {D : Finset (Label (n+1))} (render : Renders test D)
    (T : Sample n) (a b : RootLabel n) :
    Exchange.count (sampled T a b) D =
      stat (fun e => (test e).toNat) T + adjustment (code a.val) (code b.val) test := by
  have eq (e : Edge (n+1)) : Trees.indicator D e = ((test (code e)).toNat:ℝ) := by
    by_cases h : test (code e) = true
    · simp [Trees.indicator,(render e).mp h,h]
    simp [Trees.indicator,mt (render e).mpr h,Bool.eq_false_iff.mpr h]
  have same (e : Edge n) : code (Sym2.map Fin.castSucc e) = code e := by
    induction e using Sym2.ind with | _ i j => rfl
  apply Nat.cast_injective (R:=ℝ)
  rw [← Trees.counted,sampled_cost,sampleCost,stat,adjustment]
  simp only [internal,eq,same,Nat.cast_add,Nat.cast_sum,add_assoc]

def Event.imposeCount (E : Event) (n : ℕ) (a b : Pair) (test : Pair → Bool) (k : ℕ) : Event :=
  let m := adjustment a b test
  (E.restrict n test (k-m)).guarded (decide (m ≤ k))

theorem Event.imposeCount_iff (hn : 2 ≤ n) (E : Event)
    {test : Pair → Bool} {D : Finset (Label (n+1))} (render : Renders test D)
    (k : ℕ) (T : Sample n) (a b : RootLabel n) :
    (E.imposeCount n (code a.val) (code b.val) test k).Holds T ↔
      E.Holds T ∧ Exchange.count (sampled T a b) D = k := by
  rw [imposeCount,guarded_iff,restrict_iff hn,count_eq render,decide_eq_true_eq,and_assoc]
  exact and_congr_right fun _ => by omega

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Event.imposeCount_iff
