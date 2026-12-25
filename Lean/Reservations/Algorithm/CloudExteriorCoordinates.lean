import CloudExteriorCutTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Additional bounded integer coordinates in a mixed-radix event.
Endpoint sums are used only on the unique-crossing branch. They recover
the endogenous label without encoding any new state of the tree. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 7800

def Event.prescribe (E : Event) (B : ℕ) (f : Pair → ℕ) (k : ℕ) : Event :=
  ⟨fun e => (B+1)*E.degree e + f e,(B+1)*E.goal+k,E.good && decide (k ≤ B)⟩

variable {n : ℕ}

theorem Event.prescribe_iff (E : Event) (B : ℕ) (f : Pair → ℕ) (k : ℕ) (T : Sample n)
    (small : stat f T ≤ B) :
    (E.prescribe B f k).Holds T ↔ E.Holds T ∧ stat f T = k := by
  have sum : stat (E.prescribe B f k).degree T = (B+1)*stat E.degree T + stat f T := by
    simp only [stat,prescribe,sum_add_distrib,mul_sum]
  unfold Holds
  rw [sum]
  simp only [prescribe,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨good,le⟩,eq⟩
    have low := congrArg (fun x => x % (B+1)) eq
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le small),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)] at low
    rw [low] at eq
    exact ⟨⟨good,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel eq)⟩,low⟩
  rintro ⟨⟨good,eq⟩,rfl⟩
  exact ⟨⟨good,small⟩,by rw [eq]⟩

theorem stat_le (T : Sample n) (f : Pair → ℕ) {B : ℕ}
    (h : ∀ e : Edge n, f (code e) ≤ B) : stat f T ≤ n*B := by
  have q : stat f T ≤ ∑ _ ∈ T.val, B := sum_le_sum fun e _ => h _
  rw [sum_const,smul_eq_mul,(mem_treeFamily.mp T.property).2.1] at q
  exact q.trans (Nat.mul_le_mul_right _ (by omega))

abbrev State := ℕ × ℕ × ℕ × ℕ × Pair
def states (n : ℕ) : List State :=
  (List.range 22).product ((List.range n).product ((List.range n).product
    ((List.range (n*1000000+1)).product
      ((List.range (n*n+1)).product (List.range (n*n+1))))))

theorem states_nd (n : ℕ) : (states n).Nodup :=
  List.nodup_range.product (List.nodup_range.product (List.nodup_range.product
    (List.nodup_range.product (List.nodup_range.product List.nodup_range))))

theorem mem_product {α β : Type} {a : α} {b : β} {L : List α} {M : List β} :
    (a,b) ∈ L.product M ↔ a ∈ L ∧ b ∈ M := List.mem_product

theorem states_iff {k m h u i j : ℕ} :
    (k,m,h,u,i,j) ∈ states n ↔ k ≤ 21 ∧ m < n ∧ h < n ∧ u ≤ n*1000000 ∧ i ≤ n*n ∧ j ≤ n*n := by
  simp only [states,mem_product,List.mem_range]
  omega

theorem states_mem {k m h u i j : ℕ} (hk : k ≤ 21) (hm : m < n) (hh : h < n)
    (hu : u ≤ n*1000000) (hi : i ≤ n*n) (hj : j ≤ n*n) :
    (k,m,h,u,i,j) ∈ states n := states_iff.mpr ⟨hk,hm,hh,hu,hi,hj⟩

abbrev stateEnc := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary pairEnc)))

attribute [local irreducible] encUnary encNat encBool encPair encList
variable {α β γ : Type} {src : α ↪ List Bool} {a : β ↪ List Bool} {b : γ ↪ List Bool}

theorem cross_time {u : α → List β} {v : α → List γ}
    (hu : ComputableInPolyTime u src (encList a)) (hv : ComputableInPolyTime v src (encList b)) :
    ComputableInPolyTime (fun p => (u p).product (v p)) src (encList (encPair a b)) := by
  have pair : ComputableInPolyTime (fun p : β × γ => p) (encPair a b) (encPair a b) := id'
  have block := mapWith pair (snd (encList b) a) (fst (encList b) a)
  exact flatMapWith block hv hu

attribute [local irreducible] List.range List.product
theorem states_time : ComputableInPolyTime states encUnary (encList stateEnc) := by
  unfold states
  have n : ComputableInPolyTime (fun p : ℕ => p) encUnary encUnary := id'
  have e := range.comp (unary_add' (unary_mul' n n) (const 1))
  have t := range.comp (unary_add' (unary_mul' n (const 1000000)) (const 1))
  exact cross_time (const (List.range 22))
    (cross_time range (cross_time range (cross_time t (cross_time e e))))

theorem Event.Runs.prescribe {A : α → Event} {B k : α → ℕ} {f : α → Pair → ℕ}
    (h : Runs src A) (hb : ComputableInPolyTime B src encUnary)
    (hf : ComputableInPolyTime (fun p : α × Pair => f p.1 p.2) (encPair src pairEnc) encUnary)
    (hk : ComputableInPolyTime k src encUnary) :
    Runs src (fun x => (A x).prescribe (B x) (f x) (k x)) := by
  have m := unary_add' hb (const 1)
  refine ⟨unary_add' (unary_mul' (m.comp (fst src pairEnc)) h.degree) hf,
    unary_add' (unary_mul' m h.goal) hk,bool_and' h.good ?_⟩
  exact (unary_lt' hk m).of_enc_eq fun x => by simp [Nat.lt_succ_iff]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.states_time
#print axioms Reservations.Exterior.Code.Event.prescribe_iff
