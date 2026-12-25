import Reservations.TransferShares
import Reservations.Charges

/-!
# The unmarked singleton budget

At an unmarked top there is no active triple. A shared singleton
whose owner is charged at this top must join a second vertex with
the same top. The union of any four assigned singleton tests costs
at most one half in each conditional stage.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k : J} {b : Bool}

def unmarked (D : System I J A) (j : J) : Prop :=
  ∀ i, D.ht i ≠ level D j

theorem unmarked_no (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j) :
    ¬D.Represented (D.mark j) := by
  rintro ⟨a,t,c,d,lt,eq⟩
  exact u a (D.unique_top (D.repr_top c d lt eq) (D.height_top reg (hh.nz j)))

theorem unmarked_no_triple (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j)
    (x : Mask A) (s : J → Bool) : ¬ D.TripleEvent x s j := by
  rintro ⟨_,i,k,l,b,c,e,h1,h2,h3,eq,_⟩
  have ht := D.height_top reg (hh.nz j)
  have hik : D.ht i ≠ D.ht k := fun h => h1 (D.inj h)
  have hil : D.ht i ≠ D.ht l := fun h => h2 (D.inj h)
  have hkl : D.ht k ≠ D.ht l := fun h => h3 (D.inj h)
  by_cases hi : D.ht k < D.ht i ∧ D.ht l < D.ht i
  · have T := top_add_below (D.top i b)
      (D.below_add (value_below_of_lt (D := D) c hi.1) (value_below_of_lt (D := D) e hi.2))
    rw [← eq] at T
    exact u i (D.unique_top T ht)
  by_cases hk : D.ht i < D.ht k ∧ D.ht l < D.ht k
  · have T := top_add_below (D.top k c)
      (D.below_add (value_below_of_lt (D := D) b hk.1) (value_below_of_lt (D := D) e hk.2))
    rw [show D.value k c + (D.value i b + D.value l e) = D.mark j by rw [eq]; abel] at T
    exact u k (D.unique_top T ht)
  have hl : D.ht i < D.ht l ∧ D.ht k < D.ht l := by omega
  have T := top_add_below (D.top l e)
    (D.below_add (value_below_of_lt (D := D) b hl.1) (value_below_of_lt (D := D) c hl.2))
  rw [show D.value l e + (D.value i b + D.value k c) = D.mark j by rw [eq]; abel] at T
  exact u l (D.unique_top T ht)

theorem unmarked_single (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j)
    {a : A} (ha : D.Ordinary a) (ns : ¬ D.slotRow a)
    (eq : D.mark j = D.value i b + a) :
    D.ht i < level D j ∧ D.Top (level D j) a := by
  have top : D.Top (level D j) (D.mark j) := D.height_top reg (hh.nz j)
  have lt : D.ht i < level D j := by
    by_contra! ge
    have hi := lt_of_le_of_ne ge (u i).symm
    have ab := top_add_below (D.top i b)
      (show D.Below (D.ht i) (D.mark j) from fun k hk => top.1 k (by omega))
    rw [add_comm,cancel_left eq] at ab
    obtain ⟨r,rfl⟩ := ha
    obtain ⟨c,ec⟩ := reg.only i r ab
    exact ns ⟨i,c,ec⟩
  have h := top_add_below top (value_below_of_lt (D := D) b lt)
  rw [cancel_left eq] at h
  exact ⟨lt,h⟩

theorem unmarked_pair (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j)
    (eq : D.mark j = D.mark k + D.value i b)
    (le : level D k ≤ level D j) :
    level D k = level D j ∧ D.ht i < level D j ∧ unmarked D k := by
  have e : level D k = level D j := le.eq_or_lt.resolve_right
    (fun h => u _ (strict_top reg hh eq h))
  exact ⟨e,shared_below reg hh eq e,fun t h => u t (h.trans e)⟩

variable [Fintype J]
/-- The list of events at the unmarked tops, including ordinary nonslots
and the oriented shared events. -/
structure Tickets (D : System I J A) where
  picks : J → Finset (J × Bool)
  cap : ∀ j, unmarked D j → (picks j).card ≤ 4
  below : ∀ j, unmarked D j → ∀ r ∈ picks j, D.ht r.1 < level D j
  single : ∀ j, unmarked D j → ∀ i b a, D.Ordinary a → ¬D.slotRow a →
    D.mark j = D.value i b + a → (i,b) ∈ picks j
  pair : ∀ j k i b, unmarked D j → level D k = level D j →
    D.mark j = D.mark k + D.value i b → (i,b) ∈ picks j ∨ (i,b) ∈ picks k

/-- For a function of the lower planes, conditioning on the fresh
slot bit and designation has no additional cost. -/
theorem stage_charge {f : Draw J A} (early : D.early j f) (b C : Bool) :
    D.stageMean j b C false f = D.chargeMean j f := by
  let h : Draw J A := fun x s => miss (D.mark j) x * f x s
  let u : Draw J A := fun x s => ind (s j ≠ b) * h x s
  have eh : D.early j h := by
    refine ⟨?_,?_⟩
    · intro s l hl x
      simp only [h,early.1 s l hl x,D.earlier_miss (D.mark_lower j) l hl x]
    · intro x s
      simp only [h,early.2 x s]
  have eu : ∀ s, D.Earlier (D.ht j) (fun x => u x s) := by
    intro s l hl x
    simp only [u,eh.1 s l hl x]
  have hv := early_coin eh b
  change D.mean u = D.mean h / 2 at hv
  have hf := D.half_slot j b eu
  change _ = 2 * D.mean h
  cases C
  · have test : (fun x s => D.stage j b false false x s * f x s) =
        (fun x s => u x s - miss (D.value j b) x * u x s) := by
      funext x s
      by_cases hm : x (D.mark j) = 0 <;> by_cases ha : x (D.value j b) = 0 <;>
        by_cases hs : s j = b <;> simp [stage,u,h,miss,ind,hm,ha,hs]
    rw [stageMean,test,D.mean_sub,hf,hv]
    ring
  · have test : (fun x s => D.stage j b true false x s * f x s) =
        (fun x s => miss (D.value j b) x * u x s) := by
      funext x s
      by_cases hm : x (D.mark j) = 0 <;> by_cases ha : x (D.value j b) = 0 <;>
        by_cases hs : s j = b <;> simp [stage,u,h,miss,ind,hm,ha,hs]
    rw [stageMean,test,hf,hv]
    ring

namespace Tickets
variable (a : Tickets D)

def demand (j : J) : Draw J A := fun x s =>
  ind (x (D.mark j) = 0 ∧ ∃ r ∈ a.picks j, D.PositiveC x s r.1 r.2)

theorem read (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j) : D.Readable (level D j + 1) (a.demand j) := by
  have hits : D.Readable (level D j + 1)
      (fun x s => ∃ r ∈ a.picks j, D.PositiveC x s r.1 r.2) := by
    apply Readable.exists'
    intro r
    by_cases h : r ∈ a.picks j
    · exact Readable.of_eq (readable_positive (D := D) (i := r.1)
        (n := level D j+1) (by have := a.below j u r h;omega) r.2)
        (fun x s => by simp [h])
    exact Readable.of_eq (Readable.const False) (fun x s => by simp [h])
  have hm : D.Readable (level D j + 1) (fun x (_ : J → Bool) => x (D.mark j) = 0) :=
    (Readable.mask (D.height_top reg (hh.nz j)).1).comp (fun t => t = 0)
  exact (hm.comp₂ hits And).comp ind

theorem budget (reg : D.Regular) (hh : D.Distinct) (u : unmarked D j) (b C : Bool) :
    D.stageMean j b C false (a.demand j) ≤ 1/2 := by
  have lt : level D j < D.ht j :=
    D.lower_top (D.height_top reg (hh.nz j)) (D.mark_lower j)
  have he := early_of_readable (j := j) ((a.read reg hh u).mono lt)
  rw [stage_charge he]
  let costs := fun r : J × Bool => D.singleCharge r.1 r.2
  have h : ∀ x s, a.demand j x s ≤ ∑ r ∈ a.picks j, costs r x s := by
    intro x s
    have nn (r : J × Bool) (_ : r ∈ a.picks j) : 0 ≤ costs r x s := by
      unfold costs singleCharge
      exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
    rw [demand,ind]
    split
    next hit =>
      obtain ⟨_,r,hr,hm,hb,hs⟩ := hit
      exact (show (1:ℝ) ≤ costs r x s by
        simp [costs,singleCharge,miss,ind,hm,hb,hs]).trans (single_le_sum nn hr)
    exact sum_nonneg nn
  apply (D.charge_mono j (a:=a.demand j) h).trans
  rw [D.charge_sum]
  have bound : ∑ r ∈ a.picks j, D.chargeMean j (costs r) = ∑ _r ∈ a.picks j, (1:ℝ)/8 := by
    apply sum_congr rfl
    intro r hr
    exact D.single_mean hh reg ((a.below j u r hr).trans lt) _
  rw [bound,sum_const,nsmul_eq_mul]
  have cap : ((a.picks j).card : ℝ) ≤ 4 := by exact_mod_cast a.cap j u
  linarith
end Tickets
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Tickets.budget
