import Reservations.ReverseCycles

/-!
# Metric TSP and the subtour LP written as ordinary matrices

These definitions use directed matrix notation with symmetric entries.
The factor of one half in the objective counts each edge once. Costs
between distinct cities may be zero. The theorem at the end identifies
this formulation with the walk-based undirected formulation.
-/

noncomputable section
namespace Reservations.Statement
open Finset TSPGap RecursiveTSP
variable {n : ℕ}
abbrev Table (n : ℕ) := Fin n → Fin n → ℝ

def Metric (c : Table n) : Prop :=
  (∀ i j, c i j = c j i) ∧ (∀ i j, 0 ≤ c i j) ∧ (∀ i, c i i = 0) ∧
    (∀ i j k, c i k ≤ c i j + c j k)

def Subtour (x : Table n) : Prop :=
  (∀ i j, x i j = x j i) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ i, x i i = 0) ∧
    (∀ i, (∑ j, x i j) = 2) ∧
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j)

def LP (c : Table n) : ℝ :=
  sInf {z : ℝ | ∃ x : Table n, Subtour x ∧ (∑ i, ∑ j, c i j * x i j) / 2 = z}

def OPT (c : Table n) : ℝ :=
  sInf {z : ℝ | ∃ σ : Equiv.Perm (Fin n), (∑ i, c (σ i) (σ (finRotate n i))) = z}

def Ratio (sizes : Set ℕ) : ℝ :=
  sSup {q : ℝ | ∃ n ∈ sizes, 3 ≤ n ∧ ∃ c : Table n,
      Metric c ∧ 0 < LP c ∧ OPT c / LP c = q}

def table (c : Vec n) : Table n := fun i j => if i = j then 0 else c s(i,j)

theorem symm (c : Vec n) (i j : Fin n) : table c i j = table c j i := by
  unfold table
  by_cases e : i = j
  · subst j; rfl
  · simp only [ite_eq_right e,ite_eq_right (Ne.symm e),Sym2.eq_swap]

theorem metric (c : Vec n) (hc : IsMetric c) : Metric (table c) := by
  have pos (i j) : 0 ≤ table c i j := by
    unfold table
    split
    · exact le_rfl
    · exact hc.nonneg _
  refine ⟨symm c,pos,fun _ => ite_eq_left rfl,?_⟩
  intro i j k
  by_cases ik : i = k
  · subst k
    exact (ite_eq_left rfl : table c i i = 0).trans_le (add_nonneg (pos _ _) (pos _ _))
  by_cases ij : i = j
  · subst j; exact le_add_of_nonneg_left (pos _ _)
  by_cases jk : j = k
  · subst k; exact le_add_of_nonneg_right (pos _ _)
  simpa only [table,ite_eq_right ik,ite_eq_right ij,ite_eq_right jk] using hc.triangle i j k

theorem of_matrix {c : Table n} (hc : Metric c) : ∃ d : Vec n, IsMetric d ∧ table d = c := by
  refine ⟨Sym2.lift ⟨c,hc.1⟩,⟨?_,hc.2.2.2⟩,?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ i j => exact hc.2.1 i j
  · funext i j
    by_cases eq : i = j
    · subst j; simp [table,hc.2.2.1]
    · exact ite_eq_right eq

private theorem cut (x : Vec n) (S : Finset (Fin n)) :
    cutSum x S = ∑ i ∈ S, ∑ j ∈ Sᶜ, table x i j := by
  rw [cutSum_eq_pairSum, pairSum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact (ite_eq_right (show i ≠ j by rintro rfl; exact mem_compl.mp hj hi)).symm

private theorem offDiagonal (i : Fin n) (f : Fin n → ℝ) (h : f i = 0) :
    (∑ j ∈ ({i} : Finset (Fin n))ᶜ, f j) = ∑ j, f j := by
  simpa only [sum_singleton,h,zero_add] using (sum_add_sum_compl ({i} : Finset (Fin n)) f)

private theorem degree (x : Vec n) (i : Fin n) : cutSum x {i} = ∑ j, table x i j := by
  rw [cut,sum_singleton]
  exact offDiagonal i _ (ite_eq_left rfl)

theorem feasible (x : Vec n) (hx : x ∈ subtourLP n) : Subtour (table x) := by
  refine ⟨symm x,?_,fun _ => ite_eq_left rfl,fun i => (degree x i).symm.trans (hx.2.1 i),?_⟩
  · intro i j
    unfold table
    split
    · exact le_rfl
    · exact hx.1 _
  · intro S hS hV
    rw [← cut]
    exact hx.2.2 S hS hV

theorem of_subtour {x : Table n} (hx : Subtour x) :
    ∃ y ∈ subtourLP n, table y = x := by
  let y : Vec n := Sym2.lift ⟨x,hx.1⟩
  have eq : table y = x := by
    funext i j
    by_cases h : i = j
    · subst j; simp [table,hx.2.2.1]
    · exact ite_eq_right h
  refine ⟨y,⟨?_,?_,?_⟩,eq⟩
  · intro e
    induction e using Sym2.ind with
    | _ i j => exact hx.2.1 i j
  · intro i
    rw [degree,eq]
    exact hx.2.2.2.1 i
  · intro S hS hV
    rw [cut,eq]
    exact hx.2.2.2.2 S hS hV

theorem value (c x : Vec n) :
    lpCost c x = (∑ i, ∑ j, table c i j * table x i j) / 2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm,lpCost,← sum_cutSum_singleton (fun e => c e * x e)]
  refine sum_congr rfl fun i _ => ?_
  rw [degree]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j <;> simp [table,e]

theorem lp_eq (c : Vec n) : LP (table c) = lpOpt c := by
  unfold LP lpOpt
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,rfl⟩ := of_subtour hx
    exact ⟨y,hy,(value _ _).trans h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨table x,feasible x hx,(value _ _).symm.trans h⟩

private theorem next_city (hn : 3 ≤ n) (i : Fin n) : i ≠ finRotate n i := by
  cases n with
  | zero => omega
  | succ k =>
    intro eq
    have h := congrArg Fin.val eq
    rw [finRotate_apply, Fin.val_add_one] at h
    split at h
    · next he => rw [he, Fin.val_last] at h; omega
    · omega

theorem cycle_value (hn : 3 ≤ n) (c : Vec n) (σ : Equiv.Perm (Fin n)) :
    (∑ i, table c (σ i) (σ (finRotate n i))) = ∑ i, c s(σ i,σ (finRotate n i)) := by
  exact sum_congr rfl fun i _ => ite_eq_right (fun h => next_city hn i (σ.injective h))

theorem opt_eq (hn : 3 ≤ n) (c : Vec n) : OPT (table c) = tourOpt c := by
  unfold OPT tourOpt
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨v,w,hw,eq⟩ := Public.cyclic_walk hn c σ
    exact ⟨v,w,hw,eq.trans ((cycle_value hn c σ).symm.trans h)⟩
  · rintro ⟨v,w,hw,h⟩
    obtain ⟨σ,eq⟩ := Public.cyclic_of_walk c w hw
    exact ⟨σ,(cycle_value hn c σ).trans (eq.symm.trans h)⟩

theorem ratio_eq (sizes : Set ℕ) : Ratio sizes = integralityRatio sizes := by
  unfold Ratio integralityRatio
  apply congrArg sSup
  ext q
  constructor
  · rintro ⟨n,hs,hn,c,hc,hp,h⟩
    obtain ⟨d,hd,rfl⟩ := of_matrix hc
    rw [lp_eq] at hp h
    rw [opt_eq hn] at h
    exact ⟨n,hs,hn,d,hd,hp,h⟩
  · rintro ⟨n,hs,hn,c,hc,hp,h⟩
    exact ⟨n,hs,hn,table c,metric c hc,by rwa [lp_eq],by rwa [opt_eq hn,lp_eq]⟩

end Reservations.Statement
#print axioms Reservations.Statement.ratio_eq
