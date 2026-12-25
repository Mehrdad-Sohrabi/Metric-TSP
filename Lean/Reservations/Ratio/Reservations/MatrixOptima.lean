import Reservations.MatrixRatio

/-!
# Both infima in the public matrix statement are minima

The off-diagonal upper bounds follow from two-city cuts. The lower
and upper bounds together give a compact set of feasible tables.
-/

noncomputable section
namespace Reservations.Statement
open Finset TSPGap RecursiveTSP
variable {n : ℕ}

theorem upper (hn : 3 ≤ n) {x : Table n} (hx : Subtour x) (i j : Fin n) :
    x i j ≤ 1 := by
  by_cases ne : i = j
  · subst j; rw [hx.2.2.1]; norm_num
  let S : Finset (Fin n) := {i,j}
  have hp : S ≠ univ := by
    have hs : S.card = 2 := card_pair ne
    intro eq
    rw [eq,card_univ,Fintype.card_fin] at hs
    omega
  have c := hx.2.2.2.2 S (insert_nonempty _ _) hp
  have a := sum_add_sum_compl S (x i)
  have b := sum_add_sum_compl S (x j)
  rw [hx.2.2.2.1] at a b
  simp only [S,sum_pair ne,hx.2.2.1,hx.1 j i] at a b c
  linarith

theorem compact (hn : 3 ≤ n) : IsCompact {x : Table n | Subtour x} := by
  have box : IsCompact {x : Table n | ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have coord (i j : Fin n) : Continuous (fun x : Table n => x i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine box.of_isClosed_subset ?_ fun x hx i j => ⟨hx.2.1 i j, upper hn hx i j⟩
  simp only [Subtour,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (coord i j) (coord j i)) ?_
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (coord i j)) ?_
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (coord i i) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_eq (continuous_finsetSum _ fun j _ => coord i j) continuous_const) ?_
  exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => coord i j)

theorem lp_minimum (hn : 3 ≤ n) (c : Table n) :
    ∃ x : Table n, Subtour x ∧ (∑ i, ∑ j, c i j * x i j) / 2 = LP c := by
  let f := fun x : Table n => (∑ i, ∑ j, c i j * x i j) / 2
  have cont : Continuous f := by
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))).div_const _
  obtain ⟨_,x,hx,_⟩ := lp_nonempty hn (0 : Vec n)
  obtain ⟨y,hy,b⟩ := (compact hn).exists_isMinOn ⟨table x,feasible x hx⟩ cont.continuousOn
  refine ⟨y,hy,?_⟩
  have least : IsLeast (f '' {x : Table n | Subtour x}) (f y) := by
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact b hz
  exact least.csInf_eq.symm

theorem tour_minimum (c : Table n) :
    ∃ σ : Equiv.Perm (Fin n), (∑ i, c (σ i) (σ (finRotate n i))) = OPT c := by
  let f := fun σ : Equiv.Perm (Fin n) => ∑ i, c (σ i) (σ (finRotate n i))
  obtain ⟨σ,_,b⟩ := exists_min_image univ f univ_nonempty
  have least : IsLeast (Set.range f) (f σ) := by
    refine ⟨⟨σ,rfl⟩,?_⟩
    rintro _ ⟨τ,rfl⟩
    exact b τ (mem_univ _)
  exact ⟨σ,least.csInf_eq.symm⟩

end Reservations.Statement
#print axioms Reservations.Statement.lp_minimum
#print axioms Reservations.Statement.tour_minimum
