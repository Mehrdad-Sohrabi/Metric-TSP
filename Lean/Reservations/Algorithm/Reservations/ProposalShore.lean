import Reservations.ProposalFactor
import Reservations.ProposalRateRegion
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Instantiating the small calculation with actual witness cuts
This step extracts the two shifts X and Y and the available amount of
witness mass from the LP. No numerical hypotheses on the sampled rates
are introduced beyond the ones proved by conditional sampling.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Finset TSPGap Exchange Admissible
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 5200

variable {n : ℕ}
def physical (x : Vec n) (P I C U : Shore n) (p : Rate) : Pole :=
  ⟨ex x U, outside x P U, pairSum x U I, pairSum x U (I ∩ C),p⟩

structure Cell (x : Vec n) (r : Fin n) (P I U V : Shore n) : Prop where
  free : r ∉ P
  side : Admissible.Side x P r I
  cap : ex x P ≤ 0.24
  left : U ⊆ P
  right : V ⊆ P
  une : U.Nonempty
  vne : V.Nonempty
  sep : Disjoint U V

variable {x : Vec n} {P I C U V : Shore n} {r : Fin n}
  (hx : x ∈ subtourLP n) (G : Cell x r P I U V)

theorem Cell.swap (G : Cell x r P I U V) : Cell x r P I V U :=
  ⟨G.free,G.side,G.cap,G.right,G.left,G.vne,G.une,G.sep.symm⟩

include G in
theorem Cell.ne : P.Nonempty := G.une.mono G.left

include G hx in
theorem Cell.e0 : 0 ≤ ex x P := sub_nonneg.mpr (cut_ge hx G.ne G.free)

include G hx in
theorem Cell.a0 : 0 ≤ ex x I := sub_nonneg.mpr (cut_ge hx G.side.ne G.side.root)

include G hx in
theorem Cell.j0 : 0 ≤ ex x (P ∪ I) := sub_nonneg.mpr
  (cut_ge hx (G.ne.mono subset_union_left) (r:=r) fun h => (mem_union.mp h).elim G.free G.side.root)

include G in
theorem Cell.witness : ex x I + ex x (P ∪ I) ≤ ex x P := by
  have h := missing_eq (x:=x) G.side.off
  rw [missing,cutSum_compl] at h
  unfold ex
  linarith only [h,G.side.small]

include hx G in
theorem Cell.price_b : outside x P U ≤ 1 + (ex x P + ex x U)/2 := by
  have hd : Disjoint U Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (G.left h)
  have hw : U ∪ Pᶜ = (P \ U)ᶜ := by ext; simp only [mem_union,mem_compl,mem_sdiff]; tauto
  have h := cutSum_add_cutSum_of_disjoint x hd
  rw [hw,cutSum_compl,cutSum_compl] at h
  have hne : (P \ U).Nonempty := G.vne.mono fun _ hv =>
    mem_sdiff.mpr ⟨G.right hv,disjoint_left.mp G.sep.symm hv⟩
  have h' := cut_ge hx hne (r:=r) (fun h' => G.free (mem_sdiff.mp h').1)
  unfold outside ex
  linarith only [h,h']

include G in
theorem Cell.broke : outside x P U - pairSum x U I = outside x (P ∪ I) U := by
  have hd : Disjoint I (P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ h)
  unfold outside
  rw [compl_side G.side.off.symm,union_comm I P,pairSum_union_right x U hd]
  ring

include G in
theorem Cell.X : pairSum x P I = 1+(ex x P+ex x I-ex x (P ∪ I))/2 := by
  unfold ex
  linarith only [cutSum_add_cutSum_of_disjoint x G.side.off.symm]

include G in
theorem Cell.Y : outside x (P ∪ I) P = 1+(ex x P+ex x (P ∪ I)-ex x I)/2 := by
  have hd : Disjoint I (P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ h)
  have hc := cutSum_eq_pairSum x P
  rw [compl_side G.side.off.symm,union_comm I P,pairSum_union_right x P hd] at hc
  have eq := G.X
  unfold outside ex at *
  linarith only [eq,hc]

include hx G in
theorem Cell.pole {p : Rate} (hp : PoleBounds x P I U p) (C : Shore n) :
    PoleOK (ex x P) (ex x (P ∪ I)) (physical x P I C U p) := by
  refine ⟨sub_nonneg.mpr (cut_ge hx G.une (r:=r) (fun h => G.free (G.left h))),
    G.price_b hx,sub_nonneg.mpr (pair_mono hx U inter_subset_left),
    sub_nonneg.mpr hp.link_upper,hp.link_nn,hp.mass_nn,?_,hp.inside_lower,?_⟩
  · change p.mass ≤ _
    linarith only [hp.mass_upper,G.Y,G.a0 hx,G.witness]
  change outside x P U - pairSum x U I - _ ≤ _
  rw [G.broke]
  exact hp.mass_lower

include hx G in
theorem Cell.both_amounts (A : Shore n) : pairSum x U A + pairSum x V A ≤ pairSum x P A := by
  rw [← pairSum_union_left _ _ G.sep,pairSum_comm,pairSum_comm x P]
  exact pair_mono hx _ (union_subset G.left G.right)

theorem witness_loss (x : Vec n) (I C U : Shore n) :
    pairSum x U I - pairSum x U (I ∩ C) = pairSum x U (I \ C) := by
  have hd : Disjoint (I \ C) (I ∩ C) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have h := pairSum_union_right x U hd
  rw [sdiff_union_inter] at h
  linarith only [h]

include hx G in
theorem Cell.input {p q : Rate} {s u : ℝ} (R : Rates x P I C U V s p q)
    (hu : u ≤ 1/2)
    (elig : 0 < t (ex x P) u (physical x P I C U p) (physical x P I C V q))
    (leak : pairSum x P (I \ C) ≤ 1.5*ex x I) :
    Input (ex x P) (ex x I) (ex x (P ∪ I)) u (pairSum x P (I \ C))
      (physical x P I C U p) (physical x P I C V q) := by
  refine ⟨G.e0 hx,G.cap,G.a0 hx,G.j0 hx,G.witness,hu,elig,
    G.pole hx R.left _,G.swap.pole hx R.right _,leak,?_,R.links,?_,?_,?_⟩
  · dsimp only [Pole.lost,physical]
    rw [witness_loss,witness_loss]
    exact G.both_amounts hx _
  · dsimp only [Pole.y,physical]
    rw [G.broke,G.swap.broke]
    exact R.exits
  · exact (G.both_amounts hx _).trans_eq G.X
  dsimp only [Pole.y,physical]
  rw [G.broke,G.swap.broke]
  exact (G.both_amounts hx _).trans_eq G.Y

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.Cell.input
