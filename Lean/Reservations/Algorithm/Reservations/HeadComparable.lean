import Reservations.HeadWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The comparable deficient side in Lemma `head:ancestor`

The flexible mass from a smaller set may grow by at most the capacity
of the difference when that smaller set does not split any opposite cell.
The corrected admissibility test ensures this for the two sides of the
witness. Laminarity then gives one side of the other cut with the bound
used in the proposal comparison.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 380000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region) (a b : Fin R.children.card)

local notation "𝕗" => portionAt (T := T) C L hc hK
local notation "𝕊" => active (T := T) hn C L hc hK root K R
local notation "𝕄" => lands (T := T) C L hc hK root
local notation "𝕂" => aboveKeep K R.P
local notation "𝕞" => amount (T := T) hn C L hc hK root 𝕂 R a b

private theorem pair_out {S A : Finset (Fin n)} (hd : Disjoint S A) :
    outMass x Aᶜ S = pairSum x S A := by
  unfold outMass
  rw [← sum_betweenEdges x hd]
  have he : betweenEdges S A =
      univ.filter fun e : Label n => ∃ u ∈ S, ∃ w, w ∉ Aᶜ ∧ s(u,w) = e := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      simp only [mem_betweenEdges_pair,mem_compl,not_not,mem_filter,mem_univ,true_and]
      constructor
      · rintro (⟨hp,hq⟩|⟨hq,hp⟩)
        · exact ⟨p,hp,q,hq,rfl⟩
        · exact ⟨q,hq,p,hp,Sym2.eq_swap⟩
      · rintro ⟨u,hU,w,hw,huw⟩
        rcases Sym2.eq_iff.mp huw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨hU,hw⟩
        · exact Or.inr ⟨hU,hw⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · obtain ⟨u,hU,w,hw,rfl⟩ := h
    have hne : u ≠ w := fun e => hw (mem_compl.mpr fun h => disjoint_left.mp hd hU (e ▸ h))
    exact ite_eq_left (show s(u,w) ∈ TSPGap.edgeFinset n by simp [TSPGap.edgeFinset,hne])
  · rfl

def opposite (i : Rows C) := sideOf (paidAdj C i.1) (!i.2)

/-- A subset of the live rows with all its opposite cells in A cannot
bring more mass into B than x(B,A). Both orientations of a link are considered. -/
theorem from_capacity_on {S : Finset (Rows C)} (hs : S ⊆ 𝕊)
    {B A : Finset (Fin n)} (hd : Disjoint B A) (ha : ∀ i ∈ S, opposite C i ⊆ A) :
    ∑ i ∈ S, 𝕄 i B ≤ pairSum x B A := by
  have hinj : Set.InjOn Prod.fst (↑S : Set (Rows C)) := by
    rintro ⟨j,t⟩ ht ⟨k,u⟩ hu h
    change j = k at h
    subst k
    cases t <;> cases u
    · rfl
    · exact (active_unique (T := T) hn C L hc hK root K R j ⟨hs hu,hs ht⟩).elim
    · exact (active_unique (T := T) hn C L hc hK root K R j ⟨hs ht,hs hu⟩).elim
    · rfl
  let g := fun j => linkOut (T := T) C L hc hK j Aᶜ B
  calc
    ∑ i ∈ S, 𝕄 i B ≤ ∑ i ∈ S, g i.1 := by
      refine sum_le_sum fun i hi => ?_
      have ho : Disjoint Aᶜ (opposite C i) :=
        disjoint_left.mpr fun _ h h' => (mem_compl.mp h) (ha i hi h')
      exact massIn_le_out (paidAdj C i.1) (clearedPor_le (T := T) C L hc hK root i.1)
        (fun e => ((C.fullPrescription T).links L hc hK).nn (Fin.castAdd _ i.1) e) root i.2 B ho
    _ = ∑ j ∈ S.image Prod.fst, g j := (sum_image hinj).symm
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      linkOut_nonneg (T := T) C L hc hK j Aᶜ B
    _ ≤ outMass x Aᶜ B := sum_linkOut_le (T := T) C L hc hK Aᶜ B
    _ = _ := pair_out hd

/-- A subset of the live rows with all its opposite cells in A cannot
bring more mass than x(R,A). Both orientations of a link are considered. -/
theorem from_capacity {S : Finset (Rows C)} (hs : S ⊆ 𝕊)
    {A : Finset (Fin n)} (hd : Disjoint R.P A) (ha : ∀ i ∈ S, opposite C i ⊆ A) :
    ∑ i ∈ S, 𝕄 i R.P ≤ pairSum x R.P A :=
  from_capacity_on (T := T) hn C L hc hK root K R hs hd ha

def directions (U : Finset (Fin n)) : Finset (Rows C) :=
  (flexDirs hn C 𝕗 root 𝕂 R.P R a b).filter fun i => opposite C i ⊆ U
local notation "𝕕" => directions (T := T) hn C L hc hK root K R a b

theorem dir_active (U : Finset (Fin n)) : 𝕕 U ⊆ 𝕊 := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).1).2.1⟩

theorem dir_mono {U V : Finset (Fin n)} (hu : U ⊆ V) : 𝕕 U ⊆ 𝕕 V := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hu⟩

theorem amount_eq (U : Finset (Fin n)) : 𝕞 U = ∑ i ∈ 𝕕 U, 𝕄 i R.P :=
  amount_original (T := T) hn C L hc hK root 𝕂 R a b U

theorem amount_mono {U V : Finset (Fin n)} (hu : U ⊆ V) : 𝕞 U ≤ 𝕞 V := by
  rw [amount_eq,amount_eq]
  refine sum_le_sum_of_subset_of_nonneg
    (dir_mono (T := T) hn C L hc hK root K R a b hu) ?_
  exact fun i _ _ => massIn_nonneg (paidAdj C i.1) (commonW_nonneg (T := T) C L hc hK root i.1)
    root i.2 R.P

/-- W is a union of whole opposite cells relative to the live links. -/
def respects (W : Finset (Fin n)) : Prop :=
  ∀ i ∈ 𝕊, opposite C i ⊆ W ∨ Disjoint (opposite C i) W

theorem difference {Q W : Finset (Fin n)} (hd : Disjoint R.P Q)
    (hr : respects (T := T) hn C L hc hK root K R W) (hW : W ⊆ Q) :
    𝕞 Q - 𝕞 W ≤ pairSum x R.P Q - pairSum x R.P W := by
  have hs : 𝕕 Q \ 𝕕 W ⊆ 𝕊 :=
    sdiff_subset.trans (dir_active (T := T) hn C L hc hK root K R a b Q)
  have hm : ∀ i ∈ 𝕕 Q \ 𝕕 W, opposite C i ⊆ Q \ W := by
    intro i hi
    obtain ⟨hq,hw⟩ := mem_sdiff.mp hi
    rcases hr i (hs hi) with hin|hout
    · exact (hw (mem_filter.mpr ⟨(mem_filter.mp hq).1,hin⟩)).elim
    · exact fun _ h => mem_sdiff.mpr ⟨(mem_filter.mp hq).2 h, disjoint_left.mp hout h⟩
  have bound := from_capacity (T := T) hn C L hc hK root K R hs (hd.mono_right sdiff_subset) hm
  rw [sum_sdiff_eq_sub (dir_mono (T := T) hn C L hc hK root K R a b hW)] at bound
  have hsum := Admissible.pair_two (x := x) R.P (disjoint_sdiff : Disjoint W (Q \ W))
  rw [union_sdiff_of_subset hW] at hsum
  rw [amount_eq,amount_eq]
  linarith only [bound,hsum]

theorem respects_both {I : Finset (Fin n)} (hi : admissible (d := d) hn root K R.P I) :
    respects (T := T) hn C L hc hK root K R I ∧
      respects (T := T) hn C L hc hK root K R (R.P ∪ I)ᶜ := by
  have split (i : Rows C) (h : i ∈ 𝕊) :
      opposite C i ⊆ I ∨ opposite C i ⊆ (R.P ∪ I)ᶜ :=
    hi.2.2 _ (sideOf_mem hn (paidAdj C i.1) (!i.2))
      (active_opp (T := T) hn C L hc hK root K R h).symm
  have hd : Disjoint I (R.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ h)
  exact ⟨fun i h => (split i h).imp_right (fun u => hd.symm.mono_left u),
    fun i h => (split i h).symm.imp_right (fun u => hd.mono_left u)⟩

private theorem comparable {D I J W : Finset (Fin n)}
    (hi : Disjoint I D) (hj : Disjoint J D) (h : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J)
    (hw : W = I ∨ W = (D ∪ I)ᶜ) :
    ∃ Q, (Q = J ∨ Q = (D ∪ J)ᶜ) ∧ Disjoint D Q ∧ (Q ⊆ W ∨ W ⊆ Q) := by
  have hy : Disjoint D (D ∪ J)ᶜ := disjoint_left.mpr fun _ hv hv' =>
    mem_compl.mp hv' (mem_union_left _ hv)
  rcases hw with rfl|rfl
  · rcases h with h|h|h
    · exact ⟨J,Or.inl rfl,hj.symm,Or.inr h⟩
    · exact ⟨J,Or.inl rfl,hj.symm,Or.inl h⟩
    · refine ⟨_,Or.inr rfl,hy,Or.inr ?_⟩
      exact fun _ u => mem_compl.mpr fun v =>
        (mem_union.mp v).elim (disjoint_left.mp hi u) (disjoint_left.mp h u)
  · rcases h with h|h|h
    · refine ⟨_,Or.inr rfl,hy,Or.inl ?_⟩
      exact fun _ u => mem_compl.mpr fun v => mem_compl.mp u (union_subset_union Subset.rfl h v)
    · refine ⟨_,Or.inr rfl,hy,Or.inr ?_⟩
      exact fun _ u => mem_compl.mpr fun v => mem_compl.mp u (union_subset_union Subset.rfl h v)
    · refine ⟨J,Or.inl rfl,hj.symm,Or.inl ?_⟩
      exact fun _ u => mem_compl.mpr fun v =>
        (mem_union.mp v).elim (disjoint_left.mp hj u) (disjoint_left.mp h.symm u)

/-- The comparable-side inequality at the ancestor for any other side J. -/
theorem comparable_bound (hr : root ∉ R.P) (he : cutSum x R.P ≤ 4)
    {I J : Finset (Fin n)} (hi : admissible (d := d) hn root K R.P I)
    (hw : shortfall (x := x) R.P (𝕞) I) (hj : Admissible.Side x R.P root J) :
    ∃ Q, (Q = J ∨ Q = (R.P ∪ J)ᶜ) ∧
      𝕞 Q ≤ max ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) := by
  obtain ⟨W,hW,hm⟩ := deficient_of_shortfall hx hr hi.1 hw
  obtain ⟨Q,hQ,hd,hcQ⟩ := comparable hi.1.off hj.off
    (Admissible.laminar hx hr he hi.1 hj) hW
  refine ⟨Q,hQ,?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hm
  rcases hcQ with hs|hs
  · exact le_max_of_le_left ((amount_mono (T := T) hn C L hc hK root K R a b hs).trans h1.le)
  · apply le_max_of_le_right
    have hb := respects_both (T := T) hn C L hc hK root K R hi
    have hp : respects (T := T) hn C L hc hK root K R W := by
      rcases hW with rfl|rfl
      · exact hb.1
      · exact hb.2
    linarith only [h2,difference (T := T) hn C L hc hK root K R a b hd hp hs]

end Reservations.Laminar.HeadTripod.Witness
