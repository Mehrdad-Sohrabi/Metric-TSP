import Reservations.WallLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The first discrepancy between a largest-share chain and one
that excludes removed children. A discrepancy with nonzero loss
requires a removed maximizer, even when the choice of a tied
maximizer is unspecified. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

section Choice
variable {ι : Type} (s : Finset ι) (h : s.Nonempty) (m f : ι → ℝ)
  (removed : ι → Prop)

private theorem same_choice {p q : ι → Prop} (a : ∃ i, p i) (b : ∃ i, q i)
    (e : ∀ i, p i ↔ q i) : a.choose = b.choose := by
  have eq : p = q := funext fun i => propext (e i)
  subst q
  rfl

theorem filtered_choice (nn : ∀ i, 0 ≤ m i)
    (drop : ∀ i, f i = if removed i then -1 else m i)
    (ne : (s.exists_max_image f h).choose ≠ (s.exists_max_image m h).choose) :
    ∃ i ∈ s, removed i ∧ ∀ j ∈ s, m j ≤ m i := by
  by_contra no
  have good (i) (hi : i ∈ s) (best : ∀ j ∈ s, m j ≤ m i) : ¬ removed i :=
    fun bad => no ⟨i,hi,bad,best⟩
  have le i : f i ≤ m i := by
    rw [drop]
    split
    · exact (by norm_num : (-1:ℝ) ≤ 0).trans (nn i)
    exact le_rfl
  apply ne
  apply same_choice
  intro i
  constructor
  · rintro ⟨hi,win⟩
    obtain ⟨j,hj,maxj⟩ := s.exists_max_image m h
    have best := win j hj
    rw [drop j,if_neg (good j hj maxj)] at best
    exact ⟨hi,fun k hk => (maxj k hk).trans (best.trans (le i))⟩
  rintro ⟨hi,win⟩
  refine ⟨hi,fun j hj => ?_⟩
  rw [drop i,if_neg (good i hi win)]
  exact (le j).trans (win j hj)

end Choice

section Chain
variable {n : ℕ} {N : Family n} {K : Piece n → Prop} (single : ∀ v, K {v})
  (p : N.Node) (m f : Piece n → ℝ) (R : Finset (Piece n))

include single in
theorem before_end (i : ℕ) (hi : i ≤ p.val.card) :
    N.chain K f p ≤ N.chainSeq K f p i := by
  have anti : Antitone (N.chainSeq K f p) := antitone_nat_of_succ_le fun j => by
    rw [Family.chainSeq_succ]
    exact Family.chainNext_le single _
  exact anti hi

private theorem choice_of_decision {p : Prop} {i j : Decidable p} {x y : ℝ} :
    @ite ℝ p i x y = @ite ℝ p j x y := by
  rw [Subsingleton.elim i j]

include single in
theorem first_switch (nn : ∀ U, 0 ≤ m U)
    (drop : ∀ U, f U = if U ∈ R then -1 else m U)
    (ne : N.chain K f p ≠ N.chain K m p) :
    ∃ k < p.val.card,
      (∀ i ≤ k, N.chainSeq K f p i = N.chainSeq K m p i ∧ ¬ K (N.chainSeq K f p i).val) ∧
      N.chainSeq K f p (k+1) ≠ N.chainSeq K m p (k+1) ∧
      ∃ U ∈ N.children (N.chainSeq K f p k), U.val ∈ R ∧
        m (N.chainSeq K f p (k+1)).val ≤ m U.val ∧
        m U.val = m (N.chainSeq K m p (k+1)).val := by
  let bad := fun i => N.chainSeq K f p i ≠ N.chainSeq K m p i
  have ex : ∃ i, bad i := ⟨p.val.card,ne⟩
  have last : Nat.find ex ≤ p.val.card := Nat.find_min' ex ne
  have first : bad (Nat.find ex) := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := fun eq => (eq ▸ first : bad 0) rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [hk] at first last
  have prior (i) (hi : i ≤ k) :
      N.chainSeq K f p i = N.chainSeq K m p i ∧ ¬ K (N.chainSeq K f p i).val := by
    have eq : N.chainSeq K f p i = N.chainSeq K m p i :=
      not_not.mp (Nat.find_min ex (by omega : i < Nat.find ex))
    refine ⟨eq,fun kept => ne ?_⟩
    have other : K (N.chainSeq K m p i).val := by rwa [← eq]
    exact (Family.chain_eq_of_keep single kept).trans
      (eq.trans (Family.chain_eq_of_keep single other).symm)
  refine ⟨k,last,prior,first,?_⟩
  obtain ⟨same,off⟩ := prior k le_rfl
  let P := N.chainSeq K f p k
  have hc : (N.children P).Nonempty := Family.children_nonempty_of single off
  have sw : N.chainSeq K f p (k+1) =
      (N.firstMax f hc) := by
    rw [Family.chainSeq_succ,Family.chainNext,if_neg off,dif_pos hc]
  have raw : N.chainSeq K m p (k+1) =
      (N.firstMax m hc) := by
    rw [Family.chainSeq_succ,← same,Family.chainNext,if_neg off,dif_pos hc]
  unfold bad at first
  rw [sw,raw] at first ⊢
  obtain ⟨U,hU,rem,best⟩ := N.firstMax_filtered m hc f
    (fun U => U ∈ R) nn (fun U => (drop U).trans choice_of_decision) first
  have hs := (N.firstMax_spec f hc).1
  have hw := (N.firstMax_spec m hc)
  exact ⟨U,hU,rem,best _ hs,le_antisymm (hw.2 _ hU) (best _ hw.1)⟩

end Chain
end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.first_switch
