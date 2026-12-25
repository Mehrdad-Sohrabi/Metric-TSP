import CloudFlexSetup
import CloudFlexChoiceTime
import Reservations.SiteHeadRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The proposal weights use the site chain, whose rule assigns
negative one to removed children. This differs from the live sweep
at cells with no positive surviving child, so we build both chains. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 6400

def siteRank (_priority removed : Bool) (u : ℚ) := if removed then -1 else u

def siteScore (n : ℕ) (M : Priority) (F : Shares) (U : Cell) : ℚ :=
  siteRank M.1 (omitted n M.2 U) (mass n F U)

def siteWinners (n : ℕ) (M : Priority) (F : Shares) (L : Cells) : Cells :=
  L.filter fun U => (L.filter fun V => decide (siteScore n M F U < siteScore n M F V)).isEmpty

def siteChild (n : ℕ) (M : Priority) (F : Shares) (p : Menu) :=
  (siteWinners n M F p.2).headD p.1

def siteTransitions (n : ℕ) (M : Priority) (F : Shares) (J : Atlas) :=
  J.map fun p => (p.1,siteChild n M F p)

theorem siteWinner_iff (n : ℕ) (M : Priority) (F : Shares) (L : Cells) (U : Cell) :
    U ∈ siteWinners n M F L ↔ U ∈ L ∧ ∀ V ∈ L, siteScore n M F V ≤ siteScore n M F U := by
  simp only [siteWinners,List.mem_filter,List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,
    not_lt]

theorem siteChild_max (n : ℕ) (M : Priority) (F : Shares) (p : Menu)
    (hp : p.2 ≠ []) :
    siteChild n M F p ∈ p.2 ∧ ∀ V ∈ p.2, siteScore n M F V ≤ siteScore n M F (siteChild n M F p) := by
  have hne : p.2.toFinset.Nonempty := by
    obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ hp
    exact ⟨U,List.mem_toFinset.mpr hU⟩
  obtain ⟨U,hU,hmax⟩ := p.2.toFinset.exists_max_image (siteScore n M F) hne
  have hu : U ∈ siteWinners n M F p.2 := (siteWinner_iff ..).mpr
    ⟨List.mem_toFinset.mp hU,fun V hv => hmax V (List.mem_toFinset.mpr hv)⟩
  apply (siteWinner_iff ..).mp
  unfold siteChild
  cases h : siteWinners n M F p.2 with
  | nil => rw [h] at hu; exact (List.not_mem_nil hu).elim
  | cons a l => exact List.mem_cons_self ..

theorem siteChild_leaf (n : ℕ) (M : Priority) (F : Shares) (p : Menu) (h : p.2 = []) :
    siteChild n M F p = p.1 := by
  rw [siteChild,h]
  rfl

noncomputable section
theorem site_score_eq {n : ℕ} {M : Priority} {Z : Finset (Finset (Fin n))}
    (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B) (F : Shares) (U : Cell) :
    (siteScore n M F U : ℝ) = if members n U ∈ Z then -1 else amountAt n F (members n U) := by
  simp only [siteScore,siteRank,hz,omitted_iff,← mass_eq]
  split_ifs <;> simp

variable {n : ℕ} {L : Laminar.Family n} {w : Finset (Fin n) → ℝ}
    {q p : L.Node} {a : Menu} {M : Priority} {F : Shares} {J : Atlas}

def SiteRatedBelow (L : Laminar.Family n) (p : L.Node) (w : Finset (Fin n) → ℝ)
    (M : Priority) (F : Shares) : Prop :=
  ∀ U, members n U ⊆ p.val → (siteScore n M F U : ℝ) = w (members n U)

theorem child_rate (h : ListsChildren L q a)
    (hscore : SiteRatedBelow L p w M F) (hq : q ≤ p) {U : Cell} (hu : U ∈ a.2) :
    (siteScore n M F U : ℝ) = w (members n U) := by
  obtain ⟨i,hi,he⟩ := h.listed U hu
  apply hscore
  rw [he]
  exact L.le_iff.mp (((L.mem_children.mp hi).1).le.trans hq)

theorem siteChild_spec (h : ListsChildren L q a)
    (hscore : SiteRatedBelow L p w M F) (hq : q ≤ p)
    (tie : (∃ i ∈ L.children q, i ≠ L.freeNext w q ∧ w i.val = w (L.freeNext w q).val) →
      ∃ Z U W, a.2 = Z ++ U :: W ∧ members n U = (L.freeNext w q).val ∧
        ∀ v ∈ Z, w (members n v) < w (L.freeNext w q).val) :
    members n (siteChild n M F a) = (L.freeNext w q).val := by
  by_cases hc : (L.children q).Nonempty
  · have hw := Laminar.Family.freeNext_child (w:=w) hc
    obtain ⟨U,hU,eU⟩ := h.complete _ hw
    have hne : a.2 ≠ [] := List.ne_nil_of_mem hU
    obtain ⟨hchosen,hmax⟩ := siteChild_max n M F a hne
    obtain ⟨i,hi,ei⟩ := h.listed _ hchosen
    by_cases e : i = L.freeNext w q
    · exact ei.trans (congrArg Subtype.val e)
    have hgt := (Rat.cast_le (K:=ℝ)).mpr (hmax U hU)
    rw [child_rate h hscore hq hU,child_rate h hscore hq hchosen,ei,eU] at hgt
    have hle := Laminar.Family.freeNext_max (w:=w) hc i hi
    obtain ⟨Y,z,Z,hz,ez,hY⟩ := tie ⟨i,hi,e,le_antisymm hle hgt⟩
    have hfirst : z ∈ siteWinners n M F a.2 := by
      have hz' : z ∈ a.2 := by rw [hz]; simp
      refine (siteWinner_iff ..).mpr ⟨hz',fun v hv => ?_⟩
      obtain ⟨j,hj,ej⟩ := h.listed v hv
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [child_rate h hscore hq hv,child_rate h hscore hq hz',ej,ez]
      exact Laminar.Family.freeNext_max hc j hj
    have htest : (a.2.filter fun v => decide (siteScore n M F z < siteScore n M F v)).isEmpty = true := by
      simpa only [List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,not_lt]
        using ((siteWinner_iff ..).mp hfirst).2
    let best := fun v => (a.2.filter fun u => decide (siteScore n M F v < siteScore n M F u)).isEmpty
    have noBest : Y.filter best = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv hb
      have vh : v ∈ a.2 := by rw [hz]; simp [hv]
      have hw' : v ∈ siteWinners n M F a.2 := List.mem_filter.mpr ⟨vh,hb⟩
      have hg := (Rat.cast_le (K:=ℝ)).mpr (((siteWinner_iff ..).mp hw').2 U hU)
      rw [child_rate h hscore hq hU,child_rate h hscore hq vh,eU] at hg
      exact (hY v hv).not_ge hg
    have ht : best z = true := htest
    change members n ((a.2.filter best).headD a.1) = _
    rw [hz,List.filter_append,noBest,List.nil_append,List.filter_cons,if_pos ht]
    exact ez
  · have hempty : a.2 = [] := by
      by_contra hne
      obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨i,hi,_⟩ := h.listed _ hU
      exact hc ⟨i,hi⟩
    rw [siteChild_leaf _ _ _ _ hempty,h.source,Laminar.Family.freeNext,dif_neg hc]

theorem siteTransitions_spec (h : ListedBelow L p J) (hs : SiteRatedBelow L p w M F)
    (ht : HonorsTies L p w J) : NextFor L w p (siteTransitions n M F J) := by
  intro q hq
  obtain ⟨⟨a,ha,he⟩,hv⟩ := h q hq
  refine ⟨⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,he⟩,?_⟩
  intro v vv ev
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp vv
  exact siteChild_spec (hv b hb ev) hs hq (ht q hq b hb ev)

end

section
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encPair encList mass contained
theorem siteRank_poly :
    ComputableInPolyTime (fun p : (Bool × Bool) × ℚ => siteRank p.1.1 p.1.2 p.2)
      (encPair (encPair encBool encBool) encRat) encRat := by
  exact ComputableInPolyTime.ite (fst (encPair encBool encBool) encRat).snd' (const (-1))
    (snd (encPair encBool encBool) encRat)

attribute [local irreducible] siteRank omitted

theorem siteScore_poly :
    ComputableInPolyTime (fun p : ScoreInput => siteScore p.1.1.1 p.1.1.2 p.1.2 p.2)
      scoreInputCode encRat := by
  have hp := fst scoresCode nodeCode
  have hu := snd scoresCode nodeCode
  have hq := hp.fst'.fst'.prod hu
  have hm := hp.fst'.snd'
  have ho := omitted_poly.comp (hq.prod hm.snd')
  exact siteRank_poly.comp ((hm.fst'.prod ho).prod (mass_poly.comp (hq.prod hp.snd')))

attribute [local irreducible] siteScore

theorem siteWinners_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Cells => siteWinners p.1.1.1 p.1.1.2 p.1.2 p.2)
      winnerCode nodesCode := by
  have hp := fst scoreInputCode nodeCode
  have hq := snd scoreInputCode nodeCode
  have hlt := rat_lt' (siteScore_poly.comp hp) (siteScore_poly.comp (hp.fst'.prod hq))
  have hL := fst winnerCode nodeCode
  have hU := snd winnerCode nodeCode
  have hfs := filterWith hlt (hL.fst'.prod hU) hL.snd'
  exact filterWith ((listIsEmpty' nodeCode).comp hfs) id' (snd scoresCode nodesCode)

attribute [local irreducible] siteWinners

theorem siteChild_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Menu => siteChild p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair scoresCode menuCode) nodeCode := by
  have hp := fst scoresCode menuCode
  have hv := snd scoresCode menuCode
  exact listHeadDWithInput (siteWinners_poly.comp (hp.prod hv.snd')) hv.fst'

theorem siteTransitions_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Atlas => siteTransitions p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair scoresCode atlasCode) stepsCode :=
  mapWith ((snd scoresCode menuCode).fst'.prod siteChild_poly)
    (fst scoresCode atlasCode) (snd scoresCode atlasCode)
end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.siteTransitions_spec
#print axioms Reservations.Paper.Proposals.Site.siteTransitions_poly
