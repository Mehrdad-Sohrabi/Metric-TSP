import Reservations.PrimaryLocalPrior

/-!
# From physical events to the checked high panel
Both triple exclusions are applied pointwise. The test at the
other owner is used only in the strict case.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 4800000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    {P : ResidualPair D (row q)} {x : Mask A} {s : J → Bool} {cert special cut : Bool}

theorem parity₁ (p w b : Bool) (h : Even (pop (!p) + pop w + pop b)) : (!p) = (w != b) := by
  cases p <;> cases w <;> cases b <;> first | rfl | norm_num [pop] at h
theorem parity₂ (p w g : Bool) (h : Even (pop (!p) + pop (!w) + pop g)) : (!p) = (w == g) := by
  cases p <;> cases w <;> cases g <;> first | rfl | norm_num [pop] at h

structure Gate (P : ResidualPair D (row q)) (cert special cut : Bool) : Prop where
  zero : cert = true → ¬D.Represented (D.mark q.k)
  low : special = true → D.mark q.i = D.value P.k P.d + D.value P.z P.f
  owned : special = true → ∃ y, D.mark y = row q
  enabled : (∃ y, D.mark y = row q) → cut = true

def occurs (P : ResidualPair D (row q)) (cert special cut : Bool) (x : Mask A) (s : J → Bool) :=
  accepted cert special cut (x (D.value P.k P.d)) (x (D.value P.t P.e)) (x (D.mark P.t))
    (x (D.value P.z P.f)) (x (D.mark P.z)) (x (D.mark q.i))
    (decide (s q.k = q.c)) (decide (s q.i = q.b)) (decide (s P.k = P.d))
    (decide (s P.t = P.e)) (decide (s P.z = P.f))

theorem model_of (hp : x (D.value q.k q.c) = x (row q))
    (ha : x (D.value q.i q.b) = x (row q))
    (h : occurs P cert special cut x s = true) : model P cert special cut x s = 1 := by
  rw [model,ite_eq_left hp,ite_eq_left ha,hits]
  split
  · exact Nat.cast_one
  next hn => exact (hn h).elim

theorem bool_neg {b : Bool} (h : b ≠ true) : (!b) = true := by cases b <;> simp_all

theorem active_test (Z : D.Family) (q : D.SinglePair j)
    (h : preliminary Z q x s) : x (D.mark q.k) = 0 := by
  rcases h.2 with h|⟨B,h⟩
  · exact h.1.1
  exact h.1

def oppositeTest (P : ResidualPair D (row q)) (x : Mask A) (s : J → Bool) : Prop :=
  openTriple Z q P.k P.t P.d P.e x s ∨ openTriple Z q P.k P.z (!P.d) P.f x s

theorem preliminary_split (hh : D.Distinct) (P : ResidualPair D (row q))
    (ev : preliminary Z q x s) : cutOwner Z q x s ∨ oppositeTest (Z:=Z) P x s := by
  rcases ev.2 with h|⟨B,h⟩
  · exact .inl h
  rcases P.cases_pair hh B with rfl|rfl
  · exact .inr (.inl h)
  exact .inr (.inr h)

theorem blocked₁ (lt : D.ht P.k < D.ht q.i)
    (G : Gate P cert special cut) (ev : oppositeTest (Z:=Z) P x s)
    (hc : cert = true) (np : s q.k = q.c) (ha : x (D.mark q.i) = 0) (na : s q.i ≠ q.b) :
    False := by
  rcases ev with left|right
  · exact neg_pays (B:=P.first) lt left (G.zero hc) np ha na
  exact neg_pays (B:=P.second) lt right (G.zero hc) np ha na

theorem blocked₂ (hh : D.Distinct) (rest : D.ChildRestriction)
    (G : Gate P cert special cut) (ev : oppositeTest (Z:=Z) P x s)
    (hs : special = true) (nz : x (D.value P.k P.d) + x (D.value P.t P.e) ≠ 0)
    (hc : x (D.mark P.t) = 0) (hf : x (D.mark P.z) = 0)
    (same : decide (s P.t = P.e) = decide (s P.z = P.f)) : False := by
  have ne : x (D.value P.k P.d) ≠ x (D.value P.t P.e) :=
    fun e => nz (by rw [e,double_zero])
  have h (active : x (D.mark P.k) = 0) (b : Bool) :=
    P.rule_three_funded hh Z rest (G.low hs) (G.owned hs) x s active hc hf same ne b
  rcases ev with a|a <;> exact a.2.2.2.2.2.1 (h a.2.1 _)

theorem accepted_event (hh : D.Distinct) (rest : D.ChildRestriction)
    (lt : D.ht P.k < D.ht q.i) (G : Gate P cert special cut)
    (hz : Z j = .single q) (ev : preliminary Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    occurs P cert special cut x s = true := by
  have hrow : x (row q) = x (D.value P.k P.d) + x (D.value P.t P.e) :=
    (congrArg x P.left).trans (map_add _ _ _)
  have act := active_test Z q ev
  unfold occurs accepted
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => ev.1 ?_),Bool.or_eq_true_iff.mpr ?_⟩
  · rw [hz]
    exact owner_paid q x s (hp.trans hrow) (ha.trans hrow) act cover
  rcases preliminary_split hh P ev with ⟨pc,y,owner,off⟩|h
  · have mark : x (row q) = 0 := by
      have e := pc.2.1
      rw [←D.mark_partner,map_add,act,add_zero] at e
      exact hp.symm.trans e
    have sign : s q.k ≠ q.c := fun he => (show ∀ b : Bool, b ≠ !b by decide) q.c (he.symm.trans pc.2.2)
    left
    refine Bool.and_eq_true_iff.mpr ⟨?_,bool_neg (fun e => off (double_paid hh Z P owner.symm x s e))⟩
    simp [G.enabled ⟨y,owner.symm⟩,←hrow,mark,sign]
  right
  refine Bool.and_eq_true_iff.mpr ⟨?_,bool_neg ?_⟩
  · have mk : x (D.mark P.k) = 0 := h.elim (fun h => h.2.1) (fun h => h.2.1)
    rw [P.owner,map_add] at mk
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true mk,Bool.or_eq_true_iff.mpr ?_⟩
    rcases h with h|h
    · have sg := h.2.2.2.1
      unfold evenSigns at sg
      rw [flip_flag] at sg
      exact .inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.2.1,beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩)
    have sg := h.2.2.2.1
    unfold evenSigns at sg
    rw [flip_flag,flip_flag] at sg
    exact .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.2.1,beq_iff_eq.mpr (parity₂ _ _ _ sg)⟩)
  intro blocked
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,beq_iff_eq] at blocked
  rcases blocked with ⟨⟨⟨hc,np⟩,m⟩,na⟩|⟨⟨⟨⟨hs,nz⟩,hc⟩,hf⟩,same⟩
  · exact blocked₁ lt G h hc np m na
  exact blocked₂ hh rest G h hs nz hc hf same

#print axioms accepted_event
end Reservations.Selection.System.Transfer.UpperPanel
