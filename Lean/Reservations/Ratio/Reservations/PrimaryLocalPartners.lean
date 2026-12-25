import Reservations.PrimaryLocalLow

/-!
# Low double residual when the lower slot is a partner (§13)

The mate of the lower slot must equal C or F. Exchange the two
representations so that it is C. Then X=C+H, D₀=H and U=H on
the active owner events. There are only four independent signs.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Mate
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {x : Mask A} {s : J → Bool}
    (P : ResidualPair D (row q)) (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k)
    (same : q.i = P.t) (bit : q.b = !P.e)

include hh lt in
theorem choose_side (h : paired q) :
    ∃ S : ResidualPair D (row q), D.ht q.i < D.ht S.k ∧ q.i = S.t ∧ q.b = !S.e := by
  obtain ⟨k,b,e⟩ := h
  have r : row q = D.value k b + D.value q.i (!q.b) := by
    rw [row,←e,←D.mark_partner]
    calc
      _ = D.mark q.k + D.value q.i q.b + (D.mark q.i + D.mark q.i) := by rw [double_zero,add_zero]
      _ = _ := by ac_rfl
  have eq : D.value k b = D.value P.k P.d + (D.value P.t P.e + D.value q.i (!q.b)) :=
    (cancel_right r).symm.trans (by
      conv => lhs; lhs; rw [P.left]
      rw [add_assoc])
  have top : D.Top (D.ht P.k) (D.value k b) := by
    rw [eq]
    exact top_add_below (D.top _ _) (D.below_add (below_of_top_lt (D.top _ _) P.tk)
      (below_of_top_lt (D.top _ _) lt))
  have idk := D.inj (D.unique_top (D.top _ _) top)
  rw [idk] at r
  by_cases he : b = P.d
  · rw [he] at r
    obtain ⟨a,d⟩ := D.slot_unique hh (add_left_cancel (r.symm.trans P.left))
    exact ⟨P,lt,a,by rw [←d,Bool.not_not]⟩
  rw [bool_neP he] at r
  obtain ⟨a,d⟩ := D.slot_unique hh (add_left_cancel (r.symm.trans P.right))
  exact ⟨P.swap,lt,a,by change q.b = !P.f; rw [←d,Bool.not_not]⟩

include hh lt
theorem no_upper : ¬D.Represented (D.mark q.k) := by
  have off (S : ResidualPair D (row q)) :
      D.Nonslot (D.mark q.k + D.value S.k S.d) := by
    have e := cancel_left S.left
    change D.mark q.k + D.value q.i q.b + D.value S.k S.d = D.value S.t S.e at e
    rw [add_right_comm] at e
    rw [← cancel_right e.symm]
    exact fun i b => slot_add_slot_ne hh _ _ i _ _ b
  have eq : D.mark q.k = D.value P.k P.d + (D.value P.t P.e + D.value q.i q.b) := by
    rw [←add_assoc]
    conv => rhs; lhs; rw [←P.left]
    rw [row,add_assoc,double_zero,add_zero]
  have top : D.Top (D.ht P.k) (D.mark q.k) := by
    rw [eq]
    exact top_add_below (D.top _ _) (D.below_add (below_of_top_lt (D.top _ _) P.tk)
      (below_of_top_lt (D.top _ _) lt))
  rintro ⟨k,t,b,c,h,e⟩
  have idk := D.inj (D.unique_top (D.repr_top _ _ h e) top)
  have a := other_bit (off P) e idk
  have f := other_bit (off P.swap) e idk
  change b = !(!P.d) at f
  rw [Bool.not_not] at f
  exact (show ∀ b : Bool, (!b) ≠ b by decide) P.d (a.symm.trans f)

theorem full_off (ev : oppositeTest (Z:=Z) P x s) (np : s q.k = q.c)
    (act : x (D.value P.k P.d) = 0) : False := by
  have top : D.Top (D.ht P.k) (D.mark q.k) := by
    have e := cancel_right (show row q = D.mark q.k + D.value q.i q.b from rfl)
    rw [←e]
    exact top_add_below P.top (below_of_top_lt (D.top _ _) lt)
  have ns : s q.k ≠ !q.c := by rw [np];cases q.c <;> decide
  have off : ¬ funded Z q.k (!q.c) x s :=
    ev.elim (fun h => h.2.2.2.2.1) (fun h => h.2.2.2.2.1)
  have upper : x (D.mark q.k) = 0 := ev.elim (fun h => h.1) (fun h => h.1)
  have mk : x (D.mark P.k) = 0 := ev.elim (fun h => h.2.1) (fun h => h.2.1)
  exact off (.inr ⟨ns,no_code (no_upper P hh lt),.inl
    ⟨upper,P.k,P.d,top,by rw [map_add,upper,act,zero_add],mk⟩⟩)

include same bit
theorem holds (hz : Z j = .single q) (ev : preliminary Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    occurs P true false true x s = true := by
  have hrow : x (row q) = x (D.value P.k P.d) + x (D.value P.t P.e) :=
    (congrArg x P.left).trans (map_add _ _ _)
  have act := active_test Z q ev
  unfold occurs UpperPanel.accepted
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
    simp [←hrow,mark,sign]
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
  rcases blocked with ⟨⟨⟨_,np⟩,m⟩,_⟩|⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩
  · apply full_off P hh lt h np
    have u := ha.trans ((congrArg x P.left).trans (map_add _ _ _))
    rw [same] at m
    rw [same,bit,←D.mark_partner,map_add,m,add_zero] at u
    exact (cancel_right u).symm.trans (double_zero _)
  contradiction

theorem hit_one (hz : Z j = .single q) (ev : preliminary Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    hit (observe (base P) x) (x (D.value q.i q.b)) (x (D.mark q.i)) (coins P s) = 1 := by
  have hu : x (D.value q.i q.b) + x (D.value P.t P.e) = x (D.value P.k P.d) := by
    rw [ha,(congrArg x P.left).trans (map_add _ _ _),add_assoc,double_zero,add_zero]
  have off : ¬(s q.k = q.c ∧ x (D.value P.k P.d) = 0) := by
    rintro ⟨np,active⟩
    rcases preliminary_split hh P ev with ⟨pc,_⟩|h
    · exact (show ∀ b : Bool, b ≠ !b by decide) q.c (np.symm.trans pc.2.2)
    exact full_off P hh lt h np active
  unfold hit
  apply ite_eq_left
  apply Bool.and_eq_true_iff.mpr
  change UpperPanel.accepted true false true (x (D.value q.i q.b) + x (D.value P.t P.e))
    (x (D.value P.t P.e)) (x (D.mark P.t)) (x (D.value P.z P.f)) (x (D.mark P.z)) _
    _ _ _ _ _ = true ∧ (! (decide (s q.k = q.c) &&
      decide (x (D.value q.i q.b) + x (D.value P.t P.e) = 0))) = true
  rw [hu]
  exact ⟨holds P hh lt same bit hz ev hp ha,bool_neg (fun he => off (by simpa using he))⟩

#print axioms hit_one
end Reservations.Selection.System.Transfer.LowerPanel.Mate
