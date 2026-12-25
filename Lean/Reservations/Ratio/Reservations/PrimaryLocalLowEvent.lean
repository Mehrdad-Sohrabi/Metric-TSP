import Reservations.PrimaryLocalLowShape
/-!
# The two rule 2 exclusions at a lower double residual

A type-zero upper donor pays when its opposite slot is negative
and either the full regime or the alternative triple occurs.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {x : Mask A} {s : J → Bool}
    (P : ResidualPair D (row q)) (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k)
    (no : ¬ paired q)

theorem exclude {B : RowPair D (row q)} (hi : D.ht q.i < D.ht B.u)
    (ne : B.t ≠ q.i) (ev : openTriple Z q B.u B.t B.a B.b x s)
    (un : ¬D.Represented (D.mark q.k)) (np : s q.k = q.c)
    (act : x (D.mark q.i) = 0) (na : s q.i ≠ q.b) : False := by
  obtain ⟨upper,hu,ht,sign,off,_⟩ := ev
  have ns : s q.k ≠ !q.c := by rw [np];cases q.c <;> decide
  apply off
  refine .inr ⟨ns,no_code un,.inr ?_⟩
  refine ⟨upper,q.i,B.u,B.t,q.b,B.a,B.b,(D.ht_ne hi).symm,ne.symm,D.ht_ne B.lt,?_,act,hu,ht,?_⟩
  · rw [←B.eq,row,add_comm,add_assoc,double_zero,add_zero]
  unfold evenSigns at sign
  simpa only [ns,na,decide_false] using sign

include hh lt no
theorem exclude_full (ev : oppositeTest (Z:=Z) P x s)
    (np : s q.k = q.c) (active : x (D.value P.k P.d) = 0) : False := by
  have ns : s q.k ≠ !q.c := by rw [np];cases q.c <;> decide
  have off : ¬ funded Z q.k (!q.c) x s :=
    ev.elim (fun h => h.2.2.2.2.1) (fun h => h.2.2.2.2.1)
  have upper : x (D.mark q.k) = 0 := ev.elim (fun h => h.1) (fun h => h.1)
  have mk : x (D.mark P.k) = 0 := ev.elim (fun h => h.2.1) (fun h => h.2.1)
  exact off (.inr ⟨ns,no_code (unsupported P hh lt no),
    .inl ⟨upper,P.k,P.d,(fstLow P lt no).top,by rw [map_add,upper,active,zero_add],mk⟩⟩)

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
  rcases blocked with ⟨⟨⟨_,np⟩,m⟩,na⟩|⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩
  · rcases h with h|h
    · exact exclude (B:=P.first) lt ((fstLow P lt no).distinct hh) h (unsupported P hh lt no) np m na
    exact exclude (B:=P.second) lt ((sndLow P lt no).distinct hh) h (unsupported P hh lt no) np m na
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
    exact exclude_full P hh lt no h np active
  unfold hit
  apply ite_eq_left
  apply Bool.and_eq_true_iff.mpr
  change UpperPanel.accepted true false true (x (D.value q.i q.b) + x (D.value P.t P.e))
    (x (D.value P.t P.e)) (x (D.mark P.t)) (x (D.value P.z P.f)) (x (D.mark P.z)) _
    _ _ _ _ _ = true ∧ (! (decide (s q.k = q.c) &&
      decide (x (D.value q.i q.b) + x (D.value P.t P.e) = 0))) = true
  rw [hu]
  exact ⟨holds P hh lt no hz ev hp ha,bool_neg (fun he => off (by simpa using he))⟩

#print axioms hit_one
end Reservations.Selection.System.Transfer.LowerPanel
