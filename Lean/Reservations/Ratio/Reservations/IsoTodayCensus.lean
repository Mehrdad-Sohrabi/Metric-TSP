import Reservations.IsoTodayCosts
import Reservations.PrimaryLocalCensus
/-!
# §13, high panel domination of the promoted count

The extra active triples used for the 720 discount have D₀ = 1.
The certified deletion requires D₀ = 0. The other special deletion
belongs to an unrepresented upper donor. Thus the existing high
panel tests pay for the promoted union without a change in their
frequencies or auxiliary record predicates.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table UpperPanel
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    {x : Mask A} {s : J → Bool} (P : ResidualPair D (row q))
    (lt : D.ht P.k < D.ht q.i) (reg : D.Regular) (hh : D.Distinct)
    (rest : D.ChildRestriction) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    {cert special cut : Bool}

def activeTriple (q : D.SinglePair j) (u t : J) (a b : Bool)
    (x : Mask A) (s : J → Bool) : Prop :=
  x (D.mark q.k) = 0 ∧ x (D.mark u) = 0 ∧ x (D.mark t) = 0 ∧
  evenSigns q.k u t (!q.c) a b s

theorem decode_active (q : D.SinglePair j) (hh : D.Distinct)
    (h : D.TripleEvent x s j) :
    ∃ B : RowPair D (row q), activeTriple q B.u B.t B.a B.b x s := by
  have ordered {u t : J} {a b : Bool} (ne : u ≠ t)
      (eq : D.mark j = D.value q.k (!q.c) + (D.value u a + D.value t b))
      (event : activeTriple q u t a b x s) :
      ∃ B : RowPair D (row q), activeTriple q B.u B.t B.a B.b x s := by
    have e := (row_identity q).trans (cancel_left eq)
    rcases lt_or_gt_of_ne (show D.ht t ≠ D.ht u from fun h => ne (D.inj h.symm)) with lt|lt
    · exact ⟨⟨u,t,a,b,lt,e⟩,event⟩
    refine ⟨⟨t,u,b,a,lt,e.trans (add_comm _ _)⟩,?_⟩
    obtain ⟨hi,hu,ht,ev⟩ := event
    refine ⟨hi,ht,hu,?_⟩
    unfold evenSigns at ev ⊢
    rwa [add_right_comm] at ev
  obtain ⟨_,i,k,l,b,c,e,ik,il,kl,eq,hi,hk,hl,ev⟩ := h
  rcases single_triple_slot hh q ik il kl eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ordered kl eq ⟨hi,hk,hl,ev⟩
  · refine ordered (a:=b) (b:=e) il (by rw [eq];abel) ⟨hk,hi,hl,?_⟩
    unfold evenSigns
    rwa [add_comm (pop _) (pop _)] at ev
  · refine ordered (a:=b) (b:=c) ik (by rw [eq];abel) ⟨hl,hi,hk,?_⟩
    unfold evenSigns
    rw [add_assoc,add_comm]
    exact ev

include hh in
theorem extra_event (ev : extra q x s) (ha : x (D.value q.k q.c) = x (row q))
    (off : special = false) : occurs P cert special cut x s = true := by
  have hrow : x (D.value P.k P.d) + x (D.value P.t P.e) = 1 := by
    rw [←map_add,←P.left,←ha,ev.2.1]
  have h : activeTriple q P.k P.t P.d P.e x s ∨ activeTriple q P.k P.z (!P.d) P.f x s := by
    obtain ⟨B,h⟩ := decode_active q hh ev.2.2.2
    rcases P.cases_pair hh B with rfl|rfl
    · exact .inl h
    exact .inr h
  unfold occurs UpperPanel.accepted
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨?_,Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  · simp [hrow,ev.2.2.1]
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · have mk : x (D.mark P.k) = 0 := h.elim (fun h => h.2.1) (fun h => h.2.1)
    rw [P.owner,map_add] at mk
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true mk,Bool.or_eq_true_iff.mpr ?_⟩
    rcases h with h|h
    · have sg := h.2.2.2
      unfold evenSigns at sg
      rw [flip_flag] at sg
      exact .inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.2.1,beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩)
    have sg := h.2.2.2
    unfold evenSigns at sg
    rw [flip_flag,flip_flag] at sg
    exact .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.2.1,beq_iff_eq.mpr (parity₂ _ _ _ sg)⟩)
  simp [off,ev.2.2.1]

include lt reg hh rest hz hp
theorem promoted_census (G : Gate P cert special cut) (off : special = false) :
    counted D j (promoted q (primary Z j)) ≤ 16384 * 2 * D.mean (model P cert special cut) := by
  rw [counted,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  have nn : 0 ≤ model P cert special cut x s := by
    unfold model
    split_ifs <;> positivity
  by_cases act : x (D.mark j) = 0
  swap
  · simpa [miss,ind,act] using nn
  by_cases ev : promoted q (primary Z j) x s
  swap
  · simpa [miss,ind,ev] using nn
  have step : preliminary Z q x s ∨ extra q x s :=
    ev.imp (preliminary_contains reg hh q hz hp ⟨_,_,_,_,P.tk,P.left⟩) id
  have mark : x (D.mark q.k) = 0 := step.elim (active_test Z q) And.left
  have ha : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,mark,zero_add]
  have hk : x (D.value q.k q.c) = x (row q) := by
    have eq := act
    rw [q.pair,map_add] at eq
    rw [←ha,←cancel_left eq.symm,zero_add]
  have test : occurs P cert special cut x s = true :=
    step.elim (fun e => accepted_event hh rest lt G hz e hk ha)
      (fun e => extra_event P hh e hk off)
  rw [model_of hk ha test]
  simp [miss,ind,ev,act]

theorem promoted_free (fr : D.Fresh (adjoin (D.mark q.i) P.rows)) :
    counted D j (promoted q (primary Z j)) ≤ 1984 := by
  rw [← frequency_free P lt reg hh fr]
  exact promoted_census P lt reg hh rest hz hp ⟨by simp,by simp,by simp,fun _ => rfl⟩ rfl

theorem promoted_known (yes : D.Represented (D.mark q.k))
    (t : Shape) (eq : D.mark q.i = UpperPanel.value P t) :
    counted D j (promoted q (primary Z j)) ≤ (t.raw : ℝ) := by
  have off : (t == .fu) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [beq_iff_eq.mp h] at eq
    exact UpperPanel.certified P lt hh .fu rfl eq yes
  have G : Gate P t.cert (t == .fu) true :=
    ⟨fun ok => UpperPanel.certified P lt hh t ok eq,by simp [off],by simp [off],fun _ => rfl⟩
  rw [←t.check,←UpperPanel.frequency P lt reg hh t eq]
  exact promoted_census P lt reg hh rest hz hp G off

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.promoted_known
#print axioms Reservations.Selection.System.Transfer.Isolated.promoted_free
