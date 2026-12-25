import Reservations.ZeroTodaySigns
import Reservations.ZeroTodayPlane
import Reservations.PrimaryLocalCount

/-!
# §13. The two residual sums at a marked top

Each active triple outside the full regime appears on one of these
two panels. An individual representation costs at most 1/8 outside
E. Two representations with the same upper row and different lower
owners cost at most 7/32 if the other top is no lower.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e q : Bool} {x : Mask A} {s : J → Bool}

def remRow (D : System I J A) (j M : J) (p : Bool) := D.mark j + D.value M p

theorem rem_flip (D : System I J A) (j M : J) (p : Bool) :
    remRow D j M p + D.mark M = remRow D j M (!p) := by
  rw [remRow,add_assoc,D.mark_partner]
  rfl

abbrev Arm (D : System I J A) (j M : J) (p : Bool) := RowPair D (remRow D j M p)

def takes (B : Arm D j M p) := ticket D (remRow D j M p) M B.u B.t p B.a B.b

def panel (D : System I J A) (j M : J) (p : Bool) (x : Mask A) (s : J → Bool) :=
  ∃ B : Arm D j M p, takes B x s

def rate (D : System I J A) (j M : J) (p : Bool) :=
  4 * D.chargeMean j (fun x s => ind (panel D j M p x s))

theorem panel_active (top : D.Top (D.ht M) (D.mark j))
    (off : ¬full D j x) (tr : D.TripleEvent x s j) : ∃ p, panel D j M p x s := by
  have order {u t : J} {p a b : Bool} (ne : u ≠ t)
      (eq : D.mark j = D.value M p + (D.value u a + D.value t b))
      (hm : x (D.mark M) = 0) (hu : x (D.mark u) = 0) (ht : x (D.mark t) = 0)
      (sign : evenSigns M u t p a b s) : ∃ p, panel D j M p x s := by
    have active : x (remRow D j M p) ≠ 0 := fun hit => off ⟨tr.1,M,p,top,hit,hm⟩
    rcases lt_or_gt_of_ne (show D.ht t ≠ D.ht u from fun h => ne (D.inj h.symm)) with lt|lt
    · exact ⟨p,⟨u,t,a,b,lt,cancel_left eq⟩,hm,hu,ht,active,sign⟩
    refine ⟨p,⟨t,u,b,a,lt,(cancel_left eq).trans (add_comm _ _)⟩,hm,ht,hu,active,?_⟩
    unfold evenSigns at sign ⊢
    rwa [add_right_comm] at sign
  obtain ⟨_,t,u,v,f,g,h,tu,tv,uv,eq,ht,hu,hv,sign⟩ := tr
  rcases triple_top_owner tu tv uv eq top with rfl|rfl|rfl
  · exact order uv eq ht hu hv sign
  · refine order (p:=g) (a:=f) (b:=h) tv (by rw [eq];abel) hu ht hv ?_
    unfold evenSigns
    rwa [add_comm (pop _) (pop _)] at sign
  refine order (p:=h) (a:=f) (b:=g) tu (by rw [eq];abel) hv ht hu ?_
  unfold evenSigns
  rw [add_assoc,add_comm]
  exact sign

theorem rate_union (top : D.Top (D.ht M) (D.mark j)) (p : Bool) :
    tripleRate D j ≤ 4 * D.chargeMean j
      (fun x s => ind (panel D j M p x s ∨ panel D j M (!p) x s)) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.charge_mono
  intro x s
  by_cases ev : D.TripleEvent x s j ∧ ¬full D j x
  · obtain ⟨a,ha⟩ := panel_active top ev.2 ev.1
    have hit : panel D j M p x s ∨ panel D j M (!p) x s := by
      by_cases e : a = p
      · exact .inl (e ▸ ha)
      exact .inr ((bool_neP e) ▸ ha)
    exact (ind_le_one _).trans (ind_oneP hit).ge
  exact (ind_zeroP ev).le.trans (ind_nonneg _)

theorem rate_sum (top : D.Top (D.ht M) (D.mark j)) (p : Bool) :
    tripleRate D j ≤ rate D j M p + rate D j M (!p) := by
  unfold rate
  rw [← mul_add,← D.charge_add]
  refine (rate_union top p).trans (mul_le_mul_of_nonneg_left (D.charge_mono j ?_) (by norm_num))
  intro x s
  by_cases a : panel D j M p x s <;> by_cases b : panel D j M (!p) x s <;>
    norm_num [ind,a,b]

theorem no_rate (nr : ¬D.Represented (remRow D j M p)) : rate D j M p = 0 := by
  have off (x s) : ¬panel D j M p x s := by
    rintro ⟨B,_⟩
    exact nr ⟨_,_,_,_,B.lt,B.eq⟩
  simp [rate,chargeMean,ind,off,D.mean_const]

theorem arm_indep (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (B : Arm D j M p) : D.mark M ≠ D.mark B.u + D.mark B.t := by
  intro clash
  have lev : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) top
  refine no ⟨M,B.u,B.t,p,B.a,B.b,lev,B.lt,B.eq,?_⟩
  change remRow D j M (!p) = _
  rw [← rem_flip]
  refine (congrArg (· + D.mark M) B.eq).trans ?_
  rw [clash,add_add_add_comm,D.mark_partner,D.mark_partner]

theorem arm_top (B : Arm D j M p) : D.Top (D.ht B.u) (remRow D j M p) :=
  D.repr_top _ _ B.lt B.eq

theorem arm_lt (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p) :
    D.ht B.u < D.ht M := D.lower_top (arm_top B) (D.translate M top p)

theorem arm_upper (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (B : Arm D j M p) : D.chargeMean j (fun x s => ind (takes B x s)) ≤ 1/32 :=
  ticket_le reg hh top B.lt (arm_lt top B) (arm_indep reg hh top no B)
    (D.translate M top p) _ _ _

theorem single_bound (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (one : ¬twice D (remRow D j M p)) : rate D j M p ≤ 1/8 := by
  by_cases rep : D.Represented (remRow D j M p)
  swap
  · rw [no_rate rep]; norm_num
  obtain ⟨u,t,a,b,lt,h⟩ := rep
  let B : Arm D j M p := ⟨u,t,a,b,lt,h⟩
  have eq (x s) : panel D j M p x s ↔ takes B x s := by
    constructor
    · rintro ⟨C,h⟩
      rw [C.unique_single hh one B] at h
      exact h
    exact fun h => ⟨B,h⟩
  simp only [rate,eq]
  linarith only [arm_upper reg hh top no B]

/-- The two signs are tested at different lower indices. -/
theorem arm_union (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (B : Arm D j M p) (C : Arm D j M q) (same : B.u = C.u) (diff : C.t ≠ B.t)
    {k : ℕ} (op : D.Top k (remRow D j M (!p))) (kl : D.ht B.u ≤ k) :
    4 * D.chargeMean j (fun x s => ind (takes B x s ∨ takes C x s)) ≤ 7/32 := by
  have h₀ := arm_upper reg hh top no B
  have h₁ := arm_upper reg hh top no C
  have opp : D.Top k (remRow D j M p + D.mark M) := by rw [rem_flip];exact op
  have c' : D.ht C.t < D.ht B.u := same.symm ▸ C.lt
  have h₂ := ticket_overlap reg hh top B.lt c' (arm_lt top B) diff
    (arm_indep reg hh top no B) (arm_top B) opp kl p B.a B.b q C.a C.b
  have flip (x : Mask A) (s : J → Bool) : takes C x s ↔
      ticket D (remRow D j M p) M B.u C.t q C.a C.b x s := by
    unfold takes ticket
    rw [same]
    by_cases z : x (D.mark M) = 0
    swap
    · simp [z]
    have eq : x (remRow D j M q) = x (remRow D j M p) := by
      by_cases a : q = p
      · rw [a]
      rw [bool_neP a,←rem_flip,map_add,z,add_zero]
    rw [eq]
  have split (x : Mask A) (s : J → Bool) :
      ind (takes B x s ∨ takes C x s) +
      ind (ticket D (remRow D j M p) M B.u B.t p B.a B.b x s ∧
           ticket D (remRow D j M p) M B.u C.t q C.a C.b x s) =
      ind (takes B x s) + ind (takes C x s) := by
    rw [←flip]
    change ind (takes B x s ∨ takes C x s) + ind (takes B x s ∧ takes C x s) = _
    by_cases a : takes B x s <;> by_cases d : takes C x s <;> simp [ind,a,d]
  have sum := congrArg (D.chargeMean j) (funext fun x => funext fun s => split x s)
  rw [D.charge_add,D.charge_add] at sum
  linarith only [sum,h₀,h₁,h₂]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.arm_union
