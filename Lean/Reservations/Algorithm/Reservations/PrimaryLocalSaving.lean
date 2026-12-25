import Reservations.PrimaryLocalOmission
/-!
# Subtracting the third strict omission from the preliminary union (§13)
Both ends are uncovered on this event. The only possible triple is
inactive, and the residual owner pays its own strict cut. The saving
is measured before taking any union bound on the preliminary tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical LocalBits Signed Signed.Table
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M y : J} {d : Bool} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hz : Z j = .single q) (hp : ¬ D.pairedChild j)
    (lt : level D q.k < D.ht q.i) (e : D.mark q.k + D.mark q.i = D.value M d)

def preliminary (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  ¬(Z j).protectedAt x s ∧ (cutOwner Z q x s ∨
    ∃ B : RowPair D (row q), openTriple Z q B.u B.t B.a B.b x s)

def preCount (Z : D.Family) (q : D.SinglePair j) :=
  16384 * D.chargeMean j (fun x s => ind (preliminary Z q x s))

include reg hh hz hp in
theorem preliminary_contains (rep : D.Represented (row q)) (h : primary Z j x s) :
    preliminary Z q x s :=
  ⟨h.1,primary_local reg hh q hz hp rep h⟩

namespace Third

include e in
theorem eq_pair : row q = D.value q.i (!q.b) + D.value M d := by
  rw [row,← e,← D.mark_partner]
  calc
    _ = D.mark q.k + D.value q.i q.b + (D.mark q.i + D.mark q.i) := by rw [double_zero,add_zero]
    _ = _ := by abel

include reg hh lt e in
theorem single_at : ¬twice D (row q) := by
  rintro ⟨u,h⟩
  obtain ⟨t,b,tl,eq⟩ := h q.b
  have lo := below reg hh q lt e
  have same := D.inj (D.unique_top (D.repr_top _ _ tl eq)
    (D.repr_top _ _ lo (eq_pair q e)))
  rw [same] at eq
  apply hh.sep q.k t b
  have h₀ := cancel_left eq
  rwa [row,add_assoc,double_zero,add_zero] at h₀

theorem off_key (p : D.SinglePair y) (a : (Profile.single p).protectedAt x s)
    (key : ((Profile.single p).item x s).key = 65 ∨ ((Profile.single p).item x s).key = 15) :
    False := by
  rw [Profile.protectedAt,cover_as_hundred] at a
  rcases key with he|he <;> rw [he] at a <;> norm_num [protectedPair,paidPair,positive] at a

include reg hh lt e in
theorem not_covered (mark : D.mark y = row q) (h : event Z q M x s) :
    ¬(Z y).protectedAt x s := by
  obtain ⟨⟨up,low,off⟩,_,_,orient,zero,_⟩ := h
  have lowM := below reg hh q lt e
  have pair := mark.trans (eq_pair q e)
  obtain ⟨p,hp,_⟩ := third_lock reg hh q Z lt e mark off
  obtain ⟨i₁,b₁,i₂,b₂⟩ := single_rep hh p lowM pair
  have bit : x (D.value M d) = 0 := by rw [←e,map_add,up,low,zero_add]
  have inactive : x (D.mark M) = 1 := (binary _).resolve_left off
  rw [hp]
  intro a
  refine off_key p a (.inr ?_)
  rw [single_key,←i₁,←b₁,←i₂,←b₂]
  simp [symbol,digit,bit,inactive,← D.mark_partner,map_add,zero,low,orient]

include reg hh hz lt e in
theorem in_preliminary (mark : D.mark y = row q) (h : event Z q M x s) :
    preliminary Z q x s := by
  have off := not_covered reg hh q lt e mark h
  obtain ⟨⟨up,low,_⟩,_,sg,orient,zero,zero'⟩ := h
  refine ⟨?_,.inl ⟨⟨up,?_,sg⟩,y,mark.symm,off⟩⟩
  · rw [hz]
    intro h
    refine off_key q h (.inl ?_)
    rw [single_key]
    simp [symbol,digit,up,low,orient,sg,zero,zero']
  rw [←D.mark_partner,map_add,zero',up,zero_add]

include reg hh hz hp lt e in
theorem primary_off (h : event Z q M x s) : ¬ primary Z j x s := by
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,below reg hh q lt e,eq_pair q e⟩
  obtain ⟨⟨up,low,off⟩,openK,_,orient,zero,_⟩ := h
  rintro ⟨_,(first|one|tri)|strict⟩
  · have h := first.1
    rw [hz,code_single q hp] at h
    contradiction
  · obtain ⟨_,i,b,a,oa,ns,eq,_⟩ := one
    obtain ⟨rfl,rfl⟩ := single_event_slot reg hh q oa ns eq
    have he := (row_identity q).trans (cancel_left eq)
    exact B.ordinary_off reg (row_off q) (he.symm ▸ oa)
  · obtain ⟨P,g⟩ := decode_triple q hh tri
    rw [P.unique_single hh (single_at reg hh q lt e) B] at g
    exact off g.2.2.1
  exact third_omission reg hh q hz lt e ⟨low,zero,orient⟩ off openK strict

include reg hh hz hp lt e in
theorem save128 (mark : D.mark y = row q) : primaryCount Z j + 128 ≤ preCount Z q := by
  let f : Draw J A := fun x s => ind (primary Z j x s)
  let g : Draw J A := fun x s => ind (event Z q M x s)
  have rep : D.Represented (row q) :=
    ⟨_,_,_,_,below reg hh q lt e,eq_pair q e⟩
  have h : D.chargeMean j (fun x s => f x s + g x s) ≤
      D.chargeMean j (fun x s => ind (preliminary Z q x s)) := by
    apply D.charge_mono
    intro x s
    by_cases hit : event Z q M x s
    · simp [f,g,ind,hit,primary_off reg hh q hz hp lt e hit,in_preliminary reg hh q hz lt e mark hit]
    by_cases paid : primary Z j x s
    · simp [f,g,ind,hit,paid,preliminary_contains reg hh q hz hp rep paid]
    simp only [f,g,ind,paid,hit,ite_false,add_zero]
    exact ind_nonneg _
  rw [D.charge_add] at h
  have hg : 1/128 ≤ D.chargeMean j g := mass reg hh q lt e Z
  change 16384*D.chargeMean j f + 128 ≤ _
  unfold preCount
  linarith only [h,hg]

#print axioms save128
end Third
end Reservations.Selection.System.Transfer
