import CloudSecondAwardSlot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A blocked opposite test first needs the specified designation at m,
then collapse of a nonzero row whose top is below m. In particular its
basic price holds with other designation tests retained. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


structure Gate (D : System I J A) (j m : J) (a : A) : Prop where
  low : D.Below (D.ht m) a
  short : Short D 8 a
  ne : a ≠ 0
  jm : D.ht m < D.ht j
  sep : a = D.mark j + D.mark m ∨ D.Top (D.ht m) (D.mark j)

variable {j m l : J} {a : A}
def enters (C : Source D) (j m : J) (u : Bool) (a : A) (z : Outcome J A) :=
  dry D j z ∧ wants D m u z ∧ C.inSpan z a

theorem Gate.indices (ha : Gate D j m a) (ht : D.Top (D.ht l) a) :
    j ≠ m ∧ j ≠ l ∧ m ≠ l ∧ D.mark l ≠ D.mark j + D.mark m := by
  have lm := D.lower_top ht ha.low
  refine ⟨D.ht_ne ha.jm,D.ht_ne (lm.trans ha.jm),D.ht_ne lm,?_⟩
  intro he
  rcases ha.sep with h|h
  · exact absurd ((D.mark_lower l _ le_rfl).symm.trans ((he.trans h.symm) ▸ ht.2)) zero_ne_one
  have h' := congrArg (D.test (D.ht m)) he
  rw [map_add,D.mark_lower _ _ le_rfl,D.mark_lower _ _ lm.le,h.2,add_zero] at h'
  exact zero_ne_one h'

theorem Gate.no (_ha : Gate D j m a) {k : ℕ} (ht : D.Top k a)
    (ho : D.owner k = none) (C : Source D) (z : Outcome J A) :
    ¬C.inSpan z a := D.outsideR _ z.x z.s ht ho

include H g hb

theorem cap_with (hd : Good D d) (ht : D.Top (D.ht l) a) (hs : Short D 64 a)
    {n : ℕ} (hE : Knows C (D.ht l) n E) (hn : n ≤ 500)
    (he : ∀ z, E {z with s := Selection.flip l z.s} ↔ E z) :
    cost μ d (fun z => E z ∧ C.inSpan z a) ≤
      cost μ d (fun z => E z ∧ dry D l z) / 2 := by
  have h := H.pin_cap g hb l ht hs
    (((hd.knows C _).mul (hE.map ind)).mono le_rfl (by omega))
    (fun z => mul_nonneg (wt_nonneg _ _) (ind_nonneg _)) (fun z => by simp only [he])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ 2]
  simp only [cost,ind_and,←mul_assoc]
  exact h

omit g hb in
theorem enter (hd : Good D d) (ha : Gate D j m a) (u : Bool)
    {n : ℕ} (hE : Knows C 0 n E) (hn : n ≤ 100)
    (he : ∀ z, E {z with s := Selection.flip m z.s} ↔ E z) :
    cost μ d (fun z => enters C j m u a z ∧ E z) =
      cost μ d (fun z => ((dry D j z ∧ dry D m z) ∧ E z) ∧ C.inSpan z a) / 2 := by
  have hk := (((knows_dry C (D.ht m) j).pair (knows_dry C _ m) And).pair
    (hE.mono (Nat.zero_le _) le_rfl) And).pair
      (knows_span C ha.short (by decide) ha.low) And
  refine Eq.trans (cost_ext μ d ?_) (coin H hd hk (by omega) ?_ u)
  · intro z; simp only [enters,wants]; tauto
  intro z
  have eq : C.inSpan {z with s := Selection.flip m z.s} a ↔ C.inSpan z a :=
    Pulse.before D (.coin m) true z (k:=D.ht m) le_rfl ha.low (D.bound m).le C
  simp only [eq,he,dry]

theorem enter_le (hd : Good D d) (ha : Gate D j m a) (u : Bool)
    (ht : D.Top (D.ht l) a) {n : ℕ} (hE : Knows C 0 n E) (hn : n ≤ 100)
    (hm : ∀ z, E {z with s := Selection.flip m z.s} ↔ E z)
    (hl : ∀ z, E {z with s := Selection.flip l z.s} ↔ E z) :
    cost μ d (fun z => enters C j m u a z ∧ E z) ≤
      cost μ d (fun z => ((dry D j z ∧ dry D m z) ∧ dry D l z) ∧ E z) / 4 := by
  rw [enter H hd ha u hE hn hm]
  have hk := ((knows_dry C (D.ht l) j).pair (knows_dry C _ m) And).pair
    (hE.mono (Nat.zero_le _) le_rfl) And
  have v := cap_with H g hb hd ht (ha.short.mono (by decide)) hk
    (by omega) (fun z => by simp only [hl,dry])
  rw [show cost μ d (fun z => ((dry D j z ∧ dry D m z) ∧ E z) ∧ dry D l z) =
    cost μ d (fun z => ((dry D j z ∧ dry D m z) ∧ dry D l z) ∧ E z)
      from cost_ext μ d (fun _ => by tauto)] at v
  linarith only [v]

theorem gate (hd : Good D d) (ha : Gate D j m a) (u : Bool) :
    cost μ d (enters C j m u a) ≤ 1/32 := by
  obtain ⟨k,ht⟩ := g.complete _ ha.ne
  cases ho : D.owner k with
  | none =>
    rw [cost_zero H d (E:=enters C j m u a) (fun z h => ha.no ht ho C z h.2.2)]
    norm_num
  | some l =>
    obtain rfl := (D.owner_eq _ _).mp ho
    obtain ⟨hjm,hjl,hml,hx⟩ := ha.indices ht
    have v := enter_le H g hb hd ha u ht (Knows.const C 0 True) (by decide)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    simp only [and_true] at v
    exact v.trans ((div_le_div_of_nonneg_right (triple_cost H g hb hd hjm hjl hml hx)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num))

omit H g hb in
theorem high_wants {r : ℕ} (hm : D.Top r (D.mark j)) (hrm : r < D.ht m)
    (e : Bool) (z : Outcome J A) (h : opp C j (D.value m e) z) :
    wants D m (!e) z ∧ C.inSpan z (D.mark j + D.mark m) := by
  have ht := D.top_add_lt hm (D.top m e) hrm
  obtain ⟨hal,hmem⟩ := (D.entryR (C.rule z) z.x z.s m ht).mp h.1
  have eq : z.s m = !e := by
    by_contra hn
    have ht' : z.s m = e := by cases e <;> cases h : z.s m <;> simp_all
    rw [ht',add_assoc,double_zero,add_zero] at hmem
    exact h.2 (D.LR_mono _ _ _ (D.bound m).le hmem)
  rw [eq,add_assoc,D.partner] at hmem
  exact ⟨⟨hal.1,eq⟩,D.LR_mono _ _ _ (D.bound m).le hmem⟩

omit H g hb in
theorem high_gate {r : ℕ} (hh : D.Distinct) (hm : D.Top r (D.mark j)) (hrm : r < D.ht m)
    (hmj : D.ht m < D.ht j) : Gate D j m (D.mark j + D.mark m) :=
  ⟨D.below_add (fun l hl => hm.1 l (by omega)) (D.mark_lower m),
    ((Short.mark D j).add (Short.mark D m)).mono (by decide),
    fun eq => D.ht_ne hmj (hh.inj (add_right_cancel (eq.trans (double_zero _).symm))),
    hmj,Or.inl rfl⟩

theorem opp_high (hd : Good D d) {r : ℕ} (hm : D.Top r (D.mark j)) (hrm : r < D.ht m)
    (hmj : D.ht m < D.ht j) (e : Bool) :
    cost μ d (fun z => dry D j z ∧ opp C j (D.value m e) z) ≤ 1/32 :=
  (mono H d (G:=enters C j m (!e) (D.mark j + D.mark m))
    (fun z h => ⟨h.1,high_wants hm hrm e z h.2⟩)).trans
      (gate H g hb hd (high_gate C.hh hm hrm hmj) _)

theorem opp_above {j : J} (q : D.SinglePair j) {a : A} (ha : a ∈ C.δ.red q.k q.c)
    (hs : ¬ D.Below (D.ht q.i) a) (hl : D.height (D.mark q.k) < D.ht q.i) :
    cost μ none (fun z => dry D q.k z ∧ opp C q.k a z) ≤ 1/32 := by
  obtain ⟨m,e,hm,rfl⟩ := C.δ.slots _ _ _ ha
  have hi : D.ht q.i ≤ D.ht m := by
    by_contra! h
    exact hs (fun l h' => (D.top m e).1 l (by omega))
  exact opp_high H g hb (narrow_none D).good (D.height_top g (C.hh.nz _))
    (hl.trans_le hi) hm e

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.gate
