import Reservations.CloudJointFlex
import Reservations.CloudJointLoop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A causal decision rule when even-even activations can change
the tested end after further deactivations in their band. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Flexible
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 2800000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  {X : Piece (n+1)}
  (V : B.Flexible full lev ext)
  (a b : Fin B.sites.card → Action) (k : Fin B.sites.card)
  (hab : ∀ j, j < k → a j = b j)

include hab in
theorem base (h : B.pick k ≤ i) (x : X ∈ (L.step i).ends) :
    crossings X (V.kit a).start = crossings X (V.kit b).start :=
  W.starting_stable x (fun _ gt => B.active_stable a b k hab (h.trans_lt gt))
    (fun e p => V.stable a b k hab e ((d.monotone (level_mono h)).trans_lt p)) ext

include hab in
theorem fixed (h : B.pick k ≤ i) (x : X ∈ (L.step i).ends)
    (J : Finset (Fin B.sites.card)) (sep : ∀ l ∈ J, B.pick l ≠ i) :
    crossings X (copies J (fun l => (V.data a).fixedOf l (a l))) =
    crossings X (copies J (fun l => (V.data b).fixedOf l (b l))) := by
  rw [crossings_copies,crossings_copies]
  refine sum_congr rfl fun l hl => ?_
  simp only [V.fixed_cross a b k hab l h x (sep l hl)]

include hab in
theorem par (h : B.pick k < i) (x : X ∈ (L.step i).ends)
    (sep : ∀ l, B.pick l ≠ i) :
    crossings X ((V.kit a).core a) = crossings X ((V.kit b).core b) := by
  have pairs : crossings X (copies (activeOf a) (fun l => W.plan.a (B.pick l))) =
      crossings X (copies (activeOf b) (fun l => W.plan.a (B.pick l))) := by
    rw [crossings_copies,crossings_copies,activeOf,activeOf,sum_filter,sum_filter]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l k with q|q
    · rw [hab l q]
    have miss := (B.pick_cross full (V.flip a) l .on x ((B.reverse.antitone q).trans_lt h)).2
    simp [miss]
  unfold SiteData.Variation.core
  simp only [crossings_add']
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (V.base a b k hab h.le x)
    (V.fixed a b k hab h.le x univ (fun l _ => sep l))) pairs

include hab in
theorem ordinary (x : X ∈ (L.step (B.pick k)).ends) :
    crossings X (copies univ (V.certified a).kept) =
      crossings X (copies univ (V.certified b).kept) := by
  have low (v : Fin B.sites.card → Action) (j : Fin B.sitesᶜ.card)
      (hj : B.keep j < B.pick k) : (V.certified v).kept j ∉ cutEdges X := by
    have miss := (W.row (B.active v) ext (B.keep j)).safe hj x
    unfold SiteData.Certified.kept
    rcases causalPairs_mem ((V.kit v).core v) (V.kit v).first (V.kit v).second
        (V.kit v).left j with h|h
    · rw [h]; exact miss.1
    rw [h]; exact miss.2.1
  have high : ∀ j : Fin B.sitesᶜ.card, B.pick k < B.keep j →
      (V.certified a).kept j = (V.certified b).kept j := by
    intro j
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      intro h
      have row : W.row (B.active a) ext (B.keep j) = W.row (B.active b) ext (B.keep j) := by
        rw [Realized.row,Realized.row,
          (W.order_stable ext (fun i q => B.active_stable a b k hab (h.trans q))).1]
      have ma : (V.kit a).first j = (V.kit b).first j := congrArg Slot.mate row
      have mb : (V.kit a).second j = (V.kit b).second j := congrArg Slot.link row
      have mu : (V.kit a).left j = (V.kit b).left j := congrArg Slot.U row
      let A := (V.kit a).core a
      let C := (V.kit b).core b
      change causalPairs A (V.kit a).first (V.kit a).second (V.kit a).left j =
        causalPairs C (V.kit b).first (V.kit b).second (V.kit b).left j
      rw [causalPairs_eq A,causalPairs_eq C]
      have rest : copies (univ.filter fun l : Fin B.sitesᶜ.card => j < l)
          (causalPairs A (V.kit a).first (V.kit a).second (V.kit a).left) =
          copies (univ.filter fun l : Fin B.sitesᶜ.card => j < l)
          (causalPairs C (V.kit b).first (V.kit b).second (V.kit b).left) := by
        unfold copies
        refine Multiset.map_congr rfl fun l hl => ?_
        have hl' := (mem_filter.mp (mem_val.mp hl)).2
        exact ih l hl' (h.trans (B.forward hl'))
      rw [rest,crossings_add',crossings_add',←mu,ma,mb]
      have hp : crossings ((V.kit a).left j) A = crossings ((V.kit a).left j) C :=
        V.par a b k hab h (W.row (B.active a) ext (B.keep j)).ends.mem.1
          (fun l => (B.apart j l).symm)
      rw [hp]
  rw [crossings_copies,crossings_copies]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_gt_of_ne (B.apart j k) with h|h
  · rw [ite_eq_right (low a j h),ite_eq_right (low b j h)]
  rw [high j h]

def tally (X : Piece (n+1)) : ℕ :=
  crossings X ((V.certified a).outside k) +
    ((activeOf a).filter fun j => j < k ∧ W.plan.a (B.pick j) ∈ cutEdges X).card

include hab in
theorem tally_eq (x : X ∈ (L.step (B.pick k)).ends) : V.tally a k X = V.tally b k X := by
  have prior : ((activeOf a).filter fun j => j < k ∧ W.plan.a (B.pick j) ∈ cutEdges X) =
      ((activeOf b).filter fun j => j < k ∧ W.plan.a (B.pick j) ∈ cutEdges X) := by
    ext j
    by_cases q : j < k
    · simp [activeOf,q,hab j q]
    simp [q]
  unfold tally SiteData.Certified.outside
  rw [prior]
  simp only [crossings_add']
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (V.base a b k hab le_rfl x)
      (V.fixed a b k hab le_rfl x (univ.erase k)
        (fun _ h e => (mem_erase.mp h).1 (B.reverse.injective e))))
    (V.ordinary a b k hab x)) rfl

def visible := choice (V.tally a k (L.U (B.pick k))) (V.tally a k (L.V (B.pick k)))

include hab in
theorem causal : V.visible a k = V.visible b k := by
  unfold visible
  rw [V.tally_eq (X:=L.U (B.pick k)) a b k hab (mem_insert_self ..),V.tally_eq (X:=L.V (B.pick k)) a b k hab
    (mem_insert_of_mem (mem_singleton_self _))]

theorem decisions_of_fixed (ha : ∀ i, a i = V.visible a i) :
    (V.certified a).orders.decisions (V.certified a).kept := by
  intro i
  rw [(V.certified a).count]
  have hi := ha i
  unfold visible Attachments.Connectors.choice at hi
  let U := L.U (B.pick i)
  let Y := L.V (B.pick i)
  let Z := (V.data a).tested i (a i)
  change if i ∈ activeOf a then Even (V.tally a i Z) else Odd (V.tally a i Z)
  by_cases left : Even (V.tally a i U)
  · rw [ite_eq_left left] at hi
    by_cases right : Even (V.tally a i Y)
    · rw [ite_eq_left right] at hi
      have hiA : i ∈ activeOf a := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [ite_eq_left hiA]
      have eq : Z = U ∨ Z = Y := by
        unfold Z
        rw [hi]
        by_cases p : B.pick i ∈ V.flip a
        · exact .inr (Rotation.rotated W p).1
        exact .inl (Orient.unchanged W p).1
      rcases eq with e|e
      · rw [e]; exact left
      rw [e]; exact right
    rw [ite_eq_right right] at hi
    have off : a i ≠ .on := by rw [hi];decide
    have eq : Z = Y := by unfold Z;rw [hi];exact (Orient.unchanged W (V.inactive off)).2.1
    rw [ite_eq_right (show i ∉ activeOf a from fun m => off (mem_filter.mp m).2),eq]
    exact Nat.not_even_iff_odd.mp right
  rw [ite_eq_right left] at hi
  have off : a i ≠ .on := by rw [hi];decide
  have eq : Z = U := by unfold Z;rw [hi];exact (Orient.unchanged W (V.inactive off)).1
  rw [ite_eq_right (show i ∉ activeOf a from fun m => off (mem_filter.mp m).2),eq]
  exact Nat.not_even_iff_odd.mp left

/-- One reconstruction for each committed position, followed by one
final reconstruction. Any seed gives the same vector. -/
def schedule (seed : Fin B.sites.card → Action) :=
  Sequential.run V.visible seed B.sites.card

theorem scheduled (seed : Fin B.sites.card → Action) :
    let ans := V.schedule seed
    ans.calls = B.sites.card ∧
      (V.certified ans.answer).orders.decisions (V.certified ans.answer).kept := by
  obtain ⟨count,fix⟩ := Sequential.finish V.visible seed (fun v w i => V.causal v w i)
  exact ⟨count, V.decisions_of_fixed _ fix⟩

theorem schedule_same (seed other : Fin B.sites.card → Action) :
    (V.schedule seed).answer = (V.schedule other).answer :=
  Sequential.seed_independent V.visible seed (fun v w i => V.causal v w i) other

theorem reconstructions (hT : Bands.Greedy L.priorityKey T) (seed : Fin B.sites.card → Action) :
    2 * ((V.schedule seed).calls + 1) ≤ n + 2 := by
  have count := (V.scheduled seed).1
  have m := congrArg Multiset.card W.full
  simp [Plan.full,copies] at m
  have tc := hT.tree.2.1
  have bc := B.card
  omega

theorem commit : ∃ a, (V.certified a).orders.decisions (V.certified a).kept :=
  ⟨(V.schedule default).answer,(V.scheduled default).2⟩

end Reservations.Assembly.Discount.Cutoff.Batch.Flexible
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.reconstructions
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.commit
