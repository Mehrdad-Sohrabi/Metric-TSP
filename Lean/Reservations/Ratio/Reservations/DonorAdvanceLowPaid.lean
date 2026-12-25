import Reservations.DonorAdvanceFullPair
import Reservations.DonorAdvanceStrong
import Reservations.DonorAdvanceLowPrice
import Reservations.DonorAdvanceMateGrid

/-! # §13. Both directions of every low/low unpaired ordinary double incidence -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

/-- At a live upper incidence, the part already counted on the primary
panel lies in this neighbor's share of the unused reservation. -/
def grants (h : hasEntry Z j) (B : ResidualPair D (row p)) (k : J) : Prop :=
  ∀ x s, call Z B (singletonRow D j k) x s → claim h k x s

theorem grants_swap (h : hasEntry Z j) (g : grants h B k) : grants h B.swap k := by
  rintro x s ⟨t,top,none,np,act,req⟩
  have u := swap_primary B.swap act t
  have back : B.swap.swap = B := by cases B; simp [ResidualPair.swap]
  rw [back] at u
  apply g x s
  refine ⟨u,top,none,np,act,?_⟩
  rcases req with up|d|d
  · left
    have h := up.1
    change x (D.value B.k (!B.d)) = 0 at h
    change x (D.mark B.k) = 0 at act
    rw [←D.mark_partner,map_add,act,add_zero] at h
    exact ⟨h,up.2⟩
  · exact .inr (.inr d)
  rw [back] at d
  exact .inr (.inl d)

theorem data (hp : Z j = .single p) (h : hasEntry Z j) (k : J) :
    ∃ (B : ResidualPair D (row p)) (l : Layout), Boost p ∧ LowerPanel.Fits B l ∧
      select Z M j = menu B l ∧ grants h B k := by
  rw [select,dite_eq_left h]
  unfold grants claim
  obtain ⟨p',hp',g,B,l,f⟩ := entry h
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact ⟨B,l,g,f,rfl,fun _ _ t => t⟩

variable (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (lq : low q)
    (w : SheetsRich Z raw M) (atB : FirstAt B q i b)
    (good : Boost p) (fit : LowerPanel.Fits B l)
    [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)

include reg hh a hp hq e o one rq atB good fit in
theorem upper_bound (h : hasEntry Z j) (g : grants h B k) :
    adjusted Z (cost Z raw) j k ≤ (l.style.rate l.reversed : ℝ) := by
  have lt := DoubleSheet.low_side reg hh B good.1
  have cap : ticks D (strongPanel B) ≤ (l.style.rate l.reversed : ℝ) := by
    rw [←l.ordinary_count]
    exact LowerPanel.Joint.count B reg hh lt good.2.2 fit strong (fun _ _ => 0)
  have t : ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤
      ticks D (strongPanel B) + cost Z raw j k := by
    rw [cost,dite_eq_left h]
    unfold ticks
    rw [←mul_add,←D.mean_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    by_cases ev : remainder Z (HighRebate.omitted Z) j k i b x s
    swap
    · rw [ind_zeroP ev]
      exact add_nonneg (ind_nonneg _) (ind_nonneg _)
    rw [ind_oneP ev]
    by_cases u : primaryPanel B x s
    · have c : claim h k x s := by
        apply g x s
        refine ⟨u,ev.1.2.1.1,fun z => ev.1.2.2.1 (.inl z),
          fun t => ev.1.2.2.1 (.inr (.inr ⟨a.facts.1.1,t⟩)),?_,.inl ⟨?_,?_⟩⟩
        · rw [atB.up]
          exact ev.1.2.1.2.2.2.1
        · rw [atB.up,atB.sign]
          exact ev.1.2.1.2.2.2.2.1
        rw [e.label,atB.up,ev.1.2.1.2.2.2.2.2]
      rw [ind_oneP c]
      exact le_add_of_nonneg_left (ind_nonneg _)
    rw [ind_oneP (strong_mem reg hh hp hq e o one rq atB good ev u)]
    exact le_add_of_nonneg_right (ind_nonneg _)
  have u := adjusted_upper hh a e.slot (HighRebate.omitted Z)
  have v := ticket_le Z raw k j
  unfold adjusted at u ⊢
  rw [ticket_zero h k] at u
  linarith only [u,v,t,cap]

include reg hh a hp hq e o one rq lq w good hg
theorem upper_paid (h : hasEntry Z j) (fit : LowerPanel.Fits B l) (atB : FirstAt B q i b)
    (g : grants h B k)
    (mp : (((select Z M j).pick (D.value i b)).side.port) = upper l (own p) false) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have cap := upper_bound (raw:=raw) reg hh a hp hq e o one rq atB good fit h g
  have ppeer := peer_upper reg hh hp hq e o one rq lq w atB good fit hg
  obtain ⟨u,v⟩ := possible_upper reg hh e o lq atB good fit hg
  obtain ⟨same,c,d⟩ := price l (own p) u v
  unfold Due quote
  rw [mp,select,dite_eq_right (absent hq (fun g => one g.2.1)),
    same.weight ppeer,ppeer.weight same,c,d,adjusted_symm Z _ j k]
  exact ⟨cap,cap⟩

theorem unpaired_paid :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have h := present reg hh hp good
  obtain ⟨B,l,_,fit,m,g⟩ := data (M:=M) hp h k
  have lc := of_decide_eq_true (RSingle.up_low reg hh e o good.1 lq)
  let C : RowPair D (row p) := ⟨i,q.i,b,q.b,lc,e.left.trans (add_comm _ _)⟩
  rcases B.cases_pair hh C with y|y
  · have u : FirstAt B q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
      congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
    apply upper_paid reg hh a hp hq e o one rq lq w good hg h fit u g
    rw [m]
    exact upper_pick reg hh e o good.1 lq B l false u
  have u : FirstAt B.swap q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
    congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
  apply upper_paid reg hh a hp hq e o one rq lq w good hg h
    (LowerPanel.Fits.swap fit) u (grants_swap h g)
  rw [m,←upper_flip]
  exact upper_pick reg hh e o good.1 lq B l true u

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.unpaired_paid
