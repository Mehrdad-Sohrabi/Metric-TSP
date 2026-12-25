import Reservations.DonorAdvanceSkyMenu
import Reservations.DonorAdvanceSkyBound

/-! # §13. Integrate the high double's menu and incidence reservations -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge UpperPanel
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k l i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

structure Entry (Z : D.Family) (k : J) where
  q : D.SinglePair k
  hz : Z k = .single q
  good : Sky.Good q
  P : ResidualPair D (row q)
  t : Option Shape
  fit : Sky.Fits P t

def active (Z : D.Family) (k : J) := Nonempty (Entry Z k)
def entry (h : active Z k) := Classical.choice h
def matched (Z : D.Family) (raw : J → ℕ) := ∀ k (h : active Z k), raw k = Sky.cap (entry h).t

def select (Z : D.Family) (M : J → Menu (A:=A)) (k : J) :=
  if h : active Z k then Sky.menu (entry h).P (entry h).t else Adaptive.Model.select Z M k

def claim (h : active Z k) (j : J) :=
  Sky.request Z (entry h).P (entry h).t (singletonRow D k j)

def cost (Z : D.Family) (raw : J → ℕ) (k j : J) :=
  if h : active Z k then ticks D (claim h j) else Adaptive.Model.cost Z raw k j

theorem absent (hq : Z k = .single q) (no : ¬Sky.Good q) : ¬active Z k := by
  rintro ⟨⟨u,hu,g,_⟩⟩
  obtain rfl := Profile.single.inj (hq.symm.trans hu)
  exact no g

theorem below (hq : Z k = .single q) (lo : low q) : ¬active Z k :=
  absent hq (fun g => (show D.ht q.i < D.height (D.mark q.k) from lo).ne' g.1)

theorem not_low (g : Sky.Good q) : ¬low q :=
  (show D.height (D.mark q.k) = D.ht q.i from g.1).not_gt

theorem carry (u : ¬active Z j) (v : ¬active Z k)
    (h : Due Z (Adaptive.Model.cost Z raw) (Adaptive.Model.select Z M) j k i b) :
    Due Z (cost Z raw) (select Z M) j k i b := by
  simpa only [Due,adjusted,quote,cost,select,dite_eq_right u,dite_eq_right v] using h

theorem data (h : active Z k) (hq : Z k = .single q) (j : J) :
    ∃ (P : ResidualPair D (row q)) (t : Option Shape), Sky.Good q ∧ Sky.Fits P t ∧
      select Z M k = Sky.menu P t ∧ (entry h).t = t ∧
      cost Z raw k j = ticks D (Sky.request Z P t (singletonRow D k j)) := by
  rw [select,cost,dite_eq_left h,dite_eq_left h]
  unfold claim
  obtain ⟨v,hv,g,P,t,f⟩ := entry h
  obtain rfl := Profile.single.inj (hq.symm.trans hv)
  exact ⟨P,t,g,f,rfl,rfl,rfl⟩

include reg hh
theorem present (hq : Z k = .single q) (g : Sky.Good q) : active Z k := by
  obtain ⟨P⟩ := g.2.1.pair
  obtain ⟨t,h⟩ := Sky.available reg hh g P
  exact ⟨⟨q,hq,g,P,t,h⟩⟩

theorem revised (hq : Z k = .single q) (g : Sky.Good q) :
    firstCount q (Isolated.revise Z (Adaptive.Model.count Z raw) k) = raw k := by
  have off : ¬Boost q := fun h => not_low g h.1
  have bad : ¬RSingle.Eligible q := fun h => h.2.1 g.2.1
  rw [Adaptive.Model.unchanged reg hh (Adaptive.Model.absent hq off),
    Adaptive.count_off (Adaptive.unchanged hq off),RSingle.off hq bad,PortLaw.unchanged hq off]
  exact DoubleSheet.changed_count hq g.2.1 (show D.height (D.mark q.k) = D.ht q.i from g.1).ge
    (fun z => not_low g z.1) raw

theorem menus (mat : matched Z raw)
    (sel : ∀ k (q : D.SinglePair k), Z k = .single q → Pick Z q (raw k))
    (v : LocalMenus Z (Adaptive.Model.count Z raw) (Adaptive.Model.select Z M)) :
    LocalMenus Z (Adaptive.Model.count Z raw) (select Z M) := by
  intro k j a q hq r
  by_cases h : active Z k
  · obtain ⟨P,t,g,f,m,y,_⟩ := data (M:=M) (raw:=raw) h hq j
    have high := (sel k q hq).high g.2.1 g.1
    rw [mat k h,y] at high
    rw [m,revised reg hh hq g,mat k h,y]
    exact Sky.realizes reg hh g f high
  rw [select,dite_eq_right h]
  exact v a q hq r

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg in
theorem mixed (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (rp : D.Represented (row p))
    (lo : low p) (hi : high q) (tw : twice D (row q)) (w : SheetsRich Z raw M) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have h := present reg hh hq (Sky.ordinary_good reg hh e o hg hi tw)
  obtain ⟨P,t,g,f,m,_,z⟩ := data (M:=M) (raw:=raw) h hq j
  have no := below hp lo
  have side (rev up : Bool) (pos : Sky.At (if rev then P.swap else P) p i b up) :
      Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
    let B := if rev then P.swap else P
    let u := Sky.fromSide t rev
    have fv : Sky.Fits B u := by
      cases rev
      · exact f
      exact Sky.Fits.swap reg hh g f
    obtain ⟨pay,peer⟩ := Sky.peer_paid reg hh a hp hq e o rp lo g w fv pos
    have cover : ticks D (Sky.request Z B u (singletonRow D k j)) ≤ cost Z raw k j := by
      rw [z]
      cases rev
      · exact le_rfl
      exact ticks_mono fun _ _ v => Sky.turn_request v
    have cap : adjusted Z (cost Z raw) j k ≤ (Sky.fee u up : ℝ) := by
      rw [adjusted,sub_le_iff_le_add]
      apply le_trans (Sky.balance reg hh a hp hq e g fv pos)
      apply add_le_add (le_refl _)
      exact add_le_add (by rw [cost,dite_eq_right no];exact pay) cover
    obtain ⟨c,d⟩ := Sky.price t rev up (Sky.not_fu g f) (Sky.mode q) peer
    unfold Due quote
    rw [m,select,dite_eq_right no,Sky.pick hh e o t P rev up pos,d,c,adjusted_symm Z _ j k]
    exact ⟨cap,cap⟩
  obtain ⟨u,d|d⟩ := Sky.placement hh e o P
  · exact side false u d
  exact side true u d

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher.mixed
