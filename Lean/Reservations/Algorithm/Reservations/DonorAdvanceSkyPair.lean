import Reservations.DonorAdvanceSkyFunds
import Reservations.DonorAdvanceSkyQ

/-! # §13. The complete pair survives the change of ordinary profiles -/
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

variable (w : SheetsRich Z raw M)
    (v : LocalMenus Z (Adaptive.Model.count Z raw) (select Z M))
    (a : Adj Z k j) (e : D.mark k = D.mark j + D.value i b)
    (hq : Z k = .single q) (hp : Z j = .single p) (rp : D.Represented (row p))
    (atP : p.i = i) (g : Sky.Good q) (fit : Sky.Fits P t) (m : select Z M k = Sky.menu P t)

include reg hh a e hq hp atP
theorem fixed_low (lo : ¬Boost p) (hi : high q) :
    adjusted Z (cost Z raw) k j ≤ adjusted Z (HighRebate.cost Z raw) k j :=
  sub_le_sub_left (add_le_add
    (rebate reg hh a hq (fun h => (show D.height (D.mark q.k) = D.ht q.i from hi).not_gt h.1))
    (rebate reg hh a.symm hp lo)) _

include g fit m

include v rp in
theorem standard (ok : D.height (D.mark q.k) < D.ht i ∨ ¬twice D (row p)) :
    Due Z (cost Z raw) (select Z M) k j i b ∧ Due Z (cost Z raw) (select Z M) j k i b := by
  have E := edge reg hh a q p e
  have no : ¬Boost p := fun h => h.2.2 ⟨_,_,E.flip.lower hh atP⟩
  have mark := E.flip.owner hh atP
  rw [atP] at mark
  obtain ⟨mem,r,flag⟩ := v.partner reg hh a e hq hp g.2.1.repr rp atP
  have rate : DoubleSheet.Rate q (select Z M k) (1024 + (Sky.kind t).extra) :=
    m.symm ▸ Sky.rate reg hh g
  obtain ⟨u,y⟩ := rate mark ⟨j,e⟩ _ mem r flag
  have x := (Sky.complete_amount reg hh a hq hp atP e g fit).1
  have z := (fixed_low (raw:=raw) reg hh a e hq hp atP no g.1).trans
    ((HighRebate.old ..).trans (Turning.actual reg hh a e hq hp atP g.1 ok raw))
  have bound := z.trans (add_le_add (le_refl _) x)
  unfold Due quote
  rw [adjusted_symm Z _ k j]
  exact ⟨bound.trans (by exact_mod_cast y),bound.trans (by exact_mod_cast u)⟩

include w in
theorem special (lo : lowPair p) (tw : twice D (row p)) :
    Due Z (cost Z raw) (select Z M) k j i b ∧ Due Z (cost Z raw) (select Z M) j k i b := by
  have E := edge reg hh a q p e
  have no : ¬Boost p := fun h => h.2.2 lo.2
  have un : (Sky.mode q).form.info.col = false := by
    rw [←Sky.mode_key g,(DoubleSheet.data reg hh g.2.1).1,EmptyRow.col,E.same]
    exact decide_eq_false (DoubleSheet.upper_absent reg hh lo.1 tw)
  have mark := E.flip.owner hh atP
  rw [atP] at mark
  have y : ((select Z M k).pick (D.value i b)).side.port =
      (Sky.sheet (Sky.kind t) (Sky.mode q)).full.side.port := by
    rw [m,Sky.menu,DoubleSheet.q_lookup hh _ _ mark ⟨j,e⟩]
  have u : ((select Z M j).pick (D.value i b)).side.port = Absent.p11 := by
    rw [select,dite_eq_right (below hp lo.1),Adaptive.Model.select,
      dite_eq_right (Adaptive.Model.absent hp no)]
    exact HighRebate.paired_position reg hh a e hp g.2.1.repr atP w lo tw
  have z := (fixed_low (raw:=raw) reg hh a e hq hp atP no g.1).trans
    (HighRebate.covered_bound reg hh a e hq hp g.2.1.repr atP g.1 raw)
  have lim := Sky.complete_covered reg hh a hq hp atP e g fit
  obtain ⟨x',y'⟩ := Sky.special_price (Sky.kind t) (Sky.mode q) un
  have x1 := Nat.cast_le (α:=ℝ) |>.mpr x'
  have x2 := Nat.cast_le (α:=ℝ) |>.mpr y'
  push_cast at x1 x2
  unfold Due quote
  rw [adjusted_symm Z _ k j,y,u]
  constructor <;> linarith only [z,lim,x1,x2]

omit g fit m in
include w v rp in
theorem pair (old : LocalMenus Z (Adaptive.Model.count Z raw) (Adaptive.Model.select Z M))
    (rq : D.Represented (row q)) (pick : Pick Z q (raw k)) :
    Due Z (cost Z raw) (select Z M) k j i b ∧ Due Z (cost Z raw) (select Z M) j k i b := by
  by_cases h : active Z k
  · obtain ⟨P,t,g,fit,m,_,_⟩ := data (M:=M) (raw:=raw) h hq j
    by_cases ok : D.height (D.mark q.k) < D.ht i ∨ ¬twice D (row p)
    · exact standard reg hh v a e hq hp rp atP g fit m ok
    obtain ⟨x,y⟩ := not_or.mp ok
    obtain ⟨lo,_⟩ := below_if_high reg hh a e q p atP g.1 x
    exact special reg hh w a e hq hp atP g fit m lo (not_not.mp y)
  have n : ¬active Z j := by
    apply absent hp
    intro u
    have mate : paired p := ⟨_,_,(edge reg hh a q p e).flip.lower hh atP⟩
    exact not_low u (DoubleSheet.low_pair reg hh mate u.2.1)
  have z := Adaptive.Model.pair reg hh w old a e hq hp rq rp atP pick
  exact ⟨carry h n z.1,carry n h z.2⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher.pair
