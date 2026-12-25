import Reservations.ZeroNextMenuPrice
/-! # §13. Physical roles and grouping for low unpaired single representations -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)

theorem match_of_right {x : Index.Label} {n : ℕ} {v : Port} {r : Role} {flag bit : Bool}
    (a : Codes q x n) (h : Index.right x v r flag bit) (once : ¬twice D (row q))
    (coin : x.form.coin = decide (coincidence q))
    (l : r = role q i k)
    (f : flag = (if k = i then true else if q.i = i then decide (D.Represented (D.mark q.i)) else false))
    (b : k ≠ i → bit = decide (D.ht i < D.ht k)) : Matches q i k v := by
  obtain ⟨u,t,d,c,o,p,z,w⟩ := h
  refine ⟨u.trans l,t.trans f,by simp [d],c.trans a.cat,by simp [o,once],p.trans a.off,
    fun ne => z.trans (b ne),fun _ _ => w.trans coin,by simp [←a.cat]⟩

theorem accepts {s : Index} {n : ℕ} {r : Form} (hh : D.Distinct) (lt : D.ht q.i < D.ht B.u)
    (no : ¬paired q) (once : ¬twice D (row q)) (rep : D.Represented (row q))
    (a : Codes q s.label n) (label : s.label.form = r) (rel : r.fits B) :
    Accepts q B (s.sheet (decide (owned q))) := by
  have ne : B.t ≠ B.u := fun e => B.lt.ne (congrArg _ e)
  have tu : q.i ≠ B.u := fun e => lt.ne (congrArg _ e)
  have tt : q.i ≠ B.t := (OneLow.panel B lt no).distinct hh |>.symm
  have coin := congrArg Form.coin label |>.trans (coin_read hh lt no once rel)
  obtain ⟨up,dn,full⟩ := Index.tags s (decide (owned q))
  obtain ⟨u,d⟩ := Index.ports s (decide (owned q))
  obtain ⟨main,f,g⟩ := Index.turns s
  constructor
  · intro _
    exact ⟨u,match_of_right a up once coin (by simp [role,ne,tu,tt])
      (by simp [ne,tu]) (by simp [B.lt.not_gt])⟩
  · intro _
    exact ⟨d,match_of_right a dn once coin (by simp [role,ne.symm,tu,tt])
      (by simp [ne.symm,tt]) (by simp [B.lt])⟩
  · intro own y _
    exact ⟨by rw [decide_eq_true own]; exact Index.complete s,
      match_of_right a full once coin (by simp [role]) (by simp) (by simp)⟩
  · by_cases own : owned q
    · exact fun _ => .inr (.inl ⟨rep,own⟩)
    rw [decide_eq_false own]
    exact fun eq => (main eq).elim
  · intro own
    rw [decide_eq_true own]
    exact ⟨f,g⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.accepts
