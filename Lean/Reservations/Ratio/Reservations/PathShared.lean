import Reservations.PathReduction

/-!
# The path tour before cancellation
The scaled expression for W follows from the actual tour cost, the
triangle score and the two token counts, with the exact site prices.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K₀ : Labels n} {hc : IsMetric c} {r : Fin n}
  {a : Grid.Prices n} {links : CommonLinks L K₀} {W : Realized L tree}
  {C : Contacts L} {g : Ledger} {credit : D.Region → Bands.Region.Step n → ℝ}

def payments (W : Realized L tree) :=
  atSites L (fun i => (L.trial i).z+W.fixedLabel i+(B:ℝ)*tracked L i)

def ideal (L : D.Schedules hx) (K₀ : Labels n) :=
  3/2 + (1/(h:ℝ)-1)*overprice c x D.u - mergeGap c x K₀ D.u + (B:ℝ)/h*L.QO

def middle (links : CommonLinks L K₀) := (b:ℝ)/t*links.ledger.midLoss

theorem payments_eq (W : Realized L tree) :
    (v:ℝ)*atSites L (rawSite W) = ((rho:ℝ)+B)*Nsites L - payments W := by
  unfold payments Nsites atSites
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [rawSite]
  rw [mul_left_comm,mul_div_cancel₀ _ v_pos.ne']
  ring

theorem ideal_eq (links : CommonLinks L K₀) :
    (v:ℝ)*(raw links + bh*L.QO) = ideal L K₀ - tourOpt c + (v:ℝ)*middle links := by
  unfold raw ideal middle bh Grid.overRate Collection.invV
  push_cast
  have h' : 0 < (h:ℝ) := Search.threshold_pos
  have hv := v_pos
  field_simp
  ring

theorem normalize :
    (v:ℝ)*T = rho ∧ (v:ℝ)*bp = Bprime ∧ (v:ℝ)*τ = zeta ∧
    (v:ℝ)*cs = (Price.η:ℝ)*rho ∧ (v:ℝ)*jumpRate = (B:ℝ)-Bprime := by
  unfold T Price.T bp τ Price.τ cs jumpRate Bprime
  push_cast
  simp only [mul_div_cancel₀ _ v_pos.ne',and_self]

structure TourTerms where
  test : ℝ
  blocked : ℝ
  bypass : ℝ
  token : ℝ
  trackedPairs : ℝ
  fixed : ℝ
  score : ℝ
  bonus : ℝ

def upper (L : D.Schedules hx) (K₀ : Labels n) (W : Realized L tree)
    (g : Ledger) (u : TourTerms) :=
  ideal L K₀ + ((rho:ℝ)+Bprime)*(2*Nsites L+(L.missing/2-L.bridgeCredit)) -
  Bprime*u.fixed + (Price.η:ℝ)*rho*g.affected + (v:ℝ)*g.move +
  (rho:ℝ)*(L.bridgeCredit+g.W+(L.QO+L.QC)+g.U+L.HO-g.Dplus-Nsites L) -
  u.bonus-u.score-(B:ℝ)*u.token-(v:ℝ)*g.XP+(B:ℝ)*u.trackedPairs-payments W

structure TourWitness (links : CommonLinks L K₀) (W : Realized L tree)
    (C : Contacts L) (g : Ledger) (u : TourTerms) : Prop where
  total : g.W = u.test+(f:ℝ)*u.blocked
  triangle : (zeta:ℝ)*(u.test-g.Dplus-g.edit)+(B:ℝ)*u.bypass ≤
    u.score+u.bonus+(v:ℝ)*middle links
  tokens : (B:ℝ)*u.blocked ≤ (B:ℝ)*u.token+(B:ℝ)*(Nsites L-u.trackedPairs)+
    Bprime*(u.fixed-2*Nsites L)+((B:ℝ)-Bprime)*C.total+(B:ℝ)*u.bypass
  tour : TourAt c (upper L K₀ W g u)

theorem TourWitness.bound {u : TourTerms} (hw : TourWitness links W C g u) (hc : IsMetric c) :
    g.W ≤ raw links+bh*L.QO+T*(L.bridgeCredit+L.QO+L.QC+g.U+L.HO)+
    (T+bp)*(L.missing/2-L.bridgeCredit)+g.Dplus+g.move-g.XP+cs*g.affected+
    τ*g.edit+jumpRate*C.total+atSites L (rawSite W) := by
  have hh := tourOpt_le hc hw.tour
  unfold upper at hh
  have h' := Accounting.shared (base := ideal L K₀-tourOpt c)
    (CsQs := (Price.η:ℝ)*rho*g.affected) (Ip := g.move) (XP := g.XP)
    (Yb := L.missing/2-L.bridgeCredit) (db := L.bridgeCredit)
    (Q := L.QO+L.QC) (U := g.U) (HO := L.HO) hw.total B_eq v_eq
    hw.triangle hw.tokens (by linarith only [hh]) (payments_eq W)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := normalize
  apply le_of_mul_le_mul_left _ v_pos
  rw [mul_add]
  simp only [mul_add,mul_sub,← mul_assoc,h₁,h₂,h₃,h₄,h₅]
  have hi := ideal_eq links
  simp only [mul_add,← mul_assoc] at hi
  linarith only [h',hi]

end Reservations.Paths.Global
