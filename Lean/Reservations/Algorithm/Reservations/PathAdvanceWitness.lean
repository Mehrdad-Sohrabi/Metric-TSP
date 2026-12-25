import Reservations.PathShared

/-!
# §6. The exact price allowed by the four path comparisons

Eliminating the real ledger variables gives a closed expression for the
largest possible tour bound. This lemma also constructs the variables
attaining it. The formula can be compared directly against a physical
tour, without any individual sign assumptions on local price gaps.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K : Labels n} {hc : IsMetric c} {r : Fin n}
  {links : CommonLinks L K} {W : Realized L tree} {g : Ledger} {u : TourTerms}

def requiredRank (links : CommonLinks L K) :=
  links.path - (2*Nsites L + L.missing/2 + (L.QO + L.QC) + L.HO)

def witnessPrice (room : ℝ) (C : Contacts L) (K : Labels n) (W : Realized L tree)
    (required mid : ℝ) :=
  ideal L K + ((rho:ℝ)+B)*Nsites L - payments W +
    ((rho:ℝ)+Bprime)*(L.missing/2) - Bprime*L.bridgeCredit +
    (rho:ℝ)*(L.QO+L.QC+L.HO) +
    (v:ℝ)*(room - required + ordinaryPay L) +
    ((B:ℝ)-Bprime)*C.total + mid

def sideUnits (C : Contacts L) :=
  (((B:ℝ)-Bprime)*C.total)/(B:ℝ)

def editLimit (L : D.Schedules hx) := ordinaryPay L / τ

theorem sideUnits_eq (C : Contacts L) :
    (B:ℝ)*sideUnits C = ((B:ℝ)-Bprime)*C.total := by
  rw [sideUnits,mul_div_cancel₀ _ (by norm_num [Column.B,Column.f,Column.zeta,
    Column.mu,Column.rho] : (B:ℝ) ≠ 0)]

theorem editLimit_eq (L : D.Schedules hx) : τ*editLimit L = ordinaryPay L := by
  rw [editLimit,mul_div_cancel₀ _ (by norm_num [τ,Price.τ,Column.v,Column.zeta,
    Column.mu,Column.rho] : τ ≠ 0)]

/-- The blocked part is counted on both sides of the comparison. It
cancels from the tree inequality and realizes the side-contact allowance. -/
def witnessLedger (room : ℝ) (C : Contacts L) (required : ℝ) : Ledger :=
  ⟨(f:ℝ)*sideUnits C,0,(f:ℝ)*sideUnits C,required,0,0,
    room - required,0,editLimit L,0,0⟩

def witnessTerms (C : Contacts L) (mid : ℝ) : TourTerms :=
  ⟨0,sideUnits C,0,0,Nsites L,2*Nsites L,
    -(zeta:ℝ)*((f:ℝ)*sideUnits C + editLimit L)-mid,0⟩

theorem witness_price_eq (room : ℝ) (C : Contacts L) (K : Labels n) (W : Realized L tree)
    (required mid : ℝ) :
    upper L K W (witnessLedger room C required) (witnessTerms C mid) =
      witnessPrice room C K W required mid := by
  have hb : (zeta:ℝ)*(f:ℝ)*sideUnits C = ((B:ℝ)-Bprime)*C.total := by
    rw [mul_comm (zeta:ℝ),← B_eq,sideUnits_eq]
  have he : (zeta:ℝ)*editLimit L = (v:ℝ)*ordinaryPay L := by
    rw [← normalize.2.2.1,mul_assoc,editLimit_eq]
  simp only [upper,witnessLedger,witnessTerms,witnessPrice]
  linarith only [hb,he]

theorem witness_tour (room : ℝ) (C : Contacts L) {required mid : ℝ}
    (paid : TourAt c (witnessPrice room C K W required mid))
    (hm : mid ≤ (v:ℝ)*middle links) :
    TourWitness links W C (witnessLedger room C required) (witnessTerms C mid) := by
  refine ⟨by simp [witnessLedger,witnessTerms],?_,?_,?_⟩
  · simp only [witnessLedger,witnessTerms]
    linarith only [hm]
  · simp only [witnessTerms]
    linarith only [sideUnits_eq C]
  rw [witness_price_eq]
  exact paid

/-- Every admissible ledger has at most this price. In particular
the specialized choice of witnesses loses no room at any of the four
comparison inequalities. -/
theorem witness_maximum {room : ℝ} {C : Contacts L} (hw : TourWitness links W C g u)
    (treeBound : requiredRank links ≤ g.W + g.U - g.Dplus + g.rank - g.XF)
    (localBound : g.rank+(1+T)*g.U+g.move+cs*g.affected ≤
      room+g.XF+g.XP)
    (editBound : τ*g.edit ≤ ordinaryPay L) :
    upper L K W g u ≤ witnessPrice room C K W (requiredRank links) ((v:ℝ)*middle links) := by
  have ht : (zeta:ℝ)*g.W = (zeta:ℝ)*u.test+(B:ℝ)*u.blocked := by
    rw [hw.total,B_eq]
    ring
  have hv : (zeta:ℝ) = (v:ℝ)+rho := by linarith only [v_eq]
  have ht' := congrArg (fun t : ℝ => t*(g.W-g.Dplus)) hv
  have a := mul_le_mul_of_nonneg_left treeBound v_pos.le
  have b := mul_le_mul_of_nonneg_left localBound v_pos.le
  have c' := mul_le_mul_of_nonneg_left editBound v_pos.le
  obtain ⟨h₁,_,h₃,h₄,_⟩ := normalize
  simp only [mul_add,← mul_assoc,h₁,h₃,h₄] at b c'
  unfold witnessPrice upper
  linarith only [a,b,c',ht,ht',hw.tokens,hw.triangle]

end Reservations.Paths.Global
#print axioms Reservations.Paths.Global.witness_price_eq
#print axioms Reservations.Paths.Global.witness_tour
#print axioms Reservations.Paths.Global.witness_maximum
