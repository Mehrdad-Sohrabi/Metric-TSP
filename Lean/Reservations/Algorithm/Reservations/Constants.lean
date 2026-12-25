import Std

/-!
# The price column and last division
All arithmetic in this file is exact. The closed proofs use the kernel's
decision procedure. Inputs follow Table 1 (`tab:parameters`) on page 124.
-/
namespace Reservations.Column
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rho : Rat := 0.07248769684326
def f : Rat := 0.16613627512437
def theta : Rat := 0.36585607696285
def y : Rat := 0.28299968382075
def y0 : Rat := 0.008671690877
def phi : Rat := 0.6115454222321
def xi : Rat := 0
def g : Rat := 0.00651091493233
def fH : Rat := 0.24534754919424
def aH : Rat := 0.49221429305524
def k0 : Rat := 0.21583021639667
def p : Rat := 0.54534359
def cQ : Rat := 2.01129818862913
def sigma1 : Rat := 0.02896584343742
def sig : Rat := 0.04456102899433
def ell : Rat := 0.29194765787278
def fixed : Rat := 0.00909977
def toll : Rat := 0.057301123259
def C : Rat := 20.06255747625979
def P : Rat := 64.3132501223476
def Br : Rat := 6.68438795845957
def r0 : Rat := 2.49446668672491
def rH : Rat := 3.00390964869543
def rB : Rat := 2.75833694256268
def C0 : Rat := 10.72376580473045
def CH : Rat := 11.11846140236784
def CB : Rat := 12.22648223911821
def delta : Rat := 0.9999998
def share : Rat := 1.35859708135837
def budget : Rat := 0.50000023
def ded : Rat := 0.04163678155737
def tadd : Rat := 0.04456082899433
def xiF : Rat := 0.01399977
def u : Rat := 0.00032802948651
def hp : Rat := 0.00444556682935
def alpha : Rat := 153.70209938788361
def peak : Rat := 6.55629784540905

def mu : Rat := 1 + rho
def chi : Rat := 1 / mu
def t : Rat := 2*p + (2-p)*rho
def b : Rat := 2-3*p
def J : Rat := p * mu
def gamma : Rat := J/t
def cStar : Rat := cQ + mu*gamma
def h : Rat := 1-fH-theta
def zeta : Rat := (mu + 0.0766505783826*rho)/3
def v : Rat := zeta-rho
def B : Rat := f*zeta
def R : Rat := 1 + B/v - 0.04774157897981
def d : Rat := R + (1 + (rho + chi*B)/v)/2
def K : Rat := 3.410407
def piHat : Rat := 0.5453406
def debit : Rat := mu*(p-piHat)
def precision : Rat := 1/10000000000000
def z : Rat := rho/(2+rho)
def Hrho : Rat := 1/(2*z*(1+z*z/3))
def Q : Rat := 2*d*chi + 2*peak-P*u
def h0 : Rat := 1/308
def avg : Rat := h0/2 + h0^2/(3*(1-h0))
def X : Rat := t*cStar*C
def W : Rat := 3*K*mu*J
def Z : Rat := t*(1/v + P + Q*Hrho)
def denom : Rat := 1 + X + W + Z
def S : Rat := p - 1/2 - debit - 2*p*avg - precision*(X+W) - t*P*Hrho*u^2/2
def lower : Rat := 0.04350669
def upper : Rat := 433.172
def saving : Rat := 0.000100437308
def ratio : Rat := 1.499899562692
def margin : Rat := lower/upper

theorem positive : 0 < p ∧ 0 < t ∧ 0 < Hrho ∧ 0 < Q ∧ 0 < v ∧ 0 < h ∧
    0 < gamma ∧ 0 < chi ∧ 0 < d ∧ 0 < P ∧ 0 < peak ∧ 0 < u ∧ 0 < C ∧ 0 < cStar :=
  by decide +kernel

theorem computation : lower < S ∧ 0 < denom ∧ denom < upper := by decide +kernel
theorem division : 0 < saving ∧ saving < margin ∧ margin < 1/9956 ∧
    3/2 - saving = ratio ∧ (lower - upper*saving)*10^15 = 60419024 := by decide +kernel
theorem unrounded : 3/2 - S/denom < 1.499899562165 := by decide +kernel

-- Coefficients after collecting all the terms that multiply H or the saving.
def extCost : Rat := cStar*C
def poleCost : Rat := 3*K*mu*gamma
def base : Rat := 1/v+P
def total : Rat := base + extCost + poleCost + Hrho*Q
def loss : Rat := (extCost + poleCost)*precision + Hrho*(P*u^2/2)
theorem regroup :
    1 + t*total = denom ∧ p - 1/2 - debit - 2*p*avg - t*loss = S ∧
    0 < lower ∧ 0 < upper ∧ 0 < Hrho * Q := by decide +kernel

end Reservations.Column
