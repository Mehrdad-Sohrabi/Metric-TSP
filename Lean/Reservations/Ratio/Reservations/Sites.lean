import Std

/-!
# Pricing the members of a removal

Arithmetic for the site comparison in “Reservations and parity correction for metric TSP”
(Sections 10–12). All decimals denote exact rationals. The variables `z`, `E`, `j`
are the rate, total excess and excess at the small member. Source lines refer to
`Manuscript/Draft.tex`. Numbered equations refer to the supplied PDF.
-/
namespace Reservations.Sites

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/- Table 1 (`tab:parameters`), parameter column in lines 91–109. -/
def ρ : Rat := 0.07248769684326
def f : Rat := 0.16613627512437
def θ : Rat := 0.36585607696285
def y : Rat := 0.28299968382075
def φ : Rat := 0.6115454222321
def fH : Rat := 0.24534754919424
def aH : Rat := 0.49221429305524
def κ : Rat := 0.21583021639667
def p : Rat := 0.54534359
def cQ : Rat := 2.01129818862913
def u : Rat := 0.00032802948651
def τ : Rat := 0.00444556682935
def P : Rat := 64.3132501223476
def Br : Rat := 6.68438795845957
def r₀ : Rat := 2.49446668672491
def rH : Rat := 3.00390964869543
def rB : Rat := 2.75833694256268
def b₀ : Rat := 1.35859708135837

/- Price parameters, lines 455–479 and 3908–3960. -/
def μ := 1 + ρ
def χ := 1 / μ
def q := θ / (1 - θ)
def t := 2 * p + (2 - p) * ρ
def γ := p * μ / t
def σ := (2 - 3 * p) * ρ / t
def cStar := cQ + μ * γ
def ζ := (μ + 0.0766505783826 * ρ) / 3
def v := ζ - ρ
def B := f * ζ
def R := 1 + B / v - 0.04774157897981
def d := R + (1 + (ρ + χ * B) / v) / 2
def L := d - b₀
def h := 1 - fH - θ
def ω := B / (v * h)
def ωb := ρ / v
def β := 2 * b₀ - ωb
def b₁ : Rat := 2.6
def fee : Rat := 0.073
def ds := ρ - u
def rp := ds / (1 + u)
def Bp := 2 * (d - μ * γ) - (2 * μ * γ + max (2 * b₀) ωb) * θ
def Bplus := 2 * R - (2 * d + ωb) * θ
def W₀ := R - (2 * (d - R) + ωb) * θ - fee
def G₂ := 2 * R - (2 * max b₀ (d - R) + ωb) * θ - 2 * fee
def zc := 1 - θ
def α (z : Rat) : Rat := if z < zc then q * z / (1 - z) else 1
def posPart (x : Rat) := max 0 x

/- The six-term lower logarithm bound in the cap recovery. -/
def logLower (a : Rat) : Rat :=
  2 * (a + a ^ 3 / 3 + a ^ 5 / 5 + a ^ 7 / 7 + a ^ 9 / 9 + a ^ 11 / 11)
def logUpper (a : Rat) := logLower a + 2 * a ^ 13 / (13 * (1 - a ^ 2))
def Aτ := (P - 3.74) * logLower (ds / (μ + 1 + u)) / 2
def LN := (P - 3.74) * τ * ds

/- Equations for the signed comparison, lines 4039–4049. -/
def w (z : Rat) := (1 + u) * z - ds * (1 + 2 * z)
def A₀ (z : Rat) :=
  2 + (ρ + B - z) / v + 2 * d * (1 + z) - ω * min h (posPart (1 - z - θ))
    + if zc ≤ z then (1 - χ) * B / v else 0
def D (z E : Rat) :=
  P * posPart (w z - ds * E / 2) - 24.55 * posPart (ds * E / 2 - w z)
    + Br * E + ωb * (1 - z) + Aτ * min E τ - LN - A₀ z - d * E
def Dlow (z E : Rat) := D z E + σ * (1 - z - θ)

/-- The basic tests for the premium allowance and the sign at low and medium sites. -/
theorem premium_tests :
    0.4 * P * f * (1 - u / ρ) > max (1 / v) ((1 - f) * (1 / v + (2 - 3*p) / t)) ∧
    24.55 * fH * (1 - u / ρ) > 1 / v ∧
    f > rp * (1 + 2 * f + (y + 1) / 2) ∧
    2 * R > d ∧ d - R > γ ∧ d - μ * γ > b₀ ∧
    0.020 < σ ∧ σ < 0.03 ∧ 1 - f < 0.845 ∧ θ < h := by decide +kernel

/- Member prices at low and medium sites. -/
def curve (r e : Rat) := 2 + e - r * (2 - e) * (2 + (1 - φ) * e) / (4 + e)
def curveSlope (r e : Rat) := 1 + r * (1 - φ + 12 * (2 * φ - 1) / (4 + e) ^ 2)
def Sm (e : Rat) := cQ * χ * max φ (curve rH e / e) + γ / 2
def Sh := max (Sm y) (Sm aH)
def Ss := cStar * χ * φ + γ / 2
def Sb := cQ * χ * φ
def S := max Sb (max (Sh - γ / 2) (Sm 1 - γ / 2))
def yPlus := y + 0.0735
def mixed (e : Rat) :=
  χ * (cStar * max (φ * e) (curve r₀ y + curveSlope r₀ y * (e-y)) + cQ * φ * e) / 2
    + γ * e / 2
def U := 1 - κ
def c := cQ * α κ

theorem exterior_tests :
    curveSlope rH 1 > curve rH 1 ∧ φ > 0.5 ∧ yPlus < aH ∧ yPlus < 0.39 ∧
    (2 - 1 / 0.9661) * rH * (2 - yPlus) > 4 + yPlus ∧ φ * y > curve r₀ y ∧
    rB > 2 ∧ rH > rB ∧ rB * (2 + (1 - φ) * y) > 4 + y ∧
    rB * (2 + (1 - φ) * 2) > 6 := by decide +kernel

def mediumMargin (z j e : Rat) :=
  D z (j + e) + min 0.5 (2 * θ * c) + min (γ * (1-z)) (c * (1+κ)) - γ * j / 2
    - cQ * α z * (2 + 2*z + 2*θ + j + e) - Sb * j - S * e

theorem mediumEndpoints :
    ∀ z ∈ [κ, fH], ∀ j ∈ [0, y], ∀ e ∈ [0, y, 1], 0 < mediumMargin z j e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro z hz j hj e he
  rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;> decide +kernel

def twoSmallMargin (z E price : Rat) := D z E - price * (2 + 2*z + 2*θ + E) - Sb * E

theorem twoSmallEndpoints :
    (∀ z ∈ [fH, (0.5 : Rat)], ∀ E ∈ [0, 2*y], 0 < twoSmallMargin z E (cQ * α z)) ∧
    (∀ z ∈ [(0.5 : Rat), zc, 1], ∀ E ∈ [0, 2*y], 0 < twoSmallMargin z E cQ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro z hz E hE
    rcases hz with rfl | rfl <;> rcases hE with rfl | rfl <;> decide +kernel
  · intro z hz E hE
    rcases hz with rfl | rfl | rfl <;> rcases hE with rfl | rfl <;> decide +kernel

/- Head-table inputs. The rational entries come from the supplied prices.py.
   Rows are refined to the common partition. This section checks consequences
   of the table and does not certify its derivation from vertex enumeration. -/
structure HeadRow where
  lo : Rat
  hi : Rat
  K : Rat
  assigned : Rat

def headRows : List HeadRow := [
  ⟨0, 0.0091, 3.410407, 1.00000⟩,
  ⟨0.0091, 0.0092, 3.411301, 1.00000⟩,
  ⟨0.0092, 0.0094, 3.413089, 1.00000⟩,
  ⟨0.0094, 0.0095, 3.413983, 1.00000⟩,
  ⟨0.0095, 0.0096, 3.414878, 1.00000⟩,
  ⟨0.0096, 0.0098, 3.416670, 1.00000⟩,
  ⟨0.0098, 0.010, 3.418462, 1.00000⟩,
  ⟨0.010, 0.011, 3.427449, 1.00000⟩,
  ⟨0.011, 0.012, 3.436475, 1.00000⟩,
  ⟨0.012, 0.013, 3.445540, 1.00000⟩,
  ⟨0.013, 0.014, 3.454644, 1.00000⟩,
  ⟨0.014, 0.015, 3.463788, 1.00000⟩,
  ⟨0.015, 0.016, 3.472971, 1.00000⟩,
  ⟨0.016, 0.017, 3.482194, 1.00000⟩,
  ⟨0.017, 0.018, 3.491457, 1.00000⟩,
  ⟨0.018, 0.019, 3.500761, 1.00000⟩,
  ⟨0.019, 0.020, 3.510105, 1.00000⟩,
  ⟨0.020, 0.021, 3.519491, 1.00000⟩,
  ⟨0.021, 0.022, 3.528917, 1.00000⟩,
  ⟨0.022, 0.023, 3.538384, 1.00000⟩,
  ⟨0.023, 0.024, 3.547894, 1.00000⟩,
  ⟨0.024, 0.026, 3.567038, 1.00000⟩,
  ⟨0.026, 0.028, 3.586351, 1.00000⟩,
  ⟨0.028, 0.030, 3.605835, 1.00000⟩,
  ⟨0.030, 0.032, 3.625493, 1.00000⟩,
  ⟨0.032, 0.034, 3.645325, 1.00000⟩,
  ⟨0.034, 0.036, 3.665335, 1.00000⟩,
  ⟨0.036, 0.038, 3.685525, 1.00000⟩,
  ⟨0.038, 0.040, 3.705896, 1.00000⟩,
  ⟨0.040, 0.0405, 3.711017, 1.00000⟩,
  ⟨0.0405, 0.0410, 3.716150, 1.00000⟩,
  ⟨0.0410, 0.0415, 3.721294, 1.00000⟩,
  ⟨0.0415, 0.042, 3.726450, 1.00000⟩,
  ⟨0.042, 0.0425, 3.731618, 1.00000⟩,
  ⟨0.0425, 0.0430, 3.736797, 1.00000⟩,
  ⟨0.0430, 0.0435, 3.741988, 1.00000⟩,
  ⟨0.0435, 0.044, 3.747191, 1.00000⟩,
  ⟨0.044, 0.0445, 3.752405, 1.00000⟩,
  ⟨0.0445, 0.0450, 3.757631, 1.00000⟩,
  ⟨0.0450, 0.0455, 3.762869, 1.00000⟩,
  ⟨0.0455, 0.046, 3.768119, 1.00000⟩,
  ⟨0.046, 0.0465, 3.773381, 1.00000⟩,
  ⟨0.0465, 0.0470, 3.778655, 1.00000⟩,
  ⟨0.0470, 0.0475, 3.783940, 1.00000⟩,
  ⟨0.0475, 0.048, 3.789238, 1.00000⟩,
  ⟨0.048, 0.0485, 3.794548, 1.00000⟩,
  ⟨0.0485, 0.0490, 3.799869, 1.00000⟩,
  ⟨0.0490, 0.0495, 3.805203, 1.00000⟩,
  ⟨0.0495, 0.050, 3.810552, 1.00000⟩,
  ⟨0.050, 0.0505, 3.815915, 1.00000⟩,
  ⟨0.0505, 0.0510, 3.821291, 1.00000⟩,
  ⟨0.0510, 0.0515, 3.826678, 1.00000⟩,
  ⟨0.0515, 0.052, 3.832078, 1.00000⟩,
  ⟨0.052, 0.0525, 3.837490, 1.00000⟩,
  ⟨0.0525, 0.0530, 3.842915, 1.00000⟩,
  ⟨0.0530, 0.0535, 3.848352, 0.99971⟩,
  ⟨0.0535, 0.054, 3.853801, 0.99900⟩,
  ⟨0.054, 0.0545, 3.859263, 0.99829⟩,
  ⟨0.0545, 0.0550, 3.864738, 0.99757⟩,
  ⟨0.0550, 0.0555, 3.870225, 0.99686⟩,
  ⟨0.0555, 0.056, 3.875725, 0.99615⟩,
  ⟨0.056, 0.0565, 3.881237, 0.99544⟩,
  ⟨0.0565, 0.0570, 3.886763, 0.99473⟩,
  ⟨0.0570, 0.0575, 3.892301, 0.99402⟩,
  ⟨0.0575, 0.058, 3.897851, 0.99331⟩,
  ⟨0.058, 0.060, 3.920183, 0.99013⟩,
  ⟨0.060, 0.063, 3.954071, 0.98553⟩,
  ⟨0.063, 0.066, 3.988435, 0.98112⟩,
  ⟨0.066, 0.069, 4.023285, 0.97671⟩,
  ⟨0.069, 0.072, 4.058629, 0.97231⟩,
  ⟨0.072, 0.076, 4.106539, 0.96629⟩,
  ⟨0.076, 0.080, 4.155366, 0.96046⟩,
  ⟨0.080, 0.084, 4.205135, 0.95464⟩,
  ⟨0.084, 0.086, 4.230380, 0.95206⟩,
  ⟨0.086, 0.088, 4.255870, 0.94916⟩,
  ⟨0.088, 0.093, 4.320688, 0.94144⟩,
  ⟨0.093, 0.095, 4.347080, 0.93903⟩,
  ⟨0.095, 0.097, 4.373732, 0.93615⟩,
  ⟨0.097, 0.099, 4.400647, 0.93327⟩,
  ⟨0.099, 0.101, 4.427829, 0.93039⟩,
  ⟨0.101, 0.103, 4.455280, 0.92752⟩,
  ⟨0.103, 0.105, 4.483005, 0.92465⟩,
  ⟨0.105, 0.107, 4.511006, 0.92178⟩,
  ⟨0.107, 0.109, 4.539289, 0.91892⟩,
  ⟨0.109, 0.111, 4.567856, 0.91607⟩,
  ⟨0.111, 0.113, 4.596711, 0.91321⟩,
  ⟨0.113, 0.115, 4.625858, 0.91036⟩,
  ⟨0.115, 0.117, 4.655301, 0.90752⟩,
  ⟨0.117, 0.119, 4.685045, 0.90468⟩,
  ⟨0.119, 0.121, 4.715092, 0.90184⟩,
  ⟨0.121, 0.123, 4.745448, 0.89901⟩,
  ⟨0.123, 0.125, 4.776115, 0.89618⟩,
  ⟨0.125, 0.127, 4.807100, 0.89335⟩,
  ⟨0.127, 0.129, 4.838405, 0.89053⟩,
  ⟨0.129, 0.131, 4.870036, 0.88771⟩,
  ⟨0.131, 0.133, 4.901997, 0.88490⟩,
  ⟨0.133, 0.135, 4.934303, 0.88209⟩,
  ⟨0.135, 0.137, 4.966961, 0.87928⟩,
  ⟨0.137, 0.139, 4.999964, 0.87648⟩,
  ⟨0.139, 0.141, 5.033316, 0.87368⟩,
  ⟨0.141, 0.143, 5.067021, 0.87089⟩,
  ⟨0.143, 0.145, 5.101086, 0.86810⟩,
  ⟨0.145, 0.147, 5.138979, 0.86531⟩,
  ⟨0.147, 0.149, 5.208217, 0.86253⟩,
  ⟨0.149, 0.150, 5.243422, 0.86127⟩,
  ⟨0.150, 0.151, 5.279027, 0.85988⟩,
  ⟨0.151, 0.152, 5.315037, 0.85849⟩,
  ⟨0.152, 0.153, 5.351459, 0.85710⟩,
  ⟨0.153, 0.154, 5.388300, 0.85572⟩,
  ⟨0.154, 0.155, 5.425568, 0.85433⟩,
  ⟨0.155, 0.156, 5.463268, 0.85295⟩,
  ⟨0.156, 0.157, 5.501409, 0.85156⟩,
  ⟨0.157, 0.158, 5.539997, 0.85018⟩,
  ⟨0.158, 0.159, 5.579041, 0.84880⟩,
  ⟨0.159, 0.160, 5.618548, 0.84742⟩,
  ⟨0.160, 0.161, 5.658525, 0.84604⟩,
  ⟨0.161, 0.162, 5.698981, 0.84466⟩,
  ⟨0.162, 0.163, 5.739925, 0.84329⟩,
  ⟨0.163, 0.164, 5.781364, 0.84191⟩,
  ⟨0.164, 0.165, 5.823308, 0.84054⟩,
  ⟨0.165, 0.166, 5.865764, 0.83909⟩,
  ⟨0.166, 0.167, 5.908743, 0.83615⟩,
  ⟨0.167, 0.168, 5.952253, 0.83312⟩,
  ⟨0.168, 0.169, 5.996304, 0.83030⟩,
  ⟨0.169, 0.170, 6.040905, 0.82727⟩,
  ⟨0.170, 0.175, 6.272526, 0.81371⟩,
  ⟨0.175, 0.180, 6.519506, 0.80395⟩,
  ⟨0.180, 0.185, 6.783353, 0.79420⟩,
  ⟨0.185, 0.190, 7.065777, 0.78447⟩,
  ⟨0.190, 0.195, 7.368724, 0.77477⟩,
  ⟨0.195, 0.200, 7.694419, 0.76509⟩,
  ⟨0.200, 0.202, 7.831626, 0.76264⟩,
  ⟨0.202, 0.204, 7.973058, 0.75877⟩,
  ⟨0.204, 0.206, 8.118905, 0.75490⟩,
  ⟨0.206, 0.208, 8.269371, 0.75103⟩,
  ⟨0.208, 0.210, 8.424670, 0.74716⟩,
  ⟨0.210, 0.212, 8.585030, 0.74329⟩,
  ⟨0.212, 0.214, 8.750696, 0.73943⟩,
  ⟨0.214, 0.216, 8.921925, 0.73557⟩,
  ⟨0.216, 0.218, 9.098994, 0.73171⟩,
  ⟨0.218, 0.220, 9.282197, 0.72666⟩,
  ⟨0.220, 0.222, 9.471849, 0.72104⟩,
  ⟨0.222, 0.224, 9.668284, 0.71544⟩,
  ⟨0.224, 0.226, 9.871863, 0.70985⟩,
  ⟨0.226, 0.228, 10.082971, 0.70427⟩,
  ⟨0.228, 0.230, 10.302021, 0.69871⟩,
  ⟨0.230, 0.232, 10.529458, 0.69316⟩,
  ⟨0.232, 0.234, 10.765758, 0.68762⟩,
  ⟨0.234, 0.236, 11.011436, 0.68210⟩,
  ⟨0.236, 0.238, 11.267047, 0.67659⟩,
  ⟨0.238, 0.240, 11.533190, 0.67109⟩]

def fullCoeff (row : HeadRow) := 3.410407 / row.K
def r := 3 * γ / 2
def T := cQ * χ - cStar * χ * φ + c
def Spr := T - γ / 2
def Astar := σ * (U - q * κ)
def Fterm (a H : Rat) (row : HeadRow) (x : Rat) :=
  a * x + γ * fullCoeff row * (H - 3*x) / 2
def Fh (a H : Rat) :=
  headRows.foldr (fun row acc =>
    min (min (Fterm a H row row.lo) (Fterm a H row row.hi)) acc) (0.240 * a)
def Gstar := Fh Spr U

theorem GstarLower : 0.1199315111154 < Gstar := by decide +kernel

/- The two branches in lines 5662–5742. The booleans stand for one of
   the two rate formulas and the presence of a nonprincipal increment. -/
def E₀ (z : Rat) := 2 * w z / ds
def lambdaS : Rat := 2.70
def lam : Rat := lambdaS * 0.05804 / 0.734
def Q := Br - d - cQ * χ - P * ds / 2

def tent (z : Rat) := 0.91 - 40 * posPart (zc - z) - 14 * posPart (z - zc)
def improvement (lower : Bool) (z E : Rat) :=
  if lower then
    0.170 - 12 * (z - fH) - 0.4 * posPart (2 - E) - 0.2 * posPart (E - 2)
  else tent z - lam * posPart (E₀ z - E)

def capped (hz : Rat) :=
  min (0.14 * T) (min hz (min (T*0.06 + 0.95*(hz-r*0.06))
    (min (T*0.08 + 0.87*(hz-r*0.08)) (T*0.10 + 0.69*(hz-r*0.10)))))

def highMargin (lower second : Bool) (z E : Rat) : Rat :=
  let M := 1 + z + if second then θ else 0
  let hz := γ * (1 - z) / 2
  let J := ω * min h (min θ (min (z - fH) (1 - z)))
  let J₃ := min (0.48 * (1 - z)) (d * θ - 2 * L * (1 - z))
  let Flo := min (c * U + Gstar) (T * y + (cQ - r/2)*(2*U - M - y))
  let K := if second then Bplus - fee + (if lower then 0 else J₃) else J
  let H := if second then (if lower then 0 else 2*L*(1-z))
           else if lower then 0.845 * (1-z) else 3*hz + capped hz
  let A := if second then (if lower then 0 else (γ+σ)*θ)
           else if lower then hz + 0.12*(1-z) else hz
  let mid := if second then Gstar else if lower then Flo else Fh T (U+1-z)
  let D₀ := c*M + H
  let D₁₂ := r*U + c*(M-2*U) + mid + Astar + A
  let D₃ := r*U + (cQ-r/3-c)*(3*U-M-y) + (T-c)*y + Astar + A
  D z E - cQ*χ*(E + min E 2) - cQ*α z*(M+E) - c*M
    + K + min D₀ (min D₁₂ D₃) + improvement lower z E

def bothBranches (lower : Bool) (z E bound : Rat) : Prop :=
  bound < highMargin lower false z E ∧ bound < highMargin lower true z E

/-- Lines 6090–6100. Both formulas are tested at the common endpoint 1/2.
    All bounds, including the tight one at fH, are strict. -/
theorem highEndpoints :
    bothBranches true fH 2 0.000000200 ∧
    bothBranches true 0.5 (E₀ 0.5) 1.542 ∧
    bothBranches false 0.5 (E₀ 0.5) 1.805 ∧
    bothBranches false zc (E₀ zc) 0.00743 ∧
    bothBranches false 1 (E₀ 1) 1.092 := by
  unfold bothBranches
  decide +kernel

/-- Scalar side conditions for the interpolation in lines 6046–6086. -/
theorem highSlopes :
    0.61 < zc ∧ zc < 0.70 ∧ tent 0.61 < 0 ∧ tent 0.70 < 0 ∧
    0.93 < lam * (1 + zc + E₀ zc - 0.283 - 1.101) - lambdaS * (zc + 0.07220) ∧
    lam * (q * (1 + zc + E₀ zc - 0.283) / (1-zc)^2 + (1 + 2*((1+u)/ds-2)))
      - lambdaS < 16 ∧
    lambdaS < lam * (1 + 2*((1+u)/ds-2)) ∧ 2 < E₀ fH ∧
    Q - cQ * (α fH + χ) + Aτ * τ / 2 + 0.4 + lam < 0 ∧
    max (cQ*q + 0.2) cQ < Br - d - cQ*χ - 24.55*ds/2 ∧
    0 < Q - cQ * α fH - 0.2 ∧ Q - cQ*q + lam < 0 := by decide +kernel

/- Low-site prices, lines 4717–4809. All table breakpoints are checked
   with the right-hand coefficient, the smaller credit at jumps. -/
def G := 3 * γ * (1-fH) / 2
def g₀ := G / 2
def G₁ := G - γ * (1-f) / 2
def G₂credit := G₁ - γ * (fH-f) / 2
def η₀ : Rat := 0.17
def Mℓ := min β b₁
def chosen (z : Rat) := σ * (1-z-q*z)
def Clambda (z a e : Rat) := max (cQ*q*z) (2*cQ*q*z - (cQ-a)*(1-3*z-e))
def Pa (z : Rat) := 3*γ*(1-z)/2 - Clambda z γ y + chosen z
def Pb (z e : Rat) := γ*(1-z) - Clambda z (γ/2) e
def bonus (a j H : Rat) := γ * (φ*j + a * posPart (H - (3+φ)*j)) / 2
def needy (j : Rat) := min 0.1155 ((Mℓ-γ)*θ-G-γ*η₀-0.000001+0.020+γ*j)
def assigned (j : Rat) : Rat := if j < 0.23 then 0.0915 else 0.057
def liftAmount (j : Rat) : Rat := if j < 0.180 then 0.030 else if j < 0.240 then 0.020 else 0

def twoNeedy (z j a : Rat) :=
  Dlow z (2*j) + 2 * (γ*(1-z)/2 + g₀ + bonus a j (1-z-θ+η₀) - Ss*j) + needy j
def twoAssigned (z j a : Rat) :=
  Dlow z (2*j) + 2 * (Pa z + bonus a j (1-z) - Ss*j) + assigned j

def oneNeedy (mix : Bool) (z j a e : Rat) :=
  Dlow z (j+e) + γ*(1-z)/2 + bonus a j (1-z) + min 0.084 (γ*(j+e)/2)
    + min G (G₂credit + Pb z e) + (if mix then γ/5 else 0)
    - Ss*j - (if mix then mixed e else Sh*e)
def oneAssigned (mix : Bool) (z j a e : Rat) :=
  let other := if mix then min (γ*(1-z) + liftAmount j)
                            (3*γ*(1-z)/2 - Clambda z (3*γ/4) e + chosen z)
               else min (γ*(1-z)/2 + liftAmount j) (Pb z e + chosen z)
  Dlow z (j+e) + Pa z + bonus a j (1-z) + 0.005 + min 0.120 (γ*(j+e)/2) + other
    - Ss*j - (if mix then mixed e else Sh*e)

def lowTest (z j a ahat : Rat) : Bool :=
  decide (0.01486 < twoNeedy z j a ∧ 0.00951 < twoAssigned z j ahat ∧
    0.001039 < oneNeedy true z j a y ∧ 0.001039 < oneNeedy true z j a (y+0.025) ∧
    0.000171 < oneNeedy false z j a (y+0.025) ∧ 0.000171 < oneNeedy false z j a aH ∧
    0.000988 < oneAssigned true z j ahat y ∧ 0.000988 < oneAssigned true z j ahat yPlus ∧
    0.000000200 < oneAssigned false z j ahat yPlus ∧
    0.000000200 < oneAssigned false z j ahat aH)

def incomingTest (z : Rat) (row : HeadRow) (j : Rat) : Bool :=
  decide (liftAmount row.lo <
    γ/2 * (fullCoeff row * (1-z+0.37-(3+φ)*j) - row.assigned * posPart (1-z-(3+φ)*j)))

def rowTest (z : Rat) (row : HeadRow) : Bool :=
  lowTest z row.lo (fullCoeff row) row.assigned &&
  incomingTest z row row.lo && incomingTest z row row.hi

def atExcess (z j : Rat) : Bool :=
  match headRows.find? (fun row => decide (j < row.hi)) with
  | none => lowTest z j 0 0
  | some row => lowTest z j (fullCoeff row) row.assigned

def otherLowTests (z : Rat) :=
  [0, 0.180, 0.230, 0.240, y, (1-z)/(3+φ), (1-z-θ+η₀)/(3+φ)].all (atExcess z)

theorem extraLowEndpoints : otherLowTests f = true ∧ otherLowTests κ = true := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem allLowRows_f : headRows.all (rowTest f) = true := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem allLowRows_κ : headRows.all (rowTest κ) = true := by decide +kernel

/- Separate arithmetic checks used in the construction of the attachments
   and in the interpolation between the two low-site endpoints. -/
def z₁ := f + 0.0044
def z₂ := f + 0.0064
def aStar := 1 - κ - q * κ
def slope := P*(1-2*ρ) - ωb - 2*d + 1/v -
  2 * ((2+q/2)*γ + 2*cQ*q + 3*cQ) - 0.03*(3+2*q)
def Fs := cQ * q * κ

theorem lowSlopeAndAssignments :
    0.125 < (z₁-f)*slope ∧ 0.125+fee < (z₂-f)*slope ∧ z₂ < κ ∧
    θ < aStar ∧ 1+κ+aH < 3*aStar ∧ 1+κ+θ+aH < 4*aStar ∧
    Fs < (cQ-2*γ/3)*(2-4*κ-θ-aH) ∧ 2*γ < cQ ∧ 0.65 < aStar ∧
    0.4 < 1-κ-θ ∧ 2*θ < 1-fH ∧ 2*γ < b₁ ∧ 0.4536*γ < g₀ ∧ g₀ < G₁ := by
  decide +kernel

def hb := γ*(θ+η₀)/2
def B₂ := min Bplus (min (R-(d-R+ωb)*θ) (2*θ*cQ))
def Fp := cQ*q*z₂
def BN := min (2*R-(d+ωb)*θ) (min (R-(posPart (d-R-1.5*γ)+ωb)*θ) (min (2*θ*cQ) 1.015))
def BS := min (Bplus+γ*(1-fH-θ)) (min (R-(d-R+ωb-0.6*γ)*θ) (2*θ*cQ))
def BA := min (2*R-(d+ωb)*θ) (min (2*θ*cQ) G₂)
def BM := min Bplus (min (R-(d-R+ωb-0.020)*θ) (2*θ*cQ))

/-- Every entry in the budget table at lines 4951–4958 pays the fee,
    including the outside-assignment rows. -/
theorem secondaryBudgets :
    2*g₀ + 2*hb + 0.1155 + fee < BN ∧
    G + γ*θ + 0.084 + fee < BS ∧
    G₁ + γ*θ + 0.125 + fee < B₂ ∧
    Fp + G₁ + γ*θ + 0.125 + fee < BA ∧
    γ * max 0.9072 (θ+0.4536) + 0.125 + fee < B₂ ∧
    Fp + γ*θ + 0.125 + fee < Bplus ∧
    g₀ + hb + 0.4536*γ + 0.1035 + fee < BM ∧
    Fp + g₀ + hb + 0.1035 + fee < Bplus := by decide +kernel

theorem secondaryAboveCutoff :
    G + γ*θ < B₂ ∧ Fs + G₁ + γ*θ < Bplus ∧ Fs + γ*θ < B₂ ∧
    g₀ + hb + max Fs (0.4536*γ) < B₂ ∧
    max BN (max BS Bplus) < G₂ ∧ fee < R ∧ 0 < W₀ ∧ 0.5 < Bplus-fee := by decide +kernel

def Mp := min β (b₁ - γ/2)
def rstar := θ - η₀ + f - fH
def alphaStar := min (β-2.52*γ) (min (d-1.26*γ) (b₁-γ))

theorem primaryBudgets :
    max (0.9072*γ) (G+γ*η₀) + 0.125 < Bp ∧
    4*γ < Mℓ ∧ 2*γ < b₀ ∧ 0.125 < (d-2*γ)*f ∧ 0.519 < L ∧
    G + γ*η₀ + 0.125 < d*(1-fH) - b₀*θ + θ*min 0 (Mp-γ-d) ∧
    G + 0.125 < θ*min (Mp-γ) d ∧
    g₀ + 0.4536*γ + γ*η₀ + 0.1035 < θ*min (Mℓ-γ) d ∧
    0.0075 < σ*(1-fH-θ) ∧ 0 < rstar ∧ 0.385 < 1-κ-θ+η₀ ∧ (3+φ)*0.105 < 0.385 ∧
    0.1035 < g₀ - γ*(1-f)/2 + 0.0075 +
      min ((d-2*γ)*f) (min (0.0525*γ) (min (0.45*γ*rstar) (0.020*γ+0.375*γ*rstar))) ∧
    0.1155 < d*f ∧ 0.1155 < θ*min (Mℓ-2.5*γ-γ*η₀/θ) d ∧
    0.1155 < G-γ*(1-f) ∧ σ < alphaStar := by decide +kernel

theorem primaryTableBounds :
    ∀ row ∈ headRows, (row.lo < 0.04 → 0.90 ≤ fullCoeff row) ∧
      (row.lo < 0.105 → 0.75 ≤ fullCoeff row) := by
  have ha : headRows.all (fun row =>
      decide ((row.lo < 0.04 → 0.90 ≤ fullCoeff row) ∧
         (row.lo < 0.105 → 0.75 ≤ fullCoeff row))) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ha

theorem fixedCredits :
    1 + z₁ + y < 2*(1-z₁-q*z₁) ∧ u < 0.0006 ∧
    2*0.35*σ*u/ρ < 0.0002 ∧ 2*0.35*σ*(1+u)/ρ < 0.9 ∧
    fee + 2*0.35*0.03 < 0.6*P*f*(rp-0.020) ∧
    fee + 2*0.35*0.03 < 7.30*0.65*0.020 ∧ 3 < (7.30 : Rat)*0.65 ∧
    0.005 < σ*(1+q)*f-0.0002 ∧
    0.0915 < 0.063*alphaStar + σ*(θ-0.063+2*(1+q)*f) - 0.0002 ∧
    0.0185 < σ*(θ+2*(1+q)*f) - 0.0002 ∧
    0.07425 < 0.115*γ+0.0185 ∧ 0.0915 < 0.05*alphaStar+0.05*γ+0.010 ∧
    0.010 < σ*(θ-0.063+2*(1+q)*f) - 0.0002 ∧ 1.15 < d-1.26*γ ∧
    fee < 0.519*0.145 := by decide +kernel

def Ds : Rat := 0.064
def Ps := P - 11.04
def cp := fee / (Ps * Ds)
def bp : Rat := 0.210
def lp := 13.51 / Ps
def exp10 (x : Rat) :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040+x^8/40320+x^9/362880+x^10/3628800

theorem anchorAndSplit :
    1+z₁+0.23 < 2*(1-fH-0.05) ∧ 0.68 < 1-fH-0.063 ∧
    1+z₁+0.10 < 2*(0.68 : Rat) ∧ 0.145 < f ∧
    max fee rp < 2-z₁-(1+rp)*1.063 ∧ fee < 1.038*rp ∧ fee < 1.15*Ds ∧
    cp*Ds/0.68 < 0.01 ∧ 0.00665 < rp-Ds ∧ 0.71 < 1-bp-2*cp/0.68 ∧
    Ps*cp/(2*f-Ds) < (Ps-11.25)*bp/2 ∧
    1+0.71*Ds/0.00665 < exp10 2.08 ∧ 4*cp*2.08/0.71 < lp ∧ lp < 1 := by decide +kernel

theorem smallMember :
    3*0.240 < U ∧ r < T ∧ c < Spr ∧ T < cQ-r/2 ∧ 1+y < 2*aStar ∧
    0.24*T < Gstar+γ*y/2 ∧ γ < cQ*(1-α 0.5) := by decide +kernel

theorem firstBranch :
    max (0.845*(1-fH)) (γ+ω*(0.5-fH)) < 0.640 ∧ ω < min 0.845 (min (2*γ) d) ∧
    (γ/2+0.12)*(1-fH)+γ*y/2 < min (0.640-B/v) (d*fH) ∧
    0.640 < min (Bplus-fee) (min G₂ (min Bp (min (W₀+γ*θ) (d*fH+γ*(1-fH)/2)))) ∧
    γ*θ < R*fH ∧ γ < 2*(d-R)+ωb ∧ γ < L ∧ γ/2 < Mℓ*θ ∧
    γ*(1-fH) < cQ*α fH*(1+fH) ∧ 0.24 < γ ∧
    0.845-γ < min L γ ∧ γ < 0.845 ∧
    (0.845-γ)*(1-fH) < θ*min (β-ω) (min d b₁) ∧
    γ/2 < θ*min (β-ω-γ) (min d (b₁-γ)) := by decide +kernel

theorem secondBranch :
    0.48 < min γ (min d b₁) ∧ γ+σ < min L (cQ*α 0.5) ∧
    0.48/2 < cQ*α 0.5*θ ∧ d*θ < R-fee ∧
    max L ((γ+σ)*θ+γ*y/2+0.48/2) < d*θ ∧
    2*L < min (3*γ) (min d b₁) := by decide +kernel

def zm : Rat := 0.260
def ss := γ*(1-fH)
def aHigh := cQ*α fH

theorem additionalSaving :
    0.170 < 12*(zm-fH) ∧ 1+zm+θ+y < 3*aStar ∧ 0.170 < min (R-fee) (d*θ) ∧
    θ < 1-zm-q*zm ∧ 0.04 < min ((r-2*c)*U) (r*U-c*(1+zm+θ)) ∧
    1+zm+θ+y < 3*U ∧ 0.170 < aHigh*θ + 0.04 ∧ ω*(zm-fH) < 0.008 ∧
    2*ss+0.008 < min Bp (min (Bplus-fee) (min G₂ (W₀+R*fH))) ∧
    ss+γ*y/2+0.008 < min W₀ (d*fH) ∧ ss < θ*min (β-ω) (min d b₁) ∧
    0.091 < (1-zm)*min (2*γ-0.845) (γ/2-0.12) ∧ 0.36 < aHigh ∧
    c < aHigh ∧ α zm < χ ∧ 0.2 < cQ*(1-α zm)-γ ∧
    0.079 < (0.36 : Rat)*(2+0.244-0.283)-0.5 ∧
    0.079 < 0.2*(2-6*zm) ∧ 0.079 < (0.36 : Rat)*(5*0.244+2-3) := by decide +kernel

/- Spoke comparison, lines 4219–4637. The enclosures here use the same
   two rational expressions as line 9540. -/
def hMin : Rat := 0.046
def hMax : Rat := 0.07204
def k : Rat := 0.734
def logArg := (hMax - hMin) / (hMax + hMin)
def hbarMin := (hMax - hMin) / logUpper logArg
def hbarMax := (hMax - hMin) / logLower logArg
def zMin : Rat := 0.61
def omittedCost := (1+u)*lambdaS*(hMax + 0.367*hbarMax/k)

theorem spokePrices :
    hMin < hMax ∧ hMax < rp ∧ rp < 0.07220 ∧ θ < 0.367 ∧ y < 0.283 ∧
    2-3*(0.790-0.367) < k ∧ (0.55 : Rat)*0.045 < 0.1*0.30 ∧
    (2-k)*hMax/k < 1-0.790-hMax*(1+0.283/2) ∧
    0 < logLower logArg ∧ logLower logArg < logUpper logArg ∧
    0.05804 < hbarMin ∧ hbarMin < hbarMax ∧ lambdaS/k < 7.30 ∧
    1.37*lambdaS/k < 24.55*zMin-1/(v*(1-u/ρ)) ∧
    1.10*lambdaS/(k*logLower logArg) < 18.55/2 ∧
    (1+u)*0.55*lambdaS*hbarMax/k < 0.118 := by decide +kernel

theorem spokeSettlement :
    B/v + max (2*γ*(1-zMin)) (γ*(1-zMin)/2 + γ*y/2) + omittedCost < G₂ ∧
    max (2*L*(1-zMin)) ((γ+0.03)*θ+γ*y/2) + 0.48*(1-zMin) + omittedCost < R-fee ∧
    (1+u)*lambdaS*hMax < R-fee ∧
    (γ+0.03)*θ + 0.48*(1-zMin) < cQ*α zMin*θ ∧
    0 < (1+u)*lambdaS*hbarMin/(k*cQ) ∧ (1+u)*lambdaS*hbarMax/(k*cQ) < 1 := by
  decide +kernel


/- The spoke exchange. Everything in this section is independent of the
   numerical certificate. The lists are finite sets of contacts presented
   as lists with one entry per vertex. All weights below use adjusted units. -/
namespace Spokes

structure Contact where
  weight : Rat
  demand : Rat
  excess : Rat
  capacity : weight ≤ demand
  weightBound : weight ≤ 0.367
  minDemand : 0.30 ≤ demand
  excessBound : excess ≤ 0.283

def weight : List Contact → Rat
  | [] => 0
  | a :: xs => a.weight + weight xs

def demand : List Contact → Rat
  | [] => 0
  | a :: xs => a.demand + demand xs

def excess : List Contact → Rat
  | [] => 0
  | a :: xs => a.excess + excess xs

def penalty : List Contact → Rat
  | [] => 0
  | a :: xs => max (a.excess-0.045) 0 + penalty xs

theorem penaltyNonnegative (xs : List Contact) : 0 ≤ penalty xs := by
  induction xs with
  | nil => simp [penalty]
  | cons a xs ih => rw [penalty]; grind

theorem weightLeDemand (xs : List Contact) : weight xs ≤ demand xs := by
  induction xs with
  | nil => simp [weight, demand]
  | cons a xs ih =>
    rw [weight, demand]
    have := a.capacity
    grind

/-- For at least three bad nonarticulations, the loss in the capacity
    bound already covers 3(0.790 - 0.367). -/
theorem nonarticulationBound (xs : List Contact)
    (hbad : ∀ a ∈ xs, 0.790 ≤ a.demand) :
    weight xs ≤ 0.734 ∨ weight xs + 1.269 ≤ demand xs := by
  match xs with
  | [] => left; decide +kernel
  | [a] =>
    left
    have := a.weightBound
    simp only [weight]
    grind
  | [a,b] =>
    left
    have := a.weightBound
    have := b.weightBound
    simp only [weight]
    grind
  | a :: b :: c :: rest =>
    right
    have ha := hbad a (by simp)
    have hb := hbad b (by simp)
    have hc := hbad c (by simp)
    have := a.weightBound
    have := b.weightBound
    have := c.weightBound
    have := weightLeDemand rest
    simp only [weight, demand]
    grind

/-- Articulation inequality from the component cuts for one contact. -/
theorem oneArticulation (x : Contact) (D : Rat)
    (hcut : 4 ≤ 4+D+x.excess-2*x.demand) :
    x.demand-x.excess/2 ≤ D := by
  have := x.minDemand
  have := x.excessBound
  grind

/-- The two branch cuts in lines 4266–4270. -/
theorem branchCut (outside contactMass e : Rat)
    (hs : 2 ≤ outside + contactMass)
    (ht : contactMass ≤ outside + e) :
    1-e/2 ≤ outside := by grind

/-- Sum the disjoint-end estimates at the two leaves of the spanning
    subtree of contacted articulations. Other articulation excesses are
    nonnegative. -/
theorem twoBranches (D A E e₁ e₂ b₁ b₂ p₁ p₂ : Rat)
    (hall : A+b₁+b₂ ≤ 2+D)
    (he : e₁+e₂ ≤ E)
    (h₁ : 2 ≤ b₁+p₁) (h₁' : p₁ ≤ b₁+e₁)
    (h₂ : 2 ≤ b₂+p₂) (h₂' : p₂ ≤ b₂+e₂) :
    A-E/2 ≤ D := by
  have := branchCut b₁ p₁ e₁ h₁ h₁'
  have := branchCut b₂ p₂ e₂ h₂ h₂'
  grind

theorem articulationPrice (xs : List Contact) :
    weight xs ≤ 1.10*(demand xs-excess xs/2)+0.55*penalty xs := by
  induction xs with
  | nil => simp only [weight, demand, penalty, excess]; decide +kernel
  | cons a xs ih =>
    rw [weight, demand, penalty, excess]
    have := a.minDemand
    have := a.capacity
    grind

/-- Equation (11.1) (`eq:piece`) from the two cut budgets. The first list contains
    the nonarticulations, the second the articulations. -/
theorem badPiece (nonart art : List Contact) (D : Rat)
    (hD : 0 ≤ D)
    (hbad : ∀ a ∈ nonart, 0.790 ≤ a.demand)
    (hends : demand nonart + demand art ≤ 2+D)
    (hcuts : demand art - excess art/2 ≤ D) :
    weight nonart + weight art ≤
      0.734 + 1.10*D + 0.55*(penalty nonart + penalty art) := by
  have := penaltyNonnegative nonart
  have := penaltyNonnegative art
  rcases nonarticulationBound nonart hbad with h | h
  · have := articulationPrice art
    grind
  · have := weightLeDemand art
    grind

/-- `atContact` identifies all vertices offered by a branch.
    The weight bound applies when every offered edge meets the same vertex. -/
structure Branch (α : Type) where
  atContact : α → Prop
  mass : Rat
  sameContact : ∀ x, atContact x → (∀ y, atContact y → x = y) → mass ≤ 0.367

variable {α : Type}

def mass : List (Branch α) → Rat
  | [] => 0
  | a :: xs => a.mass + mass xs

def degree : List (Branch α) → Rat
  | [] => 0
  | _ :: xs => 1 + degree xs

def twoChoices (good : α → Prop) (b : Branch α) : Prop :=
  ∃ x y, good x ∧ b.atContact x ∧ b.atContact y ∧ x ≠ y

/-- Separate the branches with good contacts. If no exchange is possible,
    those branches can each use at most one contact. Retain all other
    branches so their aggregate cost is charged to a single piece. -/
theorem removeGood (good : α → Prop) (bs : List (Branch α))
    (hnone : ∀ b ∈ bs, ¬ twoChoices good b) :
    ∃ rest, rest.Sublist bs ∧
      (∀ b ∈ rest, ∀ x, b.atContact x → ¬ good x) ∧
      mass bs ≤ 0.734 * (degree bs - degree rest) + mass rest := by
  classical
  induction bs with
  | nil => exact ⟨[], .slnil, by simp, by simp only [mass, degree]; decide +kernel⟩
  | cons b bs ih =>
    obtain ⟨rest, hr, hbad, hw⟩ := ih (fun a ha => hnone a (by simp [ha]))
    rw [mass, degree]
    by_cases hg : ∃ x, good x ∧ b.atContact x
    · obtain ⟨x, hx, hc⟩ := hg
      have hmass := b.sameContact x hc (fun y hy => by
        apply Classical.byContradiction
        intro hne
        exact hnone b (by simp) ⟨x, y, hx, hc, hy, hne⟩)
      exact ⟨rest, hr.cons b, hbad, by grind⟩
    · refine ⟨b :: rest, hr.cons_cons b, ?_, ?_⟩
      · intro a ha x hax hx
        rcases List.mem_cons.mp ha with he | he
        · exact hg ⟨x, hx, he ▸ hax⟩
        · exact hbad a he x hax hx
      · rw [degree, mass]; grind

theorem degreeNonnegative (bs : List (Branch α)) : 0 ≤ degree bs := by
  induction bs with
  | nil => simp [degree]
  | cons b bs ih => rw [degree]; grind

/-- The exchange existence argument at a scheduled piece (lines 4309–4316).
    The aggregate hypothesis is exactly the bad-contact budget for each
    subcollection of the branches at this piece. -/
theorem scheduledExchange (good : α → Prop) (bs : List (Branch α)) (loss : Rat)
    (hL : 0 ≤ loss)
    (hbad : ∀ rest, rest.Sublist bs →
      (∀ b ∈ rest, ∀ x, b.atContact x → ¬ good x) → mass rest ≤ 0.734 + loss)
    (hschedule : 0.734 * degree bs + loss < mass bs) :
    ∃ b ∈ bs, twoChoices good b := by
  classical
  apply Classical.byContradiction
  intro hn
  have hnone : ∀ b ∈ bs, ¬ twoChoices good b := fun b hb h => hn ⟨b, hb, h⟩
  obtain ⟨rest, hr, hgood, hw⟩ := removeGood good bs hnone
  cases rest with
  | nil => rw [mass, degree] at hw; grind
  | cons b rest =>
    have := degreeNonnegative rest
    have := hbad _ hr hgood
    rw [degree] at hw
    grind

/-- Inequality (S2) in both the low- and high-pair regimes. The partition
    input separates the two possibilities for a single low attachment.
    Here c and b are the two low masses, x is the mass on the pair, n
    the corrected low count, and d the excluded weight. -/
theorem expensiveSpokes (z eSmall eLarge θ c b pairMass x n d : Rat)
    (low several : Bool)
    (hθ : θ ≤ 0.367) (hz : θ ≤ z) (he : 0 ≤ eSmall)
    (hx : z+x ≤ 1)
    (hn : n = 0 ∨ n = 1 ∨ 2 ≤ n)
    (hzero : n = 0 → low = false ∧ c+b+pairMass = 0)
    (hpair : pairMass ≤ if low then x else 0)
    (hd : d ≤ 1+z+eLarge+θ)
    (hparts : c+b+d ≤ 2+2*z+eSmall+eLarge+2*θ)
    (hsingle : n = 1 → low = false → several = false →
      (c ≤ 1+z+eSmall ∧ b+d ≤ 1+z+eLarge+θ) ∨
      (c ≤ 1+z+eSmall+θ ∧ b+d ≤ 1+z+eLarge)) :
    let H := 2+2*z+eSmall+eLarge
    let slack := H-1+n-(if low then z else 0)-(c+b+pairMass)
    d ≤ slack+0.367+(if several then 0.367 else 0)+(if low then 1.37 else 0) := by
  cases low <;> cases several <;> grind

/-- Reserving a low edge at the chosen good contact pays both the exchange
    and the integrated excess-degree charge. This includes (S3). -/
theorem switchPays (h b e eOld eNew s p : Rat)
    (hh : 0 ≤ h) (hmax : h ≤ 0.07204) (hb : b ≤ 0.790)
    (he : e ≤ 0.283) (hcut : eNew - eOld = 2 + e - 2*b)
    (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (s-p)+(2-0.734)*(h-s)/0.734 ≤ 1 - (1+h)*b - h/2*(eNew-eOld) := by
  have hx := Rat.mul_le_mul_of_nonneg_left he hh
  have heq : 1-(1+h)*b-h/2*(eNew-eOld) = 1-b-h-h*e/2 := by
    rw [hcut]
    grind
  rw [heq]
  grind

/-- After the first scheduled price, the additional allowance is 2−k. -/
theorem afterSchedule (m deg D loss : Rat)
    (hcap : m ≤ 2+D) (hdeg : 1 ≤ deg) (hloss : D ≤ loss) :
    m ≤ 0.734*deg + loss + (2-0.734) := by grind

/-- The edge-count cancellation from (S4) to (S5), after aggregating the
    losses of represented sites. Every omitted link beyond the first at
    each represented site is priced at 1+h. -/
theorem edgeCountCancellation (h spokeCount represented selected premiums reductions
    reservGain losses lowerBound : Rat)
    (hh : 0 ≤ h) (hn : represented ≤ selected)
    (hcount : reductions = spokeCount - represented)
    (hswitch : lowerBound ≤ spokeCount*h - premiums + reservGain) :
    lowerBound - selected*h - losses ≤
      reductions*(1+h) - (spokeCount-represented) - premiums + reservGain - losses := by
  have hm := Rat.mul_le_mul_of_nonneg_right hn hh
  rw [hcount]
  grind

/-- Turn a remaining increment credit into a linear credit even if the
    amount already charged is larger than all unused capacity. -/
theorem residualIncrement (ratio unused : Rat)
    (hr₀ : 0 ≤ ratio) (hr₁ : ratio ≤ 1) :
    ratio*unused ≤ max unused 0 := by
  rcases (@Rat.le_total 0 unused) with h | h
  · have := Rat.mul_le_mul_of_nonneg_right hr₁ h
    grind
  · have := Rat.mul_le_mul_of_nonneg_left h hr₀
    grind

/-- The cancellation of actual charged weight in lines 4616–4634. -/
theorem settle (a c X I budget need overhead : Rat)
    (ha : 0 ≤ a) (hc : a ≤ c)
    (hx : c*need ≤ c*X-budget) :
    a*need-overhead ≤ a*I-overhead + max (c*(X-I)-budget) 0 := by
  rcases (@Rat.le_total need I) with h | h
  · have := Rat.mul_le_mul_of_nonneg_left h ha
    grind
  · have hn : 0 ≤ need-I := by grind
    have := Rat.mul_le_mul_of_nonneg_right hc hn
    grind

end Spokes

/- From a contact and the unimodal missing-mass charge to the budget for
   an assignment. These arguments work for every nonnegative rational
   slope q. The geometric input is the contact bound in equation (4.3) (`eq:contact`). -/
namespace Assignment

def charge (q x : Rat) := min x (q*(1-x))

theorem positiveOnRisingSide (q t m : Rat) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hi : charge q t < charge q (t+m)) :
    charge q t = t := by
  have := Rat.mul_nonneg hq hm
  unfold charge at *
  grind

theorem upwardSlope (q t m : Rat) (hq : 0 ≤ q) (hm : 0 ≤ m) :
    charge q (t+m) - charge q t ≤ m := by
  have := Rat.mul_nonneg hq hm
  unfold charge
  grind

theorem capByContact (q t z a m : Rat) (hq : 0 ≤ q)
    (hm : 0 ≤ m) (hcover : a ≤ m) (hcontact : 1-z ≤ t+a)
    (hi : charge q t < charge q (t+m)) :
    charge q (t+m) - charge q t ≤ q*z - t := by
  rw [positiveOnRisingSide q t m hq hm hi]
  have hhit : 1-(t+m) ≤ z := by grind
  have := Rat.mul_le_mul_of_nonneg_left hhit hq
  unfold charge
  grind

theorem proportional (q t z a coeff : Rat)
    (hcontact : 1-z ≤ t+a) (hcoeff : 0 ≤ coeff)
    (heq : coeff*(1-z) = q*z) :
    q*z - t ≤ coeff*a - (1-coeff)*t := by
  have := Rat.mul_le_mul_of_nonneg_left hcontact hcoeff
  grind

/-- Entire positive increment at a low or medium site, lines 3976–3983. -/
theorem wholeCharge (q t z a m : Rat)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hlt : z < 1) (hm : 0 ≤ m)
    (hcover : a ≤ m) (hcontact : 1-z ≤ t+a)
    (hi : charge q t < charge q (t+m)) :
    let coeff := q*z/(1-z)
    charge q (t+m) - charge q t ≤ q*z-t ∧
    q*z-t ≤ coeff*a - (1-coeff)*t := by
  have hd : 0 < 1-z := by grind
  have hmul : q*z/(1-z)*(1-z) = q*z := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have hprod := Rat.mul_nonneg hq hz
  have hcoeff : 0 ≤ q*z/(1-z) := Rat.le_of_mul_le_mul_right (by rw [hmul]; grind) hd
  exact ⟨capByContact q t z a m hq hm hcover hcontact hi,
         proportional q t z a _ hcontact hcoeff hmul⟩

/-- If the large member has already absorbed b, the positive residual
    can be charged to the small member with prior incidence t+b. -/
theorem splitCharge (q t z a b : Rat) (hq : 0 ≤ q) (hz : 0 ≤ z) (hlt : z < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcontact : 1-z ≤ t+b+a)
    (hi : b < charge q (t+b+a) - charge q t) :
    let coeff := q*z/(1-z)
    charge q (t+b+a) - charge q t - b ≤ q*z-(t+b) ∧
    q*z-(t+b) ≤ coeff*a - (1-coeff)*(t+b) := by
  have hx := upwardSlope q t b hq hb
  have hy : charge q (t+b) < charge q (t+b+a) := by grind
  obtain ⟨hprice, hprop⟩ := wholeCharge q (t+b) z a a hq hz hlt ha (by grind) hcontact hy
  exact ⟨by grind, hprop⟩

/-- At most two assignments with a common contact-capacity cap force
    the lower bound on their combined prior incidences, line 4867. -/
theorem twoPrior (a b t s z e : Rat)
    (ha : 1-z ≤ t+a) (hb : 1-z ≤ s+b) (hcap : a+b ≤ 1+z+e) :
    1-3*z-e ≤ t+s := by grind

/-- Pricing a least-prior contact against k assignments, line 4857.
    Total cost is bounded using the sum of the prior incidences, while
    the shortfall for the chosen contact uses only the minimum. -/
theorem leastPrior (income price credit cost k F n t T c rate shortfall : Rat)
    (hk : 0 < k) (hl : 0 ≤ shortfall)
    (ht : k*t ≤ T)
    (hincome : rate*n - shortfall*t ≤ income)
    (hcost : cost ≤ k*F - c*T)
    (hprice : income - cost ≤ price) (hcredit : credit ≤ rate*n-k*F+(c-shortfall/k)*T) :
    credit ≤ price := by
  have he : shortfall/k*k = shortfall := Rat.div_mul_cancel (Rat.ne_of_gt hk)
  have hp : 0 ≤ shortfall/k := Rat.le_of_mul_le_mul_right (by rw [he]; grind) hk
  have hm := Rat.mul_le_mul_of_nonneg_left ht hp
  rw [← Rat.mul_assoc, he] at hm
  grind

end Assignment

set_option maxRecDepth 8192

/- One-dimensional reduction in the total excess, lines 6059–6072.
   The profile is the part of the high-site margin that depends on E.
   Parameters in this section are symbolic. -/
namespace Excess

structure Shape where
  split : Rat
  width : Rat
  price : Rat
  lowerRate : Rat
  upperRate : Rat
  recovery : Rat
  cutoff : Rat
  linear : Rat
  exterior : Rat
  before : Rat
  after : Rat
  spoke : Rat

def Shape.gain (s : Shape) (E : Rat) :=
  s.lowerRate * posPart (s.price - s.width*E/2)
    - s.upperRate * posPart (s.width*E/2 - s.price)
    + s.linear*E - s.exterior*min E 2 + s.recovery*min E s.cutoff
    - s.before*posPart (2-E) - s.after*posPart (E-2)
    - s.spoke*posPart (s.split-E)

def Shape.central (s : Shape) := s.linear-s.lowerRate*s.width/2-s.after+s.spoke
def Shape.initial (s : Shape) :=
  s.linear - s.lowerRate*s.width/2 - s.exterior + s.recovery*s.cutoff/2 + s.before + s.spoke
def Shape.finalSlope (s : Shape) := s.linear - s.upperRate*s.width/2 - s.after

structure Valid (s : Shape) : Prop where
  cutoff0 : 0 ≤ s.cutoff
  cutoff2 : s.cutoff ≤ 2
  recovery0 : 0 ≤ s.recovery
  split2 : 2 ≤ s.split
  width0 : 0 ≤ s.width
  atSplit : s.width*s.split/2 = s.price
  falling : s.initial ≤ 0
  rising : 0 ≤ s.finalSlope

variable {s : Shape}

theorem recoveryChord (a τ E : Rat)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hτ₂ : τ ≤ 2) (hE : 0 ≤ E) (hE₂ : E ≤ 2) :
    a * τ * E / 2 ≤ a * min E τ := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hτ₂ hE
  have h₂ := Rat.mul_le_mul_of_nonneg_left hE₂ hτ
  have hmin : τ*E/2 ≤ min E τ := by grind
  have := Rat.mul_le_mul_of_nonneg_left hmin ha
  grind

theorem pos {x : Rat} (h : 0 ≤ x) : posPart x = x := by unfold posPart; grind
theorem neg {x : Rat} (h : x ≤ 0) : posPart x = 0 := by unfold posPart; grind
theorem minL {x y : Rat} (h : x ≤ y) : min x y = x := by grind
theorem minR {x y : Rat} (h : y ≤ x) : min x y = y := by grind

theorem first (v : Valid s) (E : Rat) (hE : 0 ≤ E) (hE₂ : E ≤ 2) :
    s.gain 2 ≤ s.gain E := by
  have hs := v.split2
  have hτ := v.cutoff2
  have hg := recoveryChord s.recovery s.cutoff E v.recovery0 v.cutoff0 hτ hE hE₂
  have heq := v.atSplit
  have h₁ := Rat.mul_le_mul_of_nonneg_left hs v.width0
  have h₂ := Rat.mul_le_mul_of_nonneg_left hE₂ v.width0
  have hthree : 0 ≤ 2-E := by grind
  have h₃ := Rat.mul_le_mul_of_nonneg_right v.falling hthree
  unfold Shape.initial at h₃
  have h₄ : min (2:Rat) s.cutoff = s.cutoff := by grind
  have h₅ : min E (2:Rat) = E := by grind
  unfold Shape.gain
  rw [h₄, h₅, minL (show (2:Rat) ≤ 2 by decide +kernel),
      pos (show 0 ≤ s.price-s.width*2/2 by grind),
      neg (show s.width*2/2-s.price ≤ 0 by grind),
      neg (show (2:Rat)-2 ≤ 0 by decide +kernel), pos (show 0 ≤ s.split-2 by grind),
      pos (show 0 ≤ s.price-s.width*E/2 by grind),
      neg (show s.width*E/2-s.price ≤ 0 by grind),
      pos (show 0 ≤ 2-E by grind), neg (show E-2 ≤ 0 by grind),
      pos (show 0 ≤ s.split-E by grind)]
  grind

theorem middle (v : Valid s) (E F : Rat) (hE : 2 ≤ E) (hE₂ : E ≤ s.split)
    (hF : 2 ≤ F) (hF₂ : F ≤ s.split) :
    s.gain E - s.gain F = s.central * (E-F) := by
  have hτ := v.cutoff2
  have heq := v.atSplit
  have h₁ := Rat.mul_le_mul_of_nonneg_left hE₂ v.width0
  have h₂ := Rat.mul_le_mul_of_nonneg_left hF₂ v.width0
  unfold Shape.gain Shape.central
  rw [minR hE, minR (show s.cutoff ≤ E by grind), minR hF, minR (show s.cutoff ≤ F by grind),
      pos (show 0 ≤ s.price-s.width*E/2 by grind),
      neg (show s.width*E/2-s.price ≤ 0 by grind),
      neg (show 2-E ≤ 0 by grind), pos (show 0 ≤ E-2 by grind),
      pos (show 0 ≤ s.split-E by grind),
      pos (show 0 ≤ s.price-s.width*F/2 by grind),
      neg (show s.width*F/2-s.price ≤ 0 by grind),
      neg (show 2-F ≤ 0 by grind), pos (show 0 ≤ F-2 by grind),
      pos (show 0 ≤ s.split-F by grind)]
  grind

theorem last (v : Valid s) (E : Rat) (hE : s.split ≤ E) :
    s.gain s.split ≤ s.gain E := by
  have hs := v.split2
  have hτ := v.cutoff2
  have heq := v.atSplit
  have h₁ := Rat.mul_le_mul_of_nonneg_left hE v.width0
  have htwo : 0 ≤ E-s.split := by grind
  have h₂ := Rat.mul_nonneg v.rising htwo
  unfold Shape.finalSlope at h₂
  unfold Shape.gain
  rw [minR hs, minR (show s.cutoff ≤ s.split by grind), minR (show 2 ≤ E by grind),
      minR (show s.cutoff ≤ E by grind),
      neg (show s.price-s.width*s.split/2 ≤ 0 by grind),
      pos (show 0 ≤ s.width*s.split/2-s.price by grind),
      neg (show 2-s.split ≤ 0 by grind), pos (show 0 ≤ s.split-2 by grind),
      neg (show s.split-s.split ≤ 0 by grind),
      neg (show s.price-s.width*E/2 ≤ 0 by grind),
      pos (show 0 ≤ s.width*E/2-s.price by grind),
      neg (show 2-E ≤ 0 by grind), pos (show 0 ≤ E-2 by grind),
      neg (show s.split-E ≤ 0 by grind)]
  grind

theorem endpoints (v : Valid s) (E : Rat) (hE : 0 ≤ E) :
    min (s.gain 2) (s.gain s.split) ≤ s.gain E := by
  rcases (@Rat.le_total E 2) with h | h
  · have := first v E hE h
    grind
  rcases (@Rat.le_total s.split E) with h' | h'
  · have := last v E h'
    grind
  rcases (@Rat.le_total 0 s.central) with hc | hc
  · have := middle v E 2 h h' (by grind) v.split2
    have := Rat.mul_nonneg hc (show 0 ≤ E-2 by grind)
    grind
  · have := middle v s.split E v.split2 (by grind) h h'
    have := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ s.split-E by grind)
    grind

def profile (lower : Bool) (z : Rat) : Shape where
  split := E₀ z
  width := ds
  price := w z
  lowerRate := P
  upperRate := 24.55
  recovery := Aτ
  cutoff := τ
  linear := Br-d-cQ*χ-cQ*α z
  exterior := cQ*χ
  before := if lower then 0.4 else 0
  after := if lower then 0.2 else 0
  spoke := if lower then 0 else lam

theorem marginDifference (lower second : Bool) (z E F : Rat) :
    highMargin lower second z E - highMargin lower second z F =
      (profile lower z).gain E - (profile lower z).gain F := by
  cases lower <;>
    simp only [highMargin, improvement, D, Shape.gain, profile, Bool.false_eq_true, ite_true, ite_false] <;>
    grind only

theorem coeffData :
    0 < ds ∧ 0 < 1+u-2*ds ∧ 0 < cQ ∧ 0 < τ ∧ τ < 2 ∧ 0 < Aτ ∧
    0 < lam ∧ 0 < fH ∧ fH < 0.5 ∧ 0.5 < zc ∧ zc < 1 ∧ 0 < q ∧
    q*zc = 1-zc ∧ α 0.5 = q := by decide +kernel

theorem alphaBounds (z : Rat) (hz : 0 ≤ z) : 0 ≤ α z ∧ α z ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hzc,hq,heq,_⟩ := coeffData
  unfold α
  split
  · next h =>
    have hpos : 0 < 1-z := by grind
    have hmul : q*z/(1-z)*(1-z) = q*z := Rat.div_mul_cancel (Rat.ne_of_gt hpos)
    have := Rat.mul_nonneg (Rat.le_of_lt hq) hz
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) (Rat.le_of_lt hq)
    exact ⟨Rat.le_of_mul_le_mul_right (by rw [hmul]; grind) hpos,
           Rat.le_of_mul_le_mul_right (by rw [hmul]; grind) hpos⟩
  · grind

theorem alphaMono (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b) : α a ≤ α b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hzc,hq,_,_⟩ := coeffData
  obtain ⟨h₀,h₁⟩ := alphaBounds a ha
  by_cases h : b < zc
  · have h' : a < zc := by grind
    have hp : 0 < 1-b := by grind
    have ha' : 0 < 1-a := by grind
    have hm : α a * (1-a) = q*a := by
      rw [α, ite_eq_left h', Rat.div_mul_cancel (Rat.ne_of_gt ha')]
    have hn : α b * (1-b) = q*b := by
      rw [α, ite_eq_left h, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    have := Rat.mul_le_mul_of_nonneg_left hab h₀
    have := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt hq)
    exact Rat.le_of_mul_le_mul_right (by grind) hp
  · rw [show α b = 1 by rw [α, ite_eq_right h]]
    exact h₁

theorem priceSplit (z : Rat) : ds*E₀ z/2 = w z := by
  have h := coeffData.1
  have hm := Rat.div_mul_cancel (a := 2*w z) (Rat.ne_of_gt h)
  unfold E₀
  grind

theorem splitBound (z : Rat) (hz : fH ≤ z) : 2 ≤ E₀ z := by
  have h := highSlopes.2.2.2.2.2.2.2.1
  have hs := priceSplit fH
  have ht := priceSplit z
  have h₁ := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt coeffData.2.1)
  unfold w at hs ht
  have h₂ : E₀ fH ≤ E₀ z := Rat.le_of_mul_le_mul_left (by grind) coeffData.1
  grind

private theorem initialSlope (u c x a b h l : Rat)
    (hl : 0 ≤ l) (hscenario : u - c*(a + x) + h/2 + 0.4 + l < 0)
    (hprice : c*a ≤ c*b) :
    u - c*b - c*x + h/2 + 0.4 + 0 ≤ 0 ∧
    u - c*b - c*x + h/2 + 0 + l ≤ 0 := by grind

private theorem orderInitial (B D c x a A P w X Y : Rat) :
    B-D-c*x-c*a-P*w/2-c*x+A/2+X+Y = (B-D-c*x-P*w/2)-c*a-c*x+A/2+X+Y := by
  grind

private theorem finalSlope (u p d c a q : Rat)
    (hscenario : max (c*q+0.2) c < u-p*d/2)
    (hprice : c*a ≤ c) : 0 ≤ u-c*a-p*d/2-0 := by grind
private theorem finalSlopeLow (u p d c a q : Rat)
    (hscenario : max (c*q+0.2) c < u-p*d/2)
    (hprice : c*a ≤ c*q) : 0 ≤ u-c*a-p*d/2-0.2 := by grind

theorem validProfile (lower : Bool) (z : Rat) (hz : fH ≤ z)
    (hlower : lower = true → z ≤ 0.5) : Valid (profile lower z) := by
  obtain ⟨hw, _, hc, ht, ht', ha, hlam, hf, _, _, _, _, _, hq⟩ := coeffData
  obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, _, _⟩ := highSlopes
  have hα := alphaMono fH z (Rat.le_of_lt hf) hz
  have hmul := Rat.mul_le_mul_of_nonneg_left hα (Rat.le_of_lt hc)
  refine ⟨Rat.le_of_lt ht, Rat.le_of_lt ht', Rat.le_of_lt ha, splitBound z hz,
    Rat.le_of_lt hw, priceSplit z, ?_, ?_⟩
  · have hprice := initialSlope Q cQ χ (α fH) (α z) (Aτ*τ) lam (Rat.le_of_lt hlam) h₁ hmul
    cases lower <;>
      simp only [Shape.initial, profile, Bool.false_eq_true, ite_true, ite_false] <;>
      rw [orderInitial]
    · exact hprice.2
    · exact hprice.1
  · cases lower
    · have hbound := (alphaBounds z (Rat.le_trans (Rat.le_of_lt hf) hz)).2
      have hm := Rat.mul_le_mul_of_nonneg_left hbound (Rat.le_of_lt hc)
      rw [Rat.mul_one] at hm
      exact finalSlope (Br-d-cQ*χ) 24.55 ds cQ (α z) q h₂ hm
    · have hbound := alphaMono z 0.5 (Rat.le_trans (Rat.le_of_lt hf) hz) (hlower rfl)
      rw [hq] at hbound
      have hm := Rat.mul_le_mul_of_nonneg_left hbound (Rat.le_of_lt hc)
      exact finalSlopeLow (Br-d-cQ*χ) 24.55 ds cQ (α z) q h₂ hm

/-- For every permitted rate and either branch, only the two excess
    boundaries are needed to certify the full high-site inequality. -/
theorem highExcessReduction (lower second : Bool) (z E : Rat)
    (hz : fH ≤ z) (hlower : lower = true → z ≤ 0.5) (hE : 0 ≤ E) :
    min (highMargin lower second z 2) (highMargin lower second z (E₀ z)) ≤
      highMargin lower second z E := by
  have hend := endpoints (validProfile lower z hz hlower) E hE
  change min ((profile lower z).gain 2) ((profile lower z).gain (E₀ z)) ≤ _ at hend
  have := marginDifference lower second z E 2
  have := marginDifference lower second z E (E₀ z)
  grind

end Excess

namespace Excess
variable {s : Shape}

/-- Once the sign of the middle slope is known, only one excess level is necessary. -/
theorem useLow (v : Valid s) (hslope : 0 ≤ s.central) (E : Rat) (hE : 0 ≤ E) :
    s.gain 2 ≤ s.gain E := by
  have := endpoints v E hE
  have := middle v s.split 2 v.split2 (by grind) (by grind) v.split2
  have := Rat.mul_nonneg hslope (show 0 ≤ s.split-2 by have := v.split2; grind)
  grind

theorem useHigh (v : Valid s) (hslope : s.central ≤ 0) (E : Rat) (hE : 0 ≤ E) :
    s.gain s.split ≤ s.gain E := by
  have := endpoints v E hE
  have := middle v s.split 2 v.split2 (by grind) (by grind) v.split2
  have := Rat.mul_le_mul_of_nonneg_right hslope (show 0 ≤ s.split-2 by have := v.split2; grind)
  grind

theorem boundarySlope :
    0 ≤ (profile true fH).central ∧ (profile true 0.5).central ≤ 0 ∧
    (profile false 0.5).central ≤ 0 ∧ (profile false zc).central ≤ 0 ∧
    (profile false 1).central ≤ 0 := by decide +kernel

theorem fromTwo (second : Bool) (E : Rat) (hE : 0 ≤ E) :
    highMargin true second fH 2 ≤ highMargin true second fH E := by
  have v := validProfile true fH (by decide +kernel) (fun _ => by decide +kernel)
  have := useLow v boundarySlope.1 E hE
  have := marginDifference true second fH E 2
  grind only

theorem fromSplit (lower second : Bool) (z E : Rat) (hE : 0 ≤ E)
    (hz : fH ≤ z) (hlower : lower = true → z ≤ 0.5)
    (hslope : (profile lower z).central ≤ 0) :
    highMargin lower second z (E₀ z) ≤ highMargin lower second z E := by
  have v := validProfile lower z hz hlower
  have h := useHigh v hslope E hE
  change (profile lower z).gain (E₀ z) ≤ _ at h
  have := marginDifference lower second z E (E₀ z)
  grind only

theorem both {lower : Bool} {z E bound : Rat}
    (h : bothBranches lower z E bound) (b : Bool) : bound < highMargin lower b z E := by
  cases b
  · exact h.1
  · exact h.2

private theorem weaken {a b x y : Rat} (h : a ≤ b) (hx : b < x) (hy : x ≤ y) : a < y := by grind

/-- The numerical bounds now hold with no upper limit on excess, in
    both principal and nonprincipal branches and for both half-rate formulas. -/
theorem fourRates (second : Bool) (E : Rat) (hE : 0 ≤ E) :
    0.000000200 < highMargin true second fH E ∧
    1.542 < highMargin true second 0.5 E ∧
    1.805 < highMargin false second 0.5 E ∧
    0.00743 < highMargin false second zc E ∧
    1.092 < highMargin false second 1 E := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := highEndpoints
  obtain ⟨_,s₂,s₃,s₄,s₅⟩ := boundarySlope
  exact ⟨weaken (by decide +kernel) (both h₁ second) (fromTwo second E hE),
         weaken (by decide +kernel) (both h₂ second) (fromSplit true second 0.5 E hE
           (by decide +kernel) (fun _ => by decide +kernel) s₂),
         weaken (by decide +kernel) (both h₃ second) (fromSplit false second 0.5 E hE
           (by decide +kernel) (by simp) s₃),
         weaken (by decide +kernel) (both h₄ second) (fromSplit false second zc E hE
           (by decide +kernel) (by simp) s₄),
         weaken (by decide +kernel) (both h₅ second) (fromSplit false second 1 E hE
           (by decide +kernel) (by simp) s₅)⟩

end Excess

namespace Interpolation
open Excess

/-- Interpolate two rates in a single interval of the proof. The last
    field puts both endpoints on the same side of the saturation rate. -/
structure Arc where
  lo : Rat
  hi : Rat
  z : Rat
  t : Rat
  ht : 0 ≤ t
  ht' : t ≤ 1
  loBound : fH ≤ lo
  order : lo ≤ hi
  upper : hi ≤ 1
  mix : z = (1-t)*lo + t*hi
  side : hi ≤ zc ∨ zc ≤ lo

def blend (a : Arc) (x y : Rat) := (1-a.t)*x + a.t*y
def Aff (a : Arc) (f : Rat → Rat) := blend a (f a.lo) (f a.hi) = f a.z
def Above (a : Arc) (f : Rat → Rat) := blend a (f a.lo) (f a.hi) ≤ f a.z

variable {a : Arc} {f g : Rat → Rat}

theorem Arc.bounds (a : Arc) : a.lo ≤ a.z ∧ a.z ≤ a.hi := by
  have := Rat.mul_le_mul_of_nonneg_left a.order a.ht
  have := Rat.mul_le_mul_of_nonneg_left a.order (show 0 ≤ 1-a.t by have := a.ht'; grind)
  have := a.mix
  grind

theorem blendMono (a : Arc) {x y z w : Rat} (h : x ≤ z) (k : y ≤ w) :
    blend a x y ≤ blend a z w := by
  have := Rat.mul_le_mul_of_nonneg_left k a.ht
  have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-a.t by have := a.ht'; grind)
  unfold blend
  grind

theorem Aff.const (x : Rat) : Aff a (fun _ => x) := by unfold Aff blend; grind
theorem Aff.rate : Aff a (fun x => x) := a.mix.symm
theorem Aff.above (hf : Aff a f) : Above a f := by unfold Above; rw [hf]; grind
theorem Aff.add (hf : Aff a f) (hg : Aff a g) : Aff a (fun z => f z+g z) := by
  unfold Aff blend at *; grind
theorem Aff.sub (hf : Aff a f) (hg : Aff a g) : Aff a (fun z => f z-g z) := by
  unfold Aff blend at *; grind
theorem Aff.mul (k : Rat) (hf : Aff a f) : Aff a (fun z => k*f z) := by
  unfold Aff blend at *; grind
theorem Aff.mulR (k : Rat) (hf : Aff a f) : Aff a (fun z => f z*k) := by
  unfold Aff blend at *; grind
theorem Aff.div (k : Rat) (hf : Aff a f) : Aff a (fun z => f z/k) := by
  simp only [Rat.div_def]
  exact Aff.mulR _ hf

theorem Above.add (hf : Above a f) (hg : Above a g) : Above a (fun z => f z+g z) := by
  unfold Above blend at *; grind
theorem Above.sub (hf : Above a f) (hg : Aff a g) : Above a (fun z => f z-g z) := by
  unfold Above blend at *
  unfold Aff blend at hg
  grind
theorem Above.minPair (hf : Above a f) (hg : Above a g) :
    Above a (fun z => min (f z) (g z)) := by
  have h₁ := blendMono a (show min (f a.lo) (g a.lo) ≤ f a.lo by grind)
    (show min (f a.hi) (g a.hi) ≤ f a.hi by grind)
  have h₂ := blendMono a (show min (f a.lo) (g a.lo) ≤ g a.lo by grind)
    (show min (f a.hi) (g a.hi) ≤ g a.hi by grind)
  unfold Above at *
  grind

theorem Above.mul {k : Rat} (hk : 0 ≤ k) (hf : Above a f) : Above a (fun z => k*f z) := by
  have := Rat.mul_le_mul_of_nonneg_left hf hk
  unfold Above blend at *
  grind


def Below (a : Arc) (f : Rat → Rat) := f a.z ≤ blend a (f a.lo) (f a.hi)

theorem Aff.below (hf : Aff a f) : Below a f := by unfold Below; rw [hf]; grind

theorem Below.mul {k : Rat} (hk : 0 ≤ k) (hf : Below a f) : Below a (fun z => k*f z) := by
  have := Rat.mul_le_mul_of_nonneg_left hf hk
  unfold Below blend at *
  grind

theorem Below.add (hf : Below a f) (hg : Below a g) : Below a (fun z => f z+g z) := by
  unfold Below blend at *; grind

theorem Below.subAbove (hf : Below a f) (hg : Above a g) : Below a (fun z => f z-g z) := by
  unfold Below blend at *
  unfold Above blend at hg
  grind

theorem Above.subBelow (hf : Above a f) (hg : Below a g) : Above a (fun z => f z-g z) := by
  unfold Above blend at *
  unfold Below blend at hg
  grind

theorem Below.pos (hf : Below a f) : Below a (fun z => posPart (f z)) := by
  have h₁ := blendMono a (show f a.lo ≤ posPart (f a.lo) by unfold posPart; grind)
    (show f a.hi ≤ posPart (f a.hi) by unfold posPart; grind)
  have h₂ := blendMono a (show 0 ≤ posPart (f a.lo) by unfold posPart; grind)
    (show 0 ≤ posPart (f a.hi) by unfold posPart; grind)
  have hz : blend a 0 0 = 0 := Aff.const 0
  unfold Below at *
  unfold posPart at *
  grind

theorem covar (a : Arc) (x y b c : Rat) (hx : x ≤ y) (hb : b ≤ c) :
    blend a x y * blend a b c ≤ blend a (x*b) (y*c) := by
  have hm := Rat.mul_nonneg a.ht (show 0 ≤ 1-a.t by have := a.ht'; grind)
  have hn := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ c-b by grind)
  have := Rat.mul_nonneg hm hn
  unfold blend
  grind

theorem uncappedAlpha (z : Rat) (h : z ≤ zc) : α z * (1-z) = q*z := by
  have hz : zc < 1 := by decide +kernel
  by_cases hh : z < zc
  · rw [α, ite_eq_left hh, Rat.div_mul_cancel (show 1-z ≠ 0 by grind)]
  · have he : z = zc := by grind
    rw [he]
    decide +kernel

theorem alphaBelow (a : Arc) : Below a α := by
  obtain ⟨hl,hu⟩ := a.bounds
  have hL := a.loBound
  have hf : 0 < fH := by decide +kernel
  have hz : zc < 1 := by decide +kernel
  rcases a.side with h | h
  · have h₁ := uncappedAlpha a.lo (by grind)
    have h₂ := uncappedAlpha a.hi h
    have h₃ := uncappedAlpha a.z (by grind)
    have hc := covar a (α a.lo) (α a.hi) a.lo a.hi (alphaMono _ _ (by grind) a.order) a.order
    have hblend : blend a a.lo a.hi = a.z := a.mix.symm
    rw [hblend] at hc
    have hm := a.mix
    unfold Below blend
    unfold blend at hc
    have := congrArg (fun x => (1-a.t)*x) h₁
    have := congrArg (fun x => a.t*x) h₂
    have := congrArg (fun x => q*x) hm
    exact Rat.le_of_mul_le_mul_right (c := 1-a.z) (by grind) (by grind)
  · have hi : ¬a.hi < zc := by grind
    have hlo : ¬a.lo < zc := by grind
    have hm : ¬a.z < zc := by grind
    unfold Below
    simp only [α, ite_eq_right hi, ite_eq_right hlo, ite_eq_right hm]
    exact (Aff.const 1).below

theorem alphaProduct (hf : Aff a f) (hm : f a.lo ≤ f a.hi) (hn : 0 ≤ f a.z) :
    Below a (fun z => α z * f z) := by
  have h := alphaBelow a
  have hpos : 0 ≤ a.lo := Rat.le_trans (by decide +kernel : 0 ≤ fH) a.loBound
  have hprod := covar a (α a.lo) (α a.hi) _ _ (alphaMono _ _ hpos a.order) hm
  rw [hf] at hprod
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hn) hprod

theorem jumpBelow (a : Arc) (cost : Rat) (hcost : 0 ≤ cost) :
    Below a (fun z => if zc ≤ z then cost else 0) := by
  obtain ⟨hl, hu⟩ := a.bounds
  have ht := a.ht
  have ht' := a.ht'
  rcases a.side with h | h
  · by_cases hz : zc ≤ a.z
    · have he : zc ≤ a.lo ∨ 1 ≤ a.t := by
        apply Classical.byContradiction
        intro hn
        have := Rat.mul_pos (show 0 < 1-a.t by grind) (show 0 < zc-a.lo by grind)
        have := Rat.mul_le_mul_of_nonneg_left h ht
        have := a.mix
        grind
      unfold Below blend
      rcases he with h₁ | h₁
      · grind
      · rw [show a.t = 1 by grind]; grind
    · have := Rat.mul_nonneg ht hcost
      unfold Below blend
      grind
  · unfold Below blend
    grind

end Interpolation

namespace Interpolation
open Excess
variable {a : Arc} {f g : Rat → Rat}

local macro "site_affine" : tactic =>
  `(tactic| repeat' first | assumption | exact Aff.const _ | exact Aff.rate | apply Aff.add | apply Aff.sub | apply Aff.mul | apply Aff.mulR | apply Aff.div)


theorem aff_w : Aff a w := by unfold w; site_affine
theorem aff_E₀ : Aff a E₀ := by have := aff_w (a := a); unfold E₀; site_affine

theorem pathAff (a : Arc) : Aff a (fun z => min h (posPart (1-z-θ))) := by
  have hb := a.loBound
  have ho := a.order
  obtain ⟨hl,hu⟩ := a.bounds
  have hh : 0 ≤ h := by decide +kernel
  have hdef : h = 1-fH-θ := rfl
  have hzc : zc = 1-θ := rfl
  have ha : Aff a (fun z => 1-z-θ) := by site_affine
  rcases a.side with hs | hs
  · simp only [Aff]
    rw [pos (show 0 ≤ 1-a.lo-θ by grind), pos (show 0 ≤ 1-a.hi-θ by grind),
        pos (show 0 ≤ 1-a.z-θ by grind), minR (show 1-a.lo-θ ≤ h by grind),
        minR (show 1-a.hi-θ ≤ h by grind), minR (show 1-a.z-θ ≤ h by grind)]
    exact ha
  · simp only [Aff]
    rw [neg (show 1-a.lo-θ ≤ 0 by grind), neg (show 1-a.hi-θ ≤ 0 by grind),
        neg (show 1-a.z-θ ≤ 0 by grind)]
    exact Aff.const _

theorem A₀Below (a : Arc) : Below a A₀ := by
  unfold A₀
  apply Below.add
  · apply Aff.below
    have := pathAff a
    site_affine
  · exact jumpBelow a _ (by decide +kernel)

theorem rateIncreasing (x y : Rat) (hxy : x ≤ y) : w x ≤ w y := by
  have := Rat.mul_le_mul_of_nonneg_left hxy (Rat.le_of_lt coeffData.2.1)
  unfold w
  grind

theorem splitIncreasing (x y : Rat) (hxy : x ≤ y) : E₀ x ≤ E₀ y := by
  apply Rat.le_of_mul_le_mul_left _ coeffData.1
  have := priceSplit x
  have := priceSplit y
  have := rateIncreasing x y hxy
  grind

/-- A path between the two endpoint rates, at either excess boundary. -/
structure Boundary (a : Arc) (f : Rat → Rat) : Prop where
  affine : Aff a f
  increasing : f a.lo ≤ f a.hi
  between : ∀ x, fH ≤ x → 2 ≤ f x ∧ f x ≤ E₀ x

theorem atTwo (a : Arc) : Boundary a (fun _ => 2) :=
  ⟨Aff.const _, by grind, fun x hx => ⟨by grind, splitBound x hx⟩⟩
theorem atSplit (a : Arc) : Boundary a E₀ :=
  ⟨aff_E₀, splitIncreasing _ _ a.order, fun x hx => ⟨splitBound x hx, by grind⟩⟩

theorem shiftD (x E : Rat) (h : 2 ≤ E ∧ E ≤ E₀ x) :
    D x E = P * (w x - ds * E / 2)
      + Br * E + ωb * (1-x) + Aτ * τ - LN - A₀ x - d * E := by
  have hτ : τ ≤ 2 := by decide +kernel
  have hx := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt coeffData.1)
  have he := priceSplit x
  unfold D
  rw [pos (show 0 ≤ w x - ds*E/2 by grind), neg (show ds*E/2 - w x ≤ 0 by grind),
      minR (Rat.le_trans hτ h.1), Rat.mul_zero]
  grind only

theorem aboveD (hf : Boundary a f) : Above a (fun z => D z (f z)) := by
  simp only [Above]
  rw [shiftD _ _ (hf.between a.lo a.loBound),
      shiftD _ _ (hf.between a.hi (Rat.le_trans a.loBound a.order)),
      shiftD _ _ (hf.between a.z (Rat.le_trans a.loBound a.bounds.1))]
  change Above a (fun x => P * (w x - ds*f x/2) + Br*f x + ωb*(1-x) +
    Aτ*τ - LN - A₀ x - d*f x)
  have := hf.affine
  have := aff_w (a := a)
  apply Above.sub
  · apply Above.subBelow
    · apply Aff.above; site_affine
    · exact A₀Below a
  · site_affine

theorem clippedAff (hf : Boundary a f) : Aff a (fun z => min (f z) 2) := by
  simp only [Aff]
  rw [minR (hf.between a.lo a.loBound).1,
      minR (hf.between a.hi (Rat.le_trans a.loBound a.order)).1,
      minR (hf.between a.z (Rat.le_trans a.loBound a.bounds.1)).1]
  exact Aff.const _

theorem improvementAbove (lower : Bool) (hf : Aff a f) :
    Above a (fun z => improvement lower z (f z)) := by
  have := aff_E₀ (a := a)
  cases lower <;> simp only [improvement, tent, Bool.false_eq_true, ite_true, ite_false]
  · apply Above.subBelow
    · apply Above.subBelow
      · apply Above.subBelow
        · exact (Aff.const _).above
        · apply Below.mul; decide +kernel; apply Below.pos; apply Aff.below; site_affine
      · apply Below.mul; decide +kernel; apply Below.pos; apply Aff.below; site_affine
    · apply Below.mul; decide +kernel; apply Below.pos; apply Aff.below; site_affine
  · apply Above.subBelow
    · apply Above.subBelow
      · apply Aff.above; site_affine
      · apply Below.mul; decide +kernel; apply Below.pos; apply Aff.below; site_affine
    · apply Below.mul; decide +kernel; apply Below.pos; apply Aff.below; site_affine

theorem aboveCapped (a : Arc) : Above a (fun z => capped (γ*(1-z)/2)) := by
  have hh : Aff a (fun z => γ*(1-z)/2) := by site_affine
  have hx (x b : Rat) : Above a (fun z => T*x + b * (γ*(1-z)/2-r*x)) :=
    (Aff.add (Aff.const _) (Aff.mul _ (Aff.sub hh (Aff.const _)))).above
  exact Above.minPair (Aff.const _).above (Above.minPair hh.above
    (Above.minPair (hx 0.06 0.95) (Above.minPair (hx 0.08 0.87) (hx 0.10 0.69))))

theorem aboveHead (a : Arc) : Above a (fun z => Fh T (U+1-z)) := by
  unfold Fh
  generalize headRows = rs
  induction rs with
  | nil => exact (Aff.const _).above
  | cons r rs ih =>
    simp only [List.foldr_cons]
    have ht (x : Rat) : Above a (fun z => Fterm T (U+1-z) r x) :=
      (Aff.add (Aff.const _) (Aff.div _ (Aff.mul _
       (Aff.sub (Aff.sub (Aff.const _) Aff.rate) (Aff.const _))))).above
    exact Above.minPair (Above.minPair (ht r.lo) (ht r.hi)) ih


def size (second : Bool) (z : Rat) := 1 + z + if second then θ else 0
def priceK (lower second : Bool) (z : Rat) :=
  if second then Bplus - fee + (if lower then 0 else min (0.48*(1-z)) (d*θ-2*L*(1-z)))
  else ω * min h (min θ (min (z-fH) (1-z)))
def priceH (lower second : Bool) (z : Rat) :=
  if second then (if lower then 0 else 2*L*(1-z))
  else if lower then 0.845*(1-z) else 3*(γ*(1-z)/2) + capped (γ*(1-z)/2)
def priceA (lower second : Bool) (z : Rat) :=
  if second then (if lower then 0 else (γ+σ)*θ)
  else if lower then γ*(1-z)/2 + 0.12*(1-z) else γ*(1-z)/2
def priceMid (lower second : Bool) (z : Rat) :=
  if second then Gstar
  else if lower then min (c*U+Gstar) (T*y + (cQ-r/2)*(2*U-size second z-y))
  else Fh T (U+1-z)

theorem affSize (a : Arc) (second : Bool) : Aff a (size second) := by unfold size; site_affine

theorem KAbove (a : Arc) (lower second : Bool) : Above a (fun z => priceK lower second z) := by
  cases second
  · unfold priceK
    simp only [Bool.false_eq_true, ite_false]
    apply Above.mul
    · decide +kernel
    apply Above.minPair (Aff.const _).above
    apply Above.minPair (Aff.const _).above
    apply Above.minPair
    · apply Aff.above; site_affine
    · apply Aff.above; site_affine
  · cases lower
    · simp only [priceK, Bool.false_eq_true, ite_true, ite_false]
      apply Above.add (Aff.const _).above
      apply Above.minPair <;> apply Aff.above <;> site_affine
    · exact (Aff.const _).above

theorem HAbove (a : Arc) (lower second : Bool) : Above a (fun z => priceH lower second z) := by
  cases second
  · cases lower
    · simp only [priceH, Bool.false_eq_true, ite_false]
      apply Above.add
      · apply Aff.above; site_affine
      · exact aboveCapped a
    · simp only [priceH, Bool.false_eq_true, ite_false, ite_true]
      apply Aff.above; site_affine
  · cases lower <;> simp only [priceH, Bool.false_eq_true, ite_false, ite_true] <;>
      apply Aff.above <;> site_affine

theorem AAff (a : Arc) (lower second : Bool) : Aff a (fun z => priceA lower second z) := by
  cases second <;> cases lower <;>
    simp only [priceA, Bool.false_eq_true, ite_false, ite_true] <;> site_affine

theorem midAbove (a : Arc) (lower second : Bool) : Above a (fun z => priceMid lower second z) := by
  cases second
  · cases lower
    · exact aboveHead a
    · simp only [priceMid, Bool.false_eq_true, ite_false, ite_true]
      have := affSize a false
      apply Above.minPair (Aff.const _).above
      apply Aff.above
      site_affine
  · exact (Aff.const _).above

def entries (lower second : Bool) (z : Rat) :=
  let M := size second z
  let mid := priceMid lower second z
  let A := priceA lower second z
  let H := priceH lower second z
  min (c*M+H) (min (r*U+c*(M-2*U)+mid+Astar+A)
    (r*U+(cQ-r/3-c)*(3*U-M-y)+(T-c)*y+Astar+A))

theorem entriesAbove (a : Arc) (lower second : Bool) : Above a (fun z => entries lower second z) := by
  have hm := affSize a second
  have hA := AAff a lower second
  simp only [entries]
  apply Above.minPair
  · exact Above.add (Aff.mul _ hm).above (HAbove a lower second)
  apply Above.minPair
  · apply Above.add _ hA.above
    apply Above.add _ (Aff.const _).above
    apply Above.add _ (midAbove a lower second)
    apply Aff.above; site_affine
  · apply Aff.above; site_affine

theorem contactPrice (hf : Boundary a f) (second : Bool) :
    Below a (fun z => cQ * α z * (size second z + f z)) := by
  have hsize := affSize a second
  have hh := hf.affine
  have hprod : Below a (fun z => α z * (size second z + f z)) := by
    apply alphaProduct (Aff.add hsize hh)
    · have := hf.increasing
      have := a.order
      unfold size; grind
    · have := (hf.between a.z (Rat.le_trans a.loBound a.bounds.1)).1
      have := Rat.le_trans a.loBound a.bounds.1
      have hθ : 0 ≤ θ := by decide +kernel
      have hfH : 0 ≤ fH := by decide +kernel
      unfold size; grind
  simp only [Rat.mul_assoc cQ]
  exact Below.mul (by decide +kernel) hprod

theorem highChord (hf : Boundary a f) (lower second : Bool) :
    Above a (fun z => highMargin lower second z (f z)) := by
  change Above a (fun z => D z (f z) - cQ*χ*(f z+min (f z) 2) -
    cQ*α z*(size second z+f z) - c*size second z + priceK lower second z +
    entries lower second z + improvement lower z (f z))
  exact Above.add (Above.add (Above.add (Above.sub (Above.subBelow
    (Above.sub (aboveD hf) (Aff.mul _ (Aff.add hf.affine (clippedAff hf))))
    (contactPrice hf second)) (Aff.mul _ (affSize a second)))
    (KAbove a lower second)) (entriesAbove a lower second)) (improvementAbove lower hf.affine)

end Interpolation

namespace Interpolation
open Excess

def segment (x y z : Rat) (hlo : fH ≤ x) (hxy : x < y) (hhi : y ≤ 1)
    (hside : y ≤ zc ∨ zc ≤ x) (h₁ : x ≤ z) (h₂ : z ≤ y) : Arc :=
  let p := (z-x)/(y-x)
  have hd : 0 < y-x := by grind
  have heq : p*(y-x) = z-x := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  { lo := x, hi := y, z := z, t := p
    ht := Rat.le_of_mul_le_mul_right (by rw [heq]; grind) hd
    ht' := Rat.le_of_mul_le_mul_right (by rw [heq]; grind) hd
    loBound := hlo, order := Rat.le_of_lt hxy, upper := hhi
    mix := by grind
    side := hside }

private theorem strictMin {w x y z : Rat} (h₁ : w < x) (h₂ : w < y) (h₃ : min x y ≤ z) :
    w < z := by grind

theorem Above.strict {a : Arc} {g : Rat → Rat} (hg : Above a g)
    (bound : Rat) (h₁ : bound < g a.lo) (h₂ : bound < g a.hi) :
    bound < g a.z := by
  have hmin := blendMono a (show min (g a.lo) (g a.hi) ≤ g a.lo by grind)
    (show min (g a.lo) (g a.hi) ≤ g a.hi by grind)
  rw [show blend a (min (g a.lo) (g a.hi)) (min (g a.lo) (g a.hi)) =
    min (g a.lo) (g a.hi) from Aff.const _] at hmin
  exact strictMin h₁ h₂ (Rat.le_trans hmin hg)

theorem along (a : Arc) (lower second : Bool) (bound E : Rat)
    (hlo : ∀ e, 0 ≤ e → bound < highMargin lower second a.lo e)
    (hhi : ∀ e, 0 ≤ e → bound < highMargin lower second a.hi e)
    (hlower : lower = true → a.z ≤ 0.5) (hE : 0 ≤ E) :
    bound < highMargin lower second a.z E := by
  have hx := splitBound _ a.loBound
  have hy := splitBound _ (Rat.le_trans a.loBound a.order)
  have hfirst := (highChord (atTwo a) lower second).strict bound
    (hlo 2 (by decide +kernel)) (hhi 2 (by decide +kernel))
  have hlast := (highChord (atSplit a) lower second).strict bound
    (hlo _ (by grind)) (hhi _ (by grind))
  exact strictMin hfirst hlast (highExcessReduction lower second a.z E
    (Rat.le_trans a.loBound a.bounds.1) hlower hE)

private theorem relax {x y z : Rat} (h : x ≤ y) (h' : y < z) : x < z := by grind

/-- The complete high-site scalar comparison over rational rates and
    nonnegative rational excesses. Both formulas apply at rate 1/2.
    The graph and cover arguments must supply the resources in this margin. -/
theorem highSite (lower second : Bool) (z E : Rat) (hz : fH ≤ z) (hu : z ≤ 1)
    (hlower : lower = true → z ≤ 0.5) (hupper : lower = false → 0.5 ≤ z)
    (hE : 0 ≤ E) :
    0.000000200 < highMargin lower second z E := by
  cases lower
  · rcases (@Rat.le_total z zc) with h | h
    · let s := segment 0.5 zc z (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (.inl (by decide +kernel)) (hupper rfl) h
      exact along s false second _ E
        (fun e he => relax (by decide +kernel) (fourRates second e he).2.2.1)
        (fun e he => relax (by decide +kernel) (fourRates second e he).2.2.2.1)
        (by simp) hE
    · let s := segment zc 1 z (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (.inr (by decide +kernel)) h hu
      exact along s false second _ E
        (fun e he => relax (by decide +kernel) (fourRates second e he).2.2.2.1)
        (fun e he => relax (by decide +kernel) (fourRates second e he).2.2.2.2)
        (by simp) hE
  · let s := segment fH 0.5 z (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (.inl (by decide +kernel)) hz (hlower rfl)
    exact along s true second _ E
      (fun e he => (fourRates second e he).1)
      (fun e he => relax (by decide +kernel) (fourRates second e he).2.1)
      hlower hE

end Interpolation


namespace Interpolation
open Excess

/- The medium and high-two-small cases can also be bounded directly.
   We lower-bound the signed saving by its full linear extension, use
   monotonicity to evaluate the increment charge on the right of a
   short interval, and keep the full path discount below fH. -/

def jump := (1-χ)*B/v
def floorBase (z benefit : Rat) :=
  P*w z + ωb*(1-z) - LN - (2+(ρ+B-z)/v+2*d*(1+z)-benefit+jump)
def floorSlope := Br-d-P*ds/2

private theorem signedLower (x p : Rat) (hp : 24.55 ≤ p) :
    p*x ≤ p*posPart x - 24.55*posPart (-x) := by
  have := Rat.mul_le_mul_of_nonneg_right hp (show 0 ≤ max (0:Rat) (-x) by grind)
  rcases (@Rat.le_total 0 x) with h | h
  · rw [pos h, neg (show -x ≤ 0 by grind)]; grind
  · rw [neg h, pos (show 0 ≤ -x by grind)]
    rw [show max (0:Rat) (-x) = -x by grind] at this
    grind

private theorem floorCompare (P w ds E Br ωb z A recovery LN core benefit path jump indicator d : Rat)
    (hs : 24.55 ≤ P) (ha : 0 ≤ A) (hr : 0 ≤ recovery)
    (hp : benefit ≤ path) (hj : indicator ≤ jump) :
    P*w + ωb*(1-z) - LN - (core-benefit+jump) + (Br-d-P*ds/2)*E ≤
      P*posPart (w-ds*E/2) - 24.55*posPart (ds*E/2-w) +
      Br*E+ωb*(1-z)+A*recovery-LN-(core-path+indicator)-d*E := by
  have hl := signedLower (w-ds*E/2) P hs
  rw [show -(w-ds*E/2) = ds*E/2-w by grind] at hl
  have := Rat.mul_nonneg ha hr
  grind only

theorem floorAt (z E benefit : Rat) (hE : 0 ≤ E)
    (hp : benefit ≤ ω*min h (posPart (1-z-θ))) :
    floorBase z benefit + floorSlope*E ≤ D z E := by
  have hτ : 0 ≤ τ := by decide +kernel
  have hj : 0 ≤ jump := by decide +kernel
  exact floorCompare P (w z) ds E Br ωb z Aτ (min E τ) LN (2+(ρ+B-z)/v+2*d*(1+z))
    benefit _ jump (if zc ≤ z then jump else 0) d (by decide +kernel)
    (by decide +kernel) (by grind) hp (by grind)

private theorem baseSlope (P u D ωb LN ρ B v d b j x y : Rat) :
    (P*((1+u)*y-D*(1+2*y))+ωb*(1-y)-LN-(2+(ρ+B-y)/v+2*d*(1+y)-b+j))
     - (P*((1+u)*x-D*(1+2*x))+ωb*(1-x)-LN-(2+(ρ+B-x)/v+2*d*(1+x)-b+j))
    = (P*(1+u-2*D)-ωb+1/v-2*d)*(y-x) := by
  simp only [Rat.div_def]
  grind

private theorem raiseBase (a b x y z : Rat)
    (hp : 0 ≤ z) (he : b-a=z) (h : b+x ≤ y) : a+x ≤ y := by grind

theorem floorFrom (x z E benefit : Rat) (hE : 0 ≤ E) (hx : x ≤ z)
    (hp : benefit ≤ ω*min h (posPart (1-z-θ))) :
    floorBase x benefit + floorSlope*E ≤ D z E := by
  have hs : 0 ≤ P*(1+u-2*ds)-ωb+1/v-2*d := by decide +kernel
  have hx' := Rat.mul_nonneg hs (show 0 ≤ z-x by grind)
  have he : floorBase z benefit - floorBase x benefit =
      (P*(1+u-2*ds)-ωb+1/v-2*d)*(z-x) :=
    baseSlope P u ds ωb LN ρ B v d benefit jump x z
  exact raiseBase _ _ _ _ _ hx' he (floorAt z E benefit hE hp)

def mediumBand (l r : Rat) : Prop :=
  0 ≤ floorSlope - cQ*α r - Sb - γ/2 ∧ floorSlope - cQ*α r - S ≤ 0 ∧
  0 < floorBase l (ω*h) + (min 0.5 (2*θ*c) + min (γ*(1-r)) (c*(1+κ))) -
    cQ*α r*(2+2*r+2*θ) + (floorSlope-cQ*α r-S)

theorem mediumBands : mediumBand κ 0.225 ∧ mediumBand 0.225 fH := by
  unfold mediumBand
  decide +kernel

private theorem mediumPay (B D ℓ a x b s γ j e hf hr l : Rat)
    (hd : B + ℓ*(j+e) ≤ D)
    (hprice : x ≤ a*(l+j+e))
    (hh : hr ≤ hf)
    (hj : 0 ≤ j) (he : e ≤ 1)
    (hgood : 0 ≤ ℓ-a-b-γ/2 ∧ ℓ-a-s ≤ 0 ∧ 0 < B + hr - a*l + (ℓ-a-s)) :
    0 < D+hf-γ*j/2-x-b*j-s*e := by
  have := Rat.mul_nonneg hgood.1 hj
  have := Rat.mul_le_mul_of_nonneg_right hgood.2.1 (show 0 ≤ 1-e by grind)
  grind


private theorem varyCharge (x y z w : Rat) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hz : 0 ≤ z) (hzw : z ≤ w) : x*z ≤ y*w :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hzw hx)
    (Rat.mul_le_mul_of_nonneg_right hxy (Rat.le_trans hz hzw))

private theorem priceUpper (z r Y Z : Rat) (hz : 0 ≤ z) (h : z ≤ r) (hY : 0 ≤ Y+Z) :
    cQ*α z*(2+2*z+2*θ+Y+Z) ≤ cQ*α r*(2+2*r+2*θ+Y+Z) := by
  have hθ : 0 ≤ θ := by decide +kernel
  have hc : 0 ≤ cQ := by decide +kernel
  exact varyCharge _ _ _ _ (Rat.mul_nonneg hc (alphaBounds z hz).1)
    (Rat.mul_le_mul_of_nonneg_left (alphaMono z r hz h) hc) (by grind) (by grind)

private theorem mediumBenefit (x y gamma b k : Rat)
    (h : x ≤ y) (hg : 0 ≤ gamma) : b+min (gamma*(1-y)) k ≤ b+min (gamma*(1-x)) k := by
  have := Rat.mul_le_mul_of_nonneg_left h hg
  grind

theorem mediumInside (l r z j e : Rat) (hz : 0 ≤ z) (hl : l ≤ z) (hr : z ≤ r)
    (hu : z ≤ fH) (hj : 0 ≤ j) (he : 0 ≤ e) (he₁ : e ≤ 1) (hb : mediumBand l r) :
    0 < mediumMargin z j e := by
  have hdef : h = 1-fH-θ := rfl
  have hh : h ≤ posPart (1-z-θ) := by unfold posPart; grind
  have hp : ω*h ≤ ω*min h (posPart (1-z-θ)) := by rw [minL hh]; grind
  have hd := floorFrom l z (j+e) (ω*h) (Rat.add_nonneg hj he) hl hp
  have hprice := priceUpper z r j e hz hr (Rat.add_nonneg hj he)
  have hbenefit := mediumBenefit z r γ (min 0.5 (2*θ*c)) (c*(1+κ)) hr (by decide +kernel)
  unfold mediumMargin
  rw [Rat.add_assoc (D z (j+e)) (min 0.5 (2*θ*c))]
  exact mediumPay (floorBase l (ω*h)) (D z (j+e)) floorSlope (cQ*α r)
    _ Sb S γ j e _ _ (2+2*r+2*θ) hd hprice hbenefit hj he₁ hb

theorem mediumSite (z j e : Rat) (hl : κ ≤ z) (hu : z ≤ fH)
    (hj : 0 ≤ j) (he : 0 ≤ e) (he₁ : e ≤ 1) : 0 < mediumMargin z j e := by
  have hz := Rat.le_trans (by decide +kernel : 0 ≤ κ) hl
  rcases (@Rat.le_total z 0.225) with h | h
  · exact mediumInside κ 0.225 z j e hz hl h hu hj he he₁ mediumBands.1
  · exact mediumInside 0.225 fH z j e hz h hu hu hj he he₁ mediumBands.2

def highBand (l r : Rat) : Prop :=
  0 < floorBase l 0 - cQ*α r*(2+2*r+2*θ) ∧
  0 < floorBase l 0 - cQ*α r*(2+2*r+2*θ) + (floorSlope-cQ*α r-Sb)*(2*y)

theorem highBands : highBand fH 0.30 ∧ highBand 0.30 0.5 ∧ highBand 0.5 1 := by
  unfold highBand
  decide +kernel

private theorem highPay (B D ℓ a x s E l Y : Rat)
    (hd : B + ℓ*E ≤ D)
    (hprice : x ≤ a*(l+E))
    (he : 0 ≤ E) (hy : E ≤ Y)
    (hgood : 0 < B-a*l ∧ 0 < B-a*l+(ℓ-a-s)*Y) :
    0 < D-x-s*E := by
  rcases (@Rat.le_total 0 (ℓ-a-s)) with h | h
  · have := Rat.mul_nonneg h he
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ Y-E by grind)
    grind

theorem twoSmallInside (l r z E : Rat) (hz : 0 ≤ z) (hl : l ≤ z) (hr : z ≤ r)
    (hE : 0 ≤ E) (he : E ≤ 2*y) (hb : highBand l r) :
    0 < twoSmallMargin z E (cQ*α z) := by
  have hh : 0 ≤ h := by decide +kernel
  have hp : 0 ≤ ω*min h (posPart (1-z-θ)) :=
    Rat.mul_nonneg (by decide +kernel) (by unfold posPart; grind)
  have hd := floorFrom l z E 0 hE hl hp
  have hprice := priceUpper z r E 0 hz hr (by grind)
  rw [Rat.add_zero, Rat.add_zero] at hprice
  exact highPay (floorBase l 0) (D z E) floorSlope (cQ*α r) _ Sb E
    (2+2*r+2*θ) (2*y) hd hprice hE he hb

theorem twoSmallSite (z E : Rat) (hl : fH ≤ z) (hu : z ≤ 1)
    (hE : 0 ≤ E) (he : E ≤ 2*y) : 0 < twoSmallMargin z E (cQ*α z) := by
  have hz := Rat.le_trans (by decide +kernel : 0 ≤ fH) hl
  rcases (@Rat.le_total z 0.30) with h | h
  · exact twoSmallInside fH 0.30 z E hz hl h hE he highBands.1
  rcases (@Rat.le_total z 0.5) with h' | h'
  · exact twoSmallInside 0.30 0.5 z E hz h h' hE he highBands.2.1
  · exact twoSmallInside 0.5 1 z E hz h' hu hE he highBands.2.2

end Interpolation


/- Audit the common refinement used in the discrete low-site checks.
   Every row starts where the previous row ended. Both sets of credits
   decrease weakly, so the smaller credit is used at a shared endpoint. -/
def validRows (left K β : Rat) : List HeadRow → Bool
  | [] => decide (left = 0.24)
  | row :: rest =>
    decide (left = row.lo ∧ row.lo < row.hi ∧ K ≤ row.K ∧
      0 < row.assigned ∧ row.assigned ≤ β) &&
    validRows row.hi row.K row.assigned rest

theorem headPartition :
    headRows.length = 151 ∧ validRows 0 3.410407 1 headRows = true := by decide +kernel

theorem allLowRows (z : Rat) (hz : z = f ∨ z = κ) (row : HeadRow) (hr : row ∈ headRows) :
    lowTest z row.lo (fullCoeff row) row.assigned = true ∧
    incomingTest z row row.lo = true ∧ incomingTest z row row.hi = true := by
  have hall : headRows.all (rowTest z) = true := by
    rcases hz with h | h
    · rw [h]; exact allLowRows_f
    · rw [h]; exact allLowRows_κ
  have hd := List.all_eq_true.mp hall row hr
  simp only [rowTest, Bool.and_eq_true] at hd
  exact ⟨hd.1.1, hd.1.2, hd.2⟩

end Reservations.Sites
