import Reservations.ControlExpr

/-!
# Exact real expressions for the regional comparison

The four modes are the mixed row, the first nonmixed row, and the
two endpoint limits of the last row. Expressions on the grid are
evaluated as signed packed polynomials, with the same operations
defining the real-valued expressions in the statement.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Expr
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

inductive Mode where
  | mixed
  | first
  | low
  | high
  deriving DecidableEq

def f := Expr.const
def b := Expr.arg
def w := 1-b
def lam := f 20000000000000 32682878460743
def rho := f 3624384842163 50000000000000
def portion := f 4999999 5000000
def phi := f 6115454222321 10000000000000
def eps := f 3624384842163 50000000000000000000
def rStar := f 7317121539257 12682878460743
def X0 := f 791146536366045348533199953 2795573349379928000000000000
def C0 := f 214475316094609 20000000000000
def CH := f 69490383764799 6250000000000
def CB := f 1222648223911821 100000000000000
def qPart := f 1202888934621623731283283882991759979 1516524175177745543105375693643784521
def gPart := f 313635240556121811822091810652024542 1516524175177745543105375693643784521

def beta : Mode → Expr
  | .mixed => f 516 1000
  | .high => f 69 100
  | _ => f 53 100

def rate : Mode → Expr
  | .mixed => C0
  | .high => CB
  | _ => CH

def Xmax : Mode → Expr
  | .mixed => f 2731998735283 8000000000000
  | .first => f 2 3
  | _ => f 7 6

def gamma (m : Mode) := if m = .mixed then f 15 1000 else
  byUpper 275 0 (byUpper 400 (f 21 1000) 0)

def psi (m : Mode) := f 999999 1000000 - beta m*b
def bar (m : Mode) := psi m+gamma m*b
def tau := b-(b-w*rStar).pos
def omega (m : Mode) := if m = .mixed then qPart*tau+gPart*(b-(b-w).pos) else tau
def bonus := f 235 100*b*(f 356 1000-b).pos

def goal : Mode → Expr
  | .mixed => omega .mixed
  | .first => tau+bonus
  | _ => tau+bonus-(b-tau)*f 1 2

def alpha := 1-(1-lam*(2-b)).pos
def tiny := f 29 100*b

def mixedG :=
  byUpper 300 tiny <| byUpper 330 (f 30 100*b) <| byUpper 335 tiny <|
  byUpper 355 (f 105 800) <| byUpper 360 (f 1105 7880) <|
  byUpper 420 (f 11775 78200) <| byUpper 460 (f 129 750) <|
  byUpper 495 (f 131 735) <| byUpper 600 ((f 132 1000-f 2 21*(b-f 495 1000))*f 1000 725) <|
  byUpper 700 ((f 122 1000-f 11 100*(b-f 60 100))*f 4 3) <|
  byUpper 750 ((f 111 1000-f 16 100*(b-f 70 100))*f 4 3) <|
  byUpper 900 ((f 105 1000-f 8 75*(b-f 75 100))*f 5 4)
    ((f 106 1000-f 4 100*b)*f 8 7)

def plainG :=
  byUpper 275 tiny <| byUpper 300 (f 98 837) <| byUpper 330 (f 105 820) <|
  byUpper 355 (f 1215 8000) <| byUpper 400 (f 124 800) <|
  byUpper 500 ((f 9725 100000-f 525 10000*(b-f 40 100))*f 5 4) <|
  byUpper 600 ((f 92 1000-f 125 1000*(b-f 50 100))*f 5 4) <|
  byUpper 900 ((f 795 10000-f 4 30*(b-f 60 100))*f 5 4)
    ((f 135 1000-f 10 100*b)*f 8 7)

def G (m : Mode) := if m = .mixed then mixedG else plainG
def S (m : Mode) := psi m+G m
def U (m : Mode) := (1-lam*b)*S m
def c := f 24 100+f 30 100*(b-f 60 100-(b-f 80 100).pos)-f 375 100*(b-f 86 100).pos
def v := f 125 1000+f 8 100*(b-f 90 100)
def middleV (m : Mode) := if m = .mixed then bar m-f 20 100*(b-f 86 100).pos else
  psi m-f 155 1000*b*b*(psi m-4*G m-c*S m)
def V (m : Mode) := byUpper 600 (bar m) <| byUpper 900 (middleV m)
  ((1-v-(2*lam*b-1-v).pos)*S m)
def Vplus (m : Mode) := (1-f 145 1000*b*b)*S m

def old (m : Mode) (j : ℕ) := 2*bar m*(w-2*rho*f j 1).pos*f 1 9
def new (m : Mode) (j : ℕ) :=
  if j = 0 then U m*alpha*(w-eps).pos+V m*w
  else
    let s := 2*w-4*rho*f j 1
    U m*(s.pos-f 31 100*(-s).pos)+(V m-U m)*alpha*(w-4*rho*f j 1-eps).pos

def score (m : Mode) (j : ℕ) := f 3 4*((1-portion)*old m j+portion*new m j*f 1 7)
def loss (m : Mode) (j : ℕ) := (score m 0-score m j)*f 1 j
def estimate (m : Mode) (j : ℕ) (x : Expr) :=
  let r := w+x
  let h := f 513 1000*(f 5 3-r)
  score m 0-r*((1-h)*loss m j+h*loss m 1)

def strong (m : Mode) (x : Expr) :=
  let r := w+x
  let a := 2*bar m*w*(1-r)*f 1 9
  let z := w*(Vplus m*(1-2*r+w)+U m*lam*(f 96 100-f 16 10*w-f 32 10*x))*f 1 7
  f 3 4*((1-portion)*a+portion*z)

def gross (m : Mode) (j : ℕ) (x : Expr) :=
  rate m*b*byUpper 934 (estimate m j x) (strong m x)

def J (m : Mode) (x : Expr) := if m = .mixed then (b-omega m)*(x-X0).pos else 0

def beforeHalf := byStrict 500 (Or.inl rfl)
def before70 := byStrict 700 (Or.inr (Or.inl rfl))
def before86 := byStrict 860 (Or.inr (Or.inr rfl))

def toll (m : Mode) (x : Expr) := if m = .mixed then
  byUpper 450 0 (before86 (f 26 1000*(2*x-f 33 100).pos) 0) else 0

def target (m : Mode) (x : Expr) :=
  goal m-(phi-f 1 2)*x-J m x-toll m x

def cap (m : Mode) (x : Expr) := if m = .mixed then
  before70 0 (byUpper 745 (f 5 10000*x) <| byUpper 934 (f 1 100000*x) 0) else 0

def ordinary (m : Mode) (x : Expr) := if m = .mixed then
  (byUpper 335 1 (beforeHalf (f 9661 10000) (byUpper 530 (f 985 1000) 1)))*target m x
  else target m x

def increment (x : Expr) :=
  let r := w+x
  let a := (1+alpha)*w
  let z := byUpper 450 (a-4*rho*r-f 736001 1000000) ((a-rho-f 736 1000)*(1-r))
  f 3 4*C0*b*portion*f 160 1000*z*f 1 7

def gap (m : Mode) (j : ℕ) (x : Expr) := gross m j x-cap m x-ordinary m x
def poles (j : ℕ) (x : Expr) :=
  byUpper 335 0 <| beforeHalf (gross .mixed j x-cap .mixed x+increment x-target .mixed x) 0

def ends : List ℕ := [
  75086648931956261116864586535978,
  75086690752625194206431736000000,
  158657047436167500000000000000000,
  158728028618804328505359780000000,
  173080415384910000000000000000000,
  190388456923401000000000000000000,
  193273130513149500000000000000000,
  204811824872143500000000000000000,
  205388759590093200000000000000000,
  207696498461892000000000000000000,
  211075072572745600555068645000000,
  230773887179880000000000000000000,
  242312581538874000000000000000000,
  242369324664314529714720674535978,
  242369366484983462804287824000000,
  259620623077365000000000000000000,
  265389970256862000000000000000000,
  285582685385101500000000000000000,
  288467358974850000000000000000000,
  305775400513341000000000000000000,
  326010704351162597103215868000000,
  346160830769820000000000000000000,
  403854302564790000000000000000000,
  409652000396672798312576762535978,
  409652042217341731402143912000000,
  429816364872526500000000000000000,
  432701038462275000000000000000000,
  461547774359760000000000000000000,
  493293380083520865701071956000000,
  496163857436742000000000000000000,
  519241246154730000000000000000000,
  531096774987073750000000000000000,
  538857026565019800000000000000000,
  576934717949700000000000000000000]

def check (m : Mode) (j : ℕ) (x : Expr) (q : Cell) :=
  ((gap m j x).run q).passes &&
    (if m = .mixed then ((poles j x).run q).passes else true)

def tests (m : Mode) (j : ℕ) : Bool := grid ends fun q =>
  check m j 0 q && check m j (Xmax m) q &&
    (if m = .mixed then check m j X0 q && check m j (f 165 1000) q else true)

end Reservations.Exterior.Controls.Region
