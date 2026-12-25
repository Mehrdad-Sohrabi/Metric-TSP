import Std

/-!
# Rational certificates for the signed projection, Section 13

The finite checks in this file use kernel reduction on exact integers and
rationals. The input to the pricing calculation is the manuscript's two
witness tables. Selection, transfer and final averaging lemmas state their
hypotheses explicitly. The step from an arbitrary occurrence graph to
these hypotheses is separate.
-/

namespace Reservations.Signed

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def q : Rat := 497792 / 1000000
def σ : Rat := 291142 / 1000000
def T : Rat := 11 / 80
def V : Rat := 108844 / 1000000
def E : Rat := 5 / 6
def N : Rat := 16384
def target : Rat := 5453406 / 10000000
def margin : Rat := 1 / 100000000
def truncation : Rat := 1 / 1000000000

/-! ## Algebra of the signed comparison -/

/-- The complement on positive coefficients in the signed join argument.
The argument proving that a join of the required cost exists is separate. -/
theorem signed_join_score (positive paid compare : Rat)
    (h : paid ≤ positive - compare) : compare ≤ positive - paid := by grind

/-- Lower bound used for linearizing the reward for an odd group. -/
theorem odd_group_reward (weight : Rat) (nonneg : 0 ≤ weight) (a b : Bool) :
    weight * (if a != b then 1 else 0) ≥
      weight * ((if a then 1 else 0) - (if b then 1 else 0)) := by
  cases a <;> cases b <;> simp <;> grind

/-- The row price after the quotient comparison. -/
theorem quotient_price (hit collapsed : Bool) :
    (if hit then (1/2 : Rat) else if collapsed then 0 else 2/3) =
      1/2 + (if hit then 0 else 1)/6 -
        2/3 * (if hit then 0 else 1) * (if collapsed then 1 else 0) := by
  cases hit <;> cases collapsed <;> decide +kernel

theorem orientation_averages (a cneg cpos m : Rat) :
    1/4 + (1/2 : Rat)*(1-(2+m)/5) = 11/20 - m/10 ∧
    1/4 + (1/4 : Rat)*((4-a)/5) + (1/8 : Rat)*((4-cpos)/5+(1+cneg)/5)
      = 23/40 - a/20 + (cneg-cpos)/40 := by grind

/-- Joint price in the second comparison, before applying the factor 2/3. -/
theorem joint_loss (w s r f : Rat) :
    w*f+s*(1-r)/4 = s/4+(w-s/2)*f - s*(r-2*f)/4 := by grind

def secondShift (w s c : Rat) : Rat := if 2*w < s then 20*T*c/3 else 0

theorem transfer_second (w s c g : Rat) :
    T*(7/12*(w+s) - s*(1-g)/12 - c/3*max (w-s/2) 0)
      + (s-2*w)*secondShift w s c/40 =
    T*(w*(7/12-c/3)+s*(1/2+(2*c+g)/12)) := by
  unfold secondShift T
  rw [Rat.max_def]
  split
  · split
    · grind
    · have he : s = 2*w := by grind
      rw [he]
      grind
  · split <;> grind

def thirdShift (w s b l : Rat) : Rat := if 2*w < s then b+l else 0

theorem transfer_third (w s A B b l D : Rat) (hs : 0 ≤ s)
    (hA : -l ≤ A) (ha : A ≤ b) (hab : A+B ≤ D) :
    2*w*(A+thirdShift w s b l)+s*(B-thirdShift w s b l)
      ≤ (2*w-s)*b+s*D := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hab hs
  unfold thirdShift
  split
  · have h₂ := Rat.mul_le_mul_of_nonneg_left hA
      (show 0 ≤ s-2*w by grind)
    grind
  · have h₂ := Rat.mul_le_mul_of_nonneg_left ha
      (show 0 ≤ 2*w-s by grind)
    grind

theorem third_effective_price (w s A B b l D z : Rat) (hs : 0 ≤ s)
    (hA : -l ≤ A) (ha : A ≤ b) (hab : A+B ≤ D) :
    w*(7/12-b/12)+s*(1/2+(z+b-D)/24) ≤
      w*(7/12-A/12)+s*(1/2+(z-B)/24) + (s-2*w)*thirdShift w s b l/24 := by
  have h := transfer_third w s A B b l D hs hA ha hab
  grind

/-! ## Selection probabilities and price corrections -/

theorem selection_from_exclusion (actual excluded cap : Rat)
    (he : excluded ≤ cap) (h : (1-excluded)/4 ≤ actual) :
    (1-cap)/4 ≤ actual := by grind

theorem selection_constants :
    (1-17/32 : Rat)/4 = 15/128 ∧ (1-10/16 : Rat)/4 = 3/32 ∧
    (1-7/16 : Rat)/4 = 9/64 ∧ (1-9/16 : Rat)/4 = 7/64 ∧
    (1-3/4 : Rat)/4 = 1/16 := by decide +kernel

theorem witness_union (f₁ f₂ intersection obstruction : Rat)
    (h₁ : 15/128 ≤ f₁) (h₂ : 15/128 ≤ f₂)
    (h₃ : 3/64 ≤ obstruction)
    (h₄ : intersection ≤ (f₂-obstruction)/2) :
    51/256 ≤ f₁+f₂-intersection := by grind

theorem optional_witness :
    (60/256 : Rat) ≤ 51/256+5/16*(15/128) ∧
    (60/256 : Rat) ≤ 2*(15/128) := by decide +kernel

theorem two_slot_gain (f₁ f₂ joint : Rat)
    (h₁ : 15/128 ≤ f₁) (h₂ : 15/128 ≤ f₂) (h : joint ≤ f₂/4) :
    75/512 ≤ f₁+f₂-3*joint := by grind

theorem postponed_tests (X Y Z charge : Rat)
    (h : (15/32 ≤ X ∧ 6/16 ≤ Y ∧ charge ≤ 0) ∨
         (33/64 ≤ X ∧ 7/16 ≤ Y ∧ charge ≤ 5/512) ∨
         (1/2 ≤ X ∧ 7/16 ≤ Y ∧ charge ≤ 1/128) ∨
         (9/16 ≤ X ∧ 8/16 ≤ Y ∧ charge ≤ 10/512))
    (hz : 3/64 ≤ Z) : 33/256 ≤ (2*X+Y)/16+Z-charge := by grind

theorem single_mark_counts :
    33/256+369/(4*N*T) ≤ 87/512 ∧ 33/256+211/(4*N*T) ≤ 39/256 ∧
    33/256+202/(4*N*T) ≤ 155/1024 ∧ 33/256+176/(4*N*T) ≤ 38/256 ∧
    33/256+70/(4*N*T) ≤ 35/256 ∧ 33/256+105/(4*N*T) ≤ 36/256 ∧
    33/256+158/(4*N*T) ≤ 75/512 ∧
    112/(4*N*T) ≤ 51/4096 ∧ 35/(4*N*T) ≤ 1/256 ∧
    66/(4*N*T) ≤ 15/2048 ∧ 132/(4*N*T) ≤ 30/2048 := by decide +kernel

theorem first_second_cancellation (e τ ρ : Rat)
    (h : 1339-896-e+τ ≤ ρ) :
    T*(τ/(4*N*T))/3 = E*τ/(10*N) ∧
    E*1339/(40*N) ≤ E*(τ+ρ+896)/(40*N)+T*(-2*τ/(4*N*T)+e/(4*N*T))/12 := by
  unfold N E T
  grind

/-! ## Exact constants for the biased mask -/

def η : Rat := max (q*σ/(2-q^3*σ)) (q^2/(4-2*q^2-q^4))
def u : Rat := q*η
def L (r : Rat) : Rat := if r=q then q*u else η
def U (r : Rat) : Rat := r*(1+L r)/2
def M (r : Rat) : Rat := if r=q then u else U q
def b₀ : Rat := (1+3*η)/4
def b₁ : Rat := 310927/1000000
def b₃ : Rat := -(σ^2)/2
def D₀ : Rat := q*b₀ - σ^2*(U σ-η)/2
def D₁ : Rat := (q^2+σ)*(1+2*L q+η)/4
def D₃ : Rat := (1-σ)*η
def reducedBias : Rat := σ-(1-σ)/10

theorem character_bounds :
    0 < σ ∧ σ < q ∧ q < 1/2 ∧ σ^3 < q ∧
    0 < L q ∧ L q < u ∧ u < η ∧ η ≤ σ*(1-u)/2 ∧
    η ≤ q*U q ∧ q*(U q + u)/2 ≤ η ∧ σ*U q ≤ η ∧
    0 < U σ ∧ U σ ≤ U q ∧ σ ≤ q*(1-u) ∧ σ^2/2 ≤ η := by decide +kernel

def rawFour : Rat := (1+15*η)/8

theorem unrepresented_prices :
    rawFour + u ≤ b₀ ∧ (1-q)*L q + q*rawFour ≤ D₀ ∧
    (q-σ^3)/4 > 0 ∧ q*b₀ + σ^2/4*(-σ*(1+η)+2*η) = D₀ := by decide +kernel

def lowEstimate (r : Rat) : Rat := L r + (r-σ)*u + (σ+r)*U q
def highEstimate (r t : Rat) : Rat :=
  t*U r + σ*U t + (1-σ*t/2)*L r + max (t*M t+σ*t*u/2) (σ*t*U q/2)

theorem single_representation_prices :
    3*η ≤ 4*b₁-1 ∧ L q+2*η+q*(η+u) ≤ 4*b₁-1 ∧
    3*η+σ*(L q+u) ≤ 4*b₁-1 ∧ q*U q+η+σ*(η+u) ≤ 4*b₁-1 ∧
    lowEstimate q ≤ 4*b₁-1 ∧ lowEstimate σ ≤ 4*b₁-1 ∧
    highEstimate q q ≤ 4*b₁-1 ∧ highEstimate q σ ≤ 4*b₁-1 ∧
    highEstimate σ q ≤ 4*b₁-1 ∧ highEstimate σ σ ≤ 4*b₁-1 ∧
    (q*σ+σ)*(1+3*η) ≤ 4*D₁ ∧ (1+q)^2 ≤ 10*(1-q) ∧
    0 < reducedBias ∧ reducedBias < σ ∧
    (1-σ+reducedBias)*η + reducedBias*b₁ ≤ D₁ := by decide +kernel

theorem surrogate_probability (p₀ p₁ : Rat) (h₀ : (1-q)/4 ≤ p₀)
    (h₁ : p₁ ≤ (1+q)^2/4) : (1+1/10)*p₁ ≤ p₀+p₁ := by
  have h₂ : (1+q)^2 ≤ 10*(1-q) := by decide +kernel
  grind

theorem truncation_loss (n δ : Rat) (hd : 0 ≤ δ)
    (h : (n+1)*δ ≤ 1/1000000000000) : 40*n*δ ≤ truncation := by
  unfold truncation
  grind

/-! ## From sign-specific prices to the deterministic comparison -/

def mix (a b c : Rat) : Rat := (a+T*b+V*c)/(1+T+V)

theorem nonslot_prices :
    target + margin ≤ mix (13/24) (7/12-1/48) (7/12-u/12) ∧
    mix (1/2) (7/12) (7/12+η/12) ≤ target - margin := by decide +kernel

theorem signed_row (w p : Rat)
    (lo : 0 ≤ w → target+margin ≤ p) (hi : w < 0 → p ≤ target-margin) :
    target*w + margin*(if 0 ≤ w then w else -w) ≤ p*w := by
  split
  · next h =>
      have h' := Rat.mul_le_mul_of_nonneg_right (lo h) h
      grind
  · next h =>
      have h' := Rat.mul_le_mul_of_nonneg_right (hi (by grind)) (show 0 ≤ -w by grind)
      grind

theorem price_sum (rows : List (Rat × Rat))
    (prices : ∀ r ∈ rows, (0 ≤ r.1 → target+margin ≤ r.2) ∧
      (r.1 < 0 → r.2 ≤ target-margin)) :
    target * (rows.map Prod.fst).sum +
      margin * (rows.map (fun r => if 0 ≤ r.1 then r.1 else -r.1)).sum ≤
      (rows.map (fun r => r.2*r.1)).sum := by
  induction rows with
  | nil => simp <;> grind
  | cons x xs ih =>
    have h := prices x (by simp)
    have h₁ := signed_row _ _ h.1 h.2
    have h₂ := ih (fun r hr => prices r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons]
    grind

theorem best_realized_score (a b c realized total mass : Rat) (hm : 0 ≤ mass)
    (h : target*total + margin*mass ≤ mix a b c)
    (loss : c-truncation*mass ≤ realized) :
    target*total ≤ max (max a b) realized := by
  have h₁ : a ≤ max (max a b) realized := by rw [Rat.max_def, Rat.max_def]; split <;> split <;> grind
  have h₂ : b ≤ max (max a b) realized := by rw [Rat.max_def, Rat.max_def]; split <;> split <;> grind
  have h₃ : realized ≤ max (max a b) realized := by rw [Rat.max_def]; split <;> grind
  unfold mix T V margin at h
  unfold truncation at loss
  grind

/-! ## The two rational witness tables

The integers below are exactly the numerators at scale 6·10^10. A panel
is encoded as a decimal number with one digit per lower slot. In order
the digits 1 through 6 stand for a01, a11, b10, b11, c00, c01. The empty
panel is 0. A row in state A has a single retained value, stored first.
History increments are in lexicographic order on (D_j,D_i).

The checks below validate each key and its range, count the assignment
multiplicities, and recompute the actual conditional means in Lean.
These avoid treating the rounded prices in the paper as input hypotheses.

SHA-256 of entries.txt
7221acf1160aa2c5489e27f62b40eaa248089dff3c5aeed75ef53a8eb378f2bf

SHA-256 of increments.txt
a12299d2b483eb79872b98cb7bbfdce9ba12b17291f0cebf992109568f0fe77f
-/

namespace Table

structure Cell where
  key : Nat
  left : Int
  right : Int
  history : List Nat

def unit : Int := 60000000000
def d : Int := 10000000000
def cap : Int := 90000000000
def full : Int := 50000000000

/-- A slot in state A has two possible signs of the hidden coin. -/
def orientations (slot : Nat) : Nat := if slot ≤ 2 then 2 else 1
def bit (slot : Nat) : Bool := 2 ≤ slot && slot ≤ 4
def positive (slot : Nat) : Bool := slot == 1 || slot == 4 || slot == 6

def partner (s : Nat) : Nat := if s % 2 == 1 then s+1 else s-1

def validPair (a b : Nat) (mark : Bool) : Bool :=
  1 ≤ a && a ≤ 6 && 1 ≤ b && b ≤ 6 && (bit a != bit b) == mark

def validKey (layout : Nat) (mark : Bool) (k : Nat) : Bool :=
  if layout == 0 then k == 0 else
  if layout < 300 then validPair (k/10) (k%10) mark else
  validPair (k/1000) (k/100%10) mark &&
    validPair (k/10%10) (k%10) mark && partner (k/1000) == k/10%10

def multiplicity (layout k : Nat) : Nat :=
  if layout == 0 then 1 else
  if layout < 300 then orientations (k/10) * orientations (k%10) else
  orientations (k/1000) * orientations (k/100%10) * orientations (k%10)

def assignmentCount (layout : Nat) : Nat :=
  if layout == 0 then 1 else if layout < 300 then 32 else 128

def supportSize (layout : Nat) : Nat :=
  if layout == 0 then 1 else if layout < 300 then 18 else 54

def ordered : List Cell → Bool
  | [] | [_] => true
  | x :: y :: rest => x.key < y.key && ordered (y :: rest)

def Cell.neg (c : Cell) (negRight : Bool) : Int := if negRight then c.right else c.left
def Cell.pos (c : Cell) (negRight : Bool) : Int := if negRight then c.left else c.right

/-- Sum with denominator 16 for two independent histories with weights (2,1,1)/4. -/
def historyTotal : List Nat → Nat
  | [a,b,c,e,f,g,h,i,j] => 4*a+2*b+2*c+2*e+f+g+2*h+i+j
  | _ => 0

def identical (k : Nat) : Bool := k == 33 || k == 44 || k == 55 || k == 66

def paidPair (a b : Nat) : Bool := a != 2 && b != 2 && positive a == positive b
def floorOf (a : Nat) : Int := if a == 1 then 4*d else -d

def doubleCovered (k : Nat) : Bool :=
  let x := k/1000
  let a := k/100%10
  let y := k/10%10
  let b := k%10
  x > 2 && (a > 2 || b > 2 || x > 4) &&
  (a ≤ 2 || positive a == positive x) && (b ≤ 2 || positive b == positive y)

def validActive (layout : Nat) (stateC negRight : Bool) (c : Cell) : Bool :=
  let n := c.neg negRight
  let p := c.pos negRight
  let k := c.key
  (-d ≤ n && n ≤ cap && -d ≤ p && p ≤ cap) &&
  (if layout ≥ 330 then c.history.length == 9 && c.history.all (fun h => n + h ≤ cap)
   else c.history.isEmpty) &&
  (if layout == 0 || (layout == 100 && !identical k) then n+full ≤ cap else true) &&
  (if layout == 100 || layout == 200 then
     let a := k/10
     let b := k%10
     (!paidPair a b || unit ≤ n+p+floorOf a+floorOf b) &&
     (!paidPair a b || (a ≤ 2 && b ≤ 2) || 3*d ≤ n+p) &&
     (layout != 100 || k != 55 || (p ≥ 4*d && (!stateC || (p == 4*d && n == 4*d)))) &&
     (layout != 100 || k != 33 || n == cap) &&
     (layout != 200 || !identical k || stateC == (k ≥ 55) || (n ≥ 4*d && p ≥ 4*d))
   else true) &&
  (layout < 300 || !doubleCovered k || 3*d ≤ n+p) &&
  (layout/10 != 31 || (k != 3343 && k != 4333) || n + full ≤ cap) &&
  (layout/10 != 31 || stateC || (k != 5565 && k != 6555) || (p ≥ 4*d && n+p ≥ 3*d))

def validCell (layout state : Nat) (negRight : Bool) (c : Cell) : Bool :=
  validKey layout (state == 0) c.key &&
  if state == 0 then 4*d ≤ c.left && c.left ≤ cap && c.right == 0 && c.history.isEmpty
  else validActive layout (state == 2) negRight c

def validPanel (layout state : Nat) (negRight : Bool) (cells : List Cell) : Bool :=
  cells.length == supportSize layout && ordered cells &&
  cells.all (validCell layout state negRight) &&
  (cells.map (fun c => multiplicity layout c.key)).sum == assignmentCount layout

/-- The 1/8 adjustment on J_C is already included in the positive base
entry for type 1. Only the negative entry receives the history increment. -/
def weighted (layout state : Nat) (negRight right : Bool) (c : Cell) : Int :=
  let val := if right then c.right else c.left
  let inc : Int := if negRight == right then historyTotal c.history else 0
  let saving := if layout == 100 && state != 0 && c.key == 55 && negRight != right
                then 2*full else 0
  (16*val + inc - saving) * (multiplicity layout c.key : Int)

def weightedSum (layout state : Nat) (negRight right : Bool) (cells : List Cell) : Int :=
  (cells.map (weighted layout state negRight right)).sum

def reserveMass (layout : Nat) (cells : List Cell) : Nat :=
  if layout/10 != 31 then 0 else
  (cells.map (fun c => if c.key == 3343 || c.key == 4333 then multiplicity layout c.key else 0)).sum


structure PanelTotals where
  left : Int
  right : Int
  reserved : Nat
  deriving DecidableEq

def totals (layout state : Nat) (negRight : Bool) (xs : List Cell) : PanelTotals :=
  ⟨weightedSum layout state negRight false xs, weightedSum layout state negRight true xs,
    reserveMass layout xs⟩

/-- Conditional means for two slot orientations and three states. -/
structure Means where
  leftA : Rat
  rightA : Rat
  own : Rat
  diff₀ : Rat
  diff₁ : Rat
  room : Rat

def means (layout : Nat) (a₀ a₁ b₀' b₁' c₀ c₁ : PanelTotals) : Means :=
  let n : Rat := assignmentCount layout
  let scale : Rat := 16 * (unit : Rat) * n
  let avgOwn := ((b₀'.left+b₀'.right+b₁'.left+b₁'.right+
                    c₀.left+c₀.right+c₁.left+c₁.right : Int) : Rat) / (4*scale)
  let spare (x : PanelTotals) (neg : Int) :=
    3/2 - (neg : Rat)/scale - E*(x.reserved : Rat)/n
  ⟨(a₀.left : Rat)/scale, (a₁.left : Rat)/scale, avgOwn,
   ((c₀.left-c₁.left : Int) : Rat)/scale, ((c₁.right-c₀.right : Int) : Rat)/scale,
   min (min (spare b₀' b₀'.left) (spare b₁' b₁'.right))
       (min (spare c₀ c₀.left) (spare c₁ c₁.right))⟩

structure Prices where
  mark : Rat
  pos₀ : Rat
  pos₁ : Rat
  neg₀ : Rat
  neg₁ : Rat
  capacity : Rat

def combined (layout : Nat) (m : Means) : Prices :=
  let kind := layout / 100
  let z := if kind == 0 then q else σ
  let c : Rat := if kind < 3 then 1/16 else 0
  let g : Rat := if kind == 0 then 0 else if kind < 3 then 33/256 else 60/256
  let gate : Rat := if kind == 0 then 1/2 else if kind == 1 then 2112/N else 0
  let capB := if kind == 0 then b₀ else if kind < 3 then b₁ else b₃
  let capD := if kind == 0 then D₀ else if kind < 3 then D₁ else D₃
  let transfer := 20*T*c/3+20*V*(capB+L z)/12
  let room := if kind == 0 then E/2 else if kind == 1 then
    E*(14/16-(2112+1339+448+256+400)/N) else m.room
  let mark := mix (11/20-(m.own+E*gate)/10) (7/12-c/3) (7/12-capB/12)
  let extra := if kind == 1 then E*1339/N else 0
  let debit := if kind == 1 then E*400/N else if layout / 10 == 31 then E/256 else 0
  let higher (a diff : Rat) :=
    mix (23/40-a/20+(diff+E*gate+extra)/40)
      (1/2+(2*c+g)/12) (1/2+(z+capB-capD)/24)
  let lower (diff : Rat) :=
    mix (23/40-(3/2)/20+(diff+E*gate+extra+debit+transfer)/40) (7/12) (7/12)
  ⟨mark, higher m.leftA m.diff₀, higher m.rightA m.diff₁,
    lower m.diff₀, lower m.diff₁, room-transfer⟩

/-- Outward bounds for each layout, including the prices of both slots. -/
def validPrices (p : Prices) (mark pos neg capacity : Nat) : Bool :=
  let b : Rat := (mark : Rat)/10^12
  let lo : Rat := (pos : Rat)/10^12
  let hi : Rat := (neg : Rat)/10^12
  b ≤ p.mark && lo ≤ p.pos₀ && lo ≤ p.pos₁ && p.neg₀ ≤ hi && p.neg₁ ≤ hi &&
  (capacity : Rat)/1000 ≤ p.capacity && 3/10 < p.capacity &&
  target+margin ≤ b && target+margin ≤ lo && hi ≤ target-margin

def rows000a0 : List Cell := [
  ⟨0, 40000000000, 0, []⟩]

theorem check000a0 :
    validPanel 0 0 false rows000a0 = true ∧
    totals 0 0 false rows000a0 = ⟨640000000000, 0, 0⟩ := by decide +kernel

def rows000a1 : List Cell := [
  ⟨0, 40000000000, 0, []⟩]

theorem check000a1 :
    validPanel 0 0 true rows000a1 = true ∧
    totals 0 0 true rows000a1 = ⟨640000000000, 0, 0⟩ := by decide +kernel

def rows000b0 : List Cell := [
  ⟨0, -9999999950, -10000000000, []⟩]

theorem check000b0 :
    validPanel 0 1 false rows000b0 = true ∧
    totals 0 1 false rows000b0 = ⟨(-159999999200), (-160000000000), 0⟩ := by decide +kernel

def rows000b1 : List Cell := [
  ⟨0, -10000000000, -9999999950, []⟩]

theorem check000b1 :
    validPanel 0 1 true rows000b1 = true ∧
    totals 0 1 true rows000b1 = ⟨(-160000000000), (-159999999200), 0⟩ := by decide +kernel

def rows000c0 : List Cell := [
  ⟨0, -9938651269, -10000000000, []⟩]

theorem check000c0 :
    validPanel 0 2 false rows000c0 = true ∧
    totals 0 2 false rows000c0 = ⟨(-159018420304), (-160000000000), 0⟩ := by decide +kernel

def rows000c1 : List Cell := [
  ⟨0, -10000000000, -9938651269, []⟩]

theorem check000c1 :
    validPanel 0 2 true rows000c1 = true ∧
    totals 0 2 true rows000c1 = ⟨(-160000000000), (-159018420304), 0⟩ := by decide +kernel

def rows100a0 : List Cell := [
  ⟨12, 40000000000, 0, []⟩,
  ⟨13, 40000000000, 0, []⟩,
  ⟨14, 40000000000, 0, []⟩,
  ⟨21, 40000000000, 0, []⟩,
  ⟨25, 40000000000, 0, []⟩,
  ⟨26, 40000000000, 0, []⟩,
  ⟨31, 40000000000, 0, []⟩,
  ⟨35, 40000000000, 0, []⟩,
  ⟨36, 40000000000, 0, []⟩,
  ⟨41, 40000000000, 0, []⟩,
  ⟨45, 40000000000, 0, []⟩,
  ⟨46, 40000000000, 0, []⟩,
  ⟨52, 40000000000, 0, []⟩,
  ⟨53, 40000000000, 0, []⟩,
  ⟨54, 40000000000, 0, []⟩,
  ⟨62, 61080094083, 0, []⟩,
  ⟨63, 40000000050, 0, []⟩,
  ⟨64, 40000000050, 0, []⟩]

theorem check100a0 :
    validPanel 100 0 false rows100a0 = true ∧
    totals 100 0 false rows100a0 = ⟨21154563012256, 0, 0⟩ := by decide +kernel

def rows100a1 : List Cell := [
  ⟨12, 40000000000, 0, []⟩,
  ⟨13, 40000000000, 0, []⟩,
  ⟨14, 40000000000, 0, []⟩,
  ⟨21, 40000000000, 0, []⟩,
  ⟨25, 40000000000, 0, []⟩,
  ⟨26, 61089099361, 0, []⟩,
  ⟨31, 40000000000, 0, []⟩,
  ⟨35, 40000000000, 0, []⟩,
  ⟨36, 40000000050, 0, []⟩,
  ⟨41, 40000000000, 0, []⟩,
  ⟨45, 40000000000, 0, []⟩,
  ⟨46, 40000000050, 0, []⟩,
  ⟨52, 40000000000, 0, []⟩,
  ⟨53, 40000000000, 0, []⟩,
  ⟨54, 40000000000, 0, []⟩,
  ⟨62, 40000000000, 0, []⟩,
  ⟨63, 40000000000, 0, []⟩,
  ⟨64, 40000000000, 0, []⟩]

theorem check100a1 :
    validPanel 100 0 true rows100a1 = true ∧
    totals 100 0 true rows100a1 = ⟨21154851181152, 0, 0⟩ := by decide +kernel

def rows100b0 : List Cell := [
  ⟨11, -9999999950, -10000000000, []⟩,
  ⟨15, -9999999950, -10000000000, []⟩,
  ⟨16, 40000000000, -10000000000, []⟩,
  ⟨22, -9999999950, -10000000000, []⟩,
  ⟨23, -9999999950, -10000000000, []⟩,
  ⟨24, -9999999950, -9999999950, []⟩,
  ⟨32, -9999999950, -10000000000, []⟩,
  ⟨33, 90000000000, -10000000000, []⟩,
  ⟨34, -9999999950, -9999999950, []⟩,
  ⟨42, -9999999950, -10000000000, []⟩,
  ⟨43, -9999999950, -10000000000, []⟩,
  ⟨44, 15000000050, 65000000050, []⟩,
  ⟨51, -9999999950, -10000000000, []⟩,
  ⟨55, 40000000050, 40000000000, []⟩,
  ⟨56, -9999999950, -10000000000, []⟩,
  ⟨61, 40000000000, -10000000000, []⟩,
  ⟨65, -9999999950, -10000000000, []⟩,
  ⟨66, 40000000050, 39999999950, []⟩]

theorem check100b0 :
    validPanel 100 1 false rows100b0 = true ∧
    totals 100 1 false rows100b0 = ⟨1680000021600, (-2419999997600), 0⟩ := by decide +kernel

def rows100b1 : List Cell := [
  ⟨11, -10000000000, -9999999950, []⟩,
  ⟨15, -10000000000, -9999999950, []⟩,
  ⟨16, -9999999950, 40000000000, []⟩,
  ⟨22, -10000000000, -9999999950, []⟩,
  ⟨23, -10000000000, -9999999950, []⟩,
  ⟨24, -10000000000, -9999999950, []⟩,
  ⟨32, -10000000000, -9999999950, []⟩,
  ⟨33, -10000000000, 90000000000, []⟩,
  ⟨34, -10000000000, -9999999950, []⟩,
  ⟨42, -9999999950, -9999999950, []⟩,
  ⟨43, -9999999950, -9999999950, []⟩,
  ⟨44, 65000000050, 15000000000, []⟩,
  ⟨51, -10000000000, -9999999950, []⟩,
  ⟨55, 40000000050, 40000000050, []⟩,
  ⟨56, -10000000000, -9999999950, []⟩,
  ⟨61, -9999999950, 40000000000, []⟩,
  ⟨65, -10000000000, -9999999950, []⟩,
  ⟨66, -9999999950, 90000000000, []⟩]

theorem check100b1 :
    validPanel 100 1 true rows100b1 = true ∧
    totals 100 1 true rows100b1 = ⟨(-3219999992000), 2480000020000, 0⟩ := by decide +kernel

def rows100c0 : List Cell := [
  ⟨11, -9999999950, -9999999950, []⟩,
  ⟨15, -9999999950, -10000000000, []⟩,
  ⟨16, 40000000000, -9999999950, []⟩,
  ⟨22, -9999999950, -10000000000, []⟩,
  ⟨23, -9999999950, -10000000000, []⟩,
  ⟨24, -9999999950, -10000000000, []⟩,
  ⟨32, -9999999950, -10000000000, []⟩,
  ⟨33, 90000000000, -10000000000, []⟩,
  ⟨34, -9999999950, -10000000000, []⟩,
  ⟨42, -9999999950, -10000000000, []⟩,
  ⟨43, -9999999950, -10000000000, []⟩,
  ⟨44, 90000000000, -10000000000, []⟩,
  ⟨51, -9999999950, -10000000000, []⟩,
  ⟨55, 40000000000, 40000000000, []⟩,
  ⟨56, -9999999950, -9999999950, []⟩,
  ⟨61, 40000000000, -9999999950, []⟩,
  ⟨65, -9999999950, -10000000000, []⟩,
  ⟨66, 90000000000, -9999999950, []⟩]

theorem check100c0 :
    validPanel 100 2 false rows100c0 = true ∧
    totals 100 2 false rows100c0 = ⟨3680000019200, (-4419999992000), 0⟩ := by decide +kernel

def rows100c1 : List Cell := [
  ⟨11, -9999999950, -9999999950, []⟩,
  ⟨15, -10000000000, -9981989395, []⟩,
  ⟨16, -9999999950, 40000000000, []⟩,
  ⟨22, -10000000000, -9999999950, []⟩,
  ⟨23, -10000000000, -9999999950, []⟩,
  ⟨24, -10000000000, -9999999950, []⟩,
  ⟨32, -10000000000, -9999999950, []⟩,
  ⟨33, -10000000000, 90000000000, []⟩,
  ⟨34, -10000000000, -9999999950, []⟩,
  ⟨42, -10000000000, -9999999950, []⟩,
  ⟨43, -10000000000, -9999999950, []⟩,
  ⟨44, -9999999950, 90000000000, []⟩,
  ⟨51, -10000000000, -9999999950, []⟩,
  ⟨55, 40000000000, 40000000000, []⟩,
  ⟨56, -10000000000, -9999999950, []⟩,
  ⟨61, -9999999950, 40000000000, []⟩,
  ⟨65, -9999999950, -9999999950, []⟩,
  ⟨66, -9999999950, 90000000000, []⟩]

theorem check100c1 :
    validPanel 100 2 true rows100c1 = true ∧
    totals 100 2 true rows100c1 = ⟨(-4419999991200), 3680576356960, 0⟩ := by decide +kernel

def rows200a0 : List Cell := [
  ⟨12, 40000000000, 0, []⟩,
  ⟨13, 40000000000, 0, []⟩,
  ⟨14, 40000000000, 0, []⟩,
  ⟨21, 40000000000, 0, []⟩,
  ⟨25, 40000000000, 0, []⟩,
  ⟨26, 40000000050, 0, []⟩,
  ⟨31, 40000000000, 0, []⟩,
  ⟨35, 40000000000, 0, []⟩,
  ⟨36, 40000000050, 0, []⟩,
  ⟨41, 40000000000, 0, []⟩,
  ⟨45, 40000000000, 0, []⟩,
  ⟨46, 40000000050, 0, []⟩,
  ⟨52, 40000000000, 0, []⟩,
  ⟨53, 40000000000, 0, []⟩,
  ⟨54, 40000000000, 0, []⟩,
  ⟨62, 40000000050, 0, []⟩,
  ⟨63, 40000000050, 0, []⟩,
  ⟨64, 40000000050, 0, []⟩]

theorem check200a0 :
    validPanel 200 0 false rows200a0 = true ∧
    totals 200 0 false rows200a0 = ⟨20480000006400, 0, 0⟩ := by decide +kernel

def rows200a1 : List Cell := [
  ⟨12, 40000000000, 0, []⟩,
  ⟨13, 40000000000, 0, []⟩,
  ⟨14, 40000000000, 0, []⟩,
  ⟨21, 40000000000, 0, []⟩,
  ⟨25, 40000000000, 0, []⟩,
  ⟨26, 40000000050, 0, []⟩,
  ⟨31, 40000000000, 0, []⟩,
  ⟨35, 40000000000, 0, []⟩,
  ⟨36, 40000000050, 0, []⟩,
  ⟨41, 40000000000, 0, []⟩,
  ⟨45, 40000000000, 0, []⟩,
  ⟨46, 40000000050, 0, []⟩,
  ⟨52, 40000000000, 0, []⟩,
  ⟨53, 40000000000, 0, []⟩,
  ⟨54, 40000000000, 0, []⟩,
  ⟨62, 40000000050, 0, []⟩,
  ⟨63, 40000000050, 0, []⟩,
  ⟨64, 40000000050, 0, []⟩]

theorem check200a1 :
    validPanel 200 0 true rows200a1 = true ∧
    totals 200 0 true rows200a1 = ⟨20480000006400, 0, 0⟩ := by decide +kernel

def rows200b0 : List Cell := [
  ⟨11, -9999999950, -10000000000, []⟩,
  ⟨15, -9999999950, -10000000000, []⟩,
  ⟨16, 35833333383, -5833333383, []⟩,
  ⟨22, -9999999950, -10000000000, []⟩,
  ⟨23, -9999999950, -10000000000, []⟩,
  ⟨24, -9999999950, -9999999950, []⟩,
  ⟨32, -9999999950, -10000000000, []⟩,
  ⟨33, 90000000000, -10000000000, []⟩,
  ⟨34, -9999999950, -9999999950, []⟩,
  ⟨42, -9999999950, -9999999950, []⟩,
  ⟨43, -9999999950, -9999999950, []⟩,
  ⟨44, 15000000050, 65000000050, []⟩,
  ⟨51, -9999999950, -10000000000, []⟩,
  ⟨55, 40000000050, 40000000000, []⟩,
  ⟨56, -9999999950, -10000000000, []⟩,
  ⟨61, 35833333383, -5833333383, []⟩,
  ⟨65, -9999999950, -10000000000, []⟩,
  ⟨66, 40000000050, 40000000000, []⟩]

theorem check200b0 :
    validPanel 200 1 false rows200b0 = true ∧
    totals 200 1 false rows200b0 = ⟨1413333358112, (-2053333330912), 0⟩ := by decide +kernel

def rows200b1 : List Cell := [
  ⟨11, -10000000000, -9999999950, []⟩,
  ⟨15, -10000000000, -9999999950, []⟩,
  ⟨16, -5833333283, 35833333383, []⟩,
  ⟨22, -10000000000, -9999999950, []⟩,
  ⟨23, -10000000000, -9999999950, []⟩,
  ⟨24, -9999999950, -9999999950, []⟩,
  ⟨32, -10000000000, -9999999950, []⟩,
  ⟨33, -9999999950, 90000000000, []⟩,
  ⟨34, -9999999950, -9999999950, []⟩,
  ⟨42, -9999999950, -9999999950, []⟩,
  ⟨43, -9999999950, -9999999950, []⟩,
  ⟨44, 65000000050, 15000000050, []⟩,
  ⟨51, -10000000000, -9999999950, []⟩,
  ⟨55, 40000000050, 40000000000, []⟩,
  ⟨56, -10000000000, -9999999950, []⟩,
  ⟨61, -5833333283, 35833333383, []⟩,
  ⟨65, -10000000000, -9999999950, []⟩,
  ⟨66, 40000000050, 40000000050, []⟩]

theorem check200b1 :
    validPanel 200 1 true rows200b1 = true ∧
    totals 200 1 true rows200b1 = ⟨(-2053333322112), 1413333357312, 0⟩ := by decide +kernel

def rows200c0 : List Cell := [
  ⟨11, -9999999950, -9999999950, []⟩,
  ⟨15, 40000000050, -9999999950, []⟩,
  ⟨16, 40000000050, -9999999950, []⟩,
  ⟨22, 15004502689, -10000000000, []⟩,
  ⟨23, -9999999950, -10000000000, []⟩,
  ⟨24, -9999999950, -10000000000, []⟩,
  ⟨32, -9999999950, -10000000000, []⟩,
  ⟨33, 40000000050, 40000000000, []⟩,
  ⟨34, -9999999950, -10000000000, []⟩,
  ⟨42, -9999999950, -10000000000, []⟩,
  ⟨43, -9999999950, -10000000000, []⟩,
  ⟨44, 40000000050, 40000000000, []⟩,
  ⟨51, 40000000050, -9999999950, []⟩,
  ⟨55, 90000000000, -10000000000, []⟩,
  ⟨56, 40000000050, -9999999950, []⟩,
  ⟨61, 39990994772, -9990994672, []⟩,
  ⟨65, 40000000050, -9999999950, []⟩,
  ⟨66, 69479676636, 10520323464, []⟩]

theorem check200c0 :
    validPanel 200 2 false rows200c0 = true ∧
    totals 200 2 false rows200c0 = ⟨8951674850176, (-3191386644480), 0⟩ := by decide +kernel

def rows200c1 : List Cell := [
  ⟨11, -9999999950, 15000000050, []⟩,
  ⟨15, -9999999950, 40000000050, []⟩,
  ⟨16, -9999999950, 40000000050, []⟩,
  ⟨22, -10000000000, 15004502689, []⟩,
  ⟨23, -10000000000, -9999999950, []⟩,
  ⟨24, -10000000000, -9999999950, []⟩,
  ⟨32, -10000000000, -9999999950, []⟩,
  ⟨33, 40000000050, 40000000050, []⟩,
  ⟨34, -10000000000, -9999999950, []⟩,
  ⟨42, -10000000000, -9999999950, []⟩,
  ⟨43, -10000000000, -9999999950, []⟩,
  ⟨44, 40000000050, 40000000050, []⟩,
  ⟨51, -9999999950, 40000000050, []⟩,
  ⟨55, -9999999950, 90000000000, []⟩,
  ⟨56, -9999999950, -9999999950, []⟩,
  ⟨61, -9990994672, 39990994772, []⟩,
  ⟨65, -9999999950, -9999999950, []⟩,
  ⟨66, 10520323464, 69479676536, []⟩]

theorem check200c1 :
    validPanel 200 2 true rows200c1 = true ∧
    totals 200 2 true rows200c1 = ⟨(-3191386642080), 8951674848576, 0⟩ := by decide +kernel

def rows310a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000000, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000000, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check310a0 :
    validPanel 310 0 false rows310a0 = true ∧
    totals 310 0 false rows310a0 = ⟨83363732313600, 0, 0⟩ := by decide +kernel

def rows310a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check310a1 :
    validPanel 310 0 true rows310a1 = true ∧
    totals 310 0 true rows310a1 = ⟨83363732311744, 0, 0⟩ := by decide +kernel

def rows310b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 18919906017, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 18910900739, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 15000000050, 65000000050, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, 24863253820, -10000000000, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, 24863253820, -10000000000, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 15000000050, 65000000050, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 40000000050, 40000000050, []⟩,
  ⟨5565, -9999999950, 40000000050, []⟩,
  ⟨5566, 90000000000, -9999999950, []⟩,
  ⟨5661, 10000000050, 20000000050, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 40000000050, 40000000050, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, -9999999950, 89981989495, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, -9999999950, 90000000000, []⟩,
  ⟨6655, 40000000050, 40000000050, []⟩,
  ⟨6656, 40000000050, 40000000050, []⟩]

theorem check310b0 :
    validPanel 310 1 false rows310b0 = true ∧
    totals 310 1 false rows310b0 = ⟨11376795843424, 6079423761440, 2⟩ := by decide +kernel

def rows310b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 18919906017, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 18910900739, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 65000000050, 15000000050, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, 40000000000, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, 40000000000, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 40000000050, 40000000050, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -9999999950, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, -2160188017, 32160188117, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 40000000050, 40000000050, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, 89981989495, -9999999950, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 40000000050, 40000000050, []⟩,
  ⟨6655, 40000000050, 40000000050, []⟩,
  ⟨6656, 40000000050, 40000000050, []⟩]

theorem check310b1 :
    validPanel 310 1 true rows310b1 = true ∧
    totals 310 1 true rows310b1 = ⟨5370297743296, 12570297741728, 2⟩ := by decide +kernel

def rows310c0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 18919906017, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 18910900739, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, 40000000050, -9999999950, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 90000000000, -9999999950, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, 90000000000, -9999999950, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 90000000000, -9999999950, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -9999999950, []⟩,
  ⟨5566, 90000000000, -9999999950, []⟩,
  ⟨5661, 40000000050, -9999999950, []⟩,
  ⟨5665, 40000000050, -9999999950, []⟩,
  ⟨5666, 90000000000, -9999999950, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, 90000000000, -9999999950, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -9999999950, []⟩,
  ⟨6556, 24827232710, -9999999950, []⟩,
  ⟨6651, 90000000000, -9999999950, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 90000000000, -9999999950, []⟩]

theorem check310c0 :
    validPanel 310 2 false rows310c0 = true ∧
    totals 310 2 false rows310c0 = ⟨38178407433344, (-20479999897600), 2⟩ := by decide +kernel

def rows310c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 18919906017, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 18910900739, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, -9999999950, 90000000000, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, -9999999950, 90000000000, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, -9999999950, 90000000000, []⟩,
  ⟨4433, -9999999950, 90000000000, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, -9999999950, 90000000000, []⟩,
  ⟨5561, -9999999950, 90000000000, []⟩,
  ⟨5565, -9999999950, 40000000050, []⟩,
  ⟨5566, -9999999950, 90000000000, []⟩,
  ⟨5661, -9999999950, 40000000050, []⟩,
  ⟨5665, -9999999950, 24827232710, []⟩,
  ⟨5666, -9999999950, 90000000000, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 90000000000, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, 40000000050, []⟩,
  ⟨6651, -9999999950, 90000000000, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, -9999999950, 90000000000, []⟩]

theorem check310c1 :
    validPanel 310 2 true rows310c1 = true ∧
    totals 310 2 true rows310c1 = ⟨(-20479999897600), 38178407433344, 2⟩ := by decide +kernel

def rows311a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check311a0 :
    validPanel 311 0 false rows311a0 = true ∧
    totals 311 0 false rows311a0 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows311a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check311a1 :
    validPanel 311 0 true rows311a1 = true ∧
    totals 311 0 true rows311a1 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows311b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 18919906017, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 34779462279, -4779462179, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 18910900739, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 15000000050, 65000000050, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, 24863253820, -9999999950, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, 40000000000, -10000000000, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 15000000050, 65000000050, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 40000000050, 40000000050, []⟩,
  ⟨5561, 40000000050, 40000000050, []⟩,
  ⟨5565, -9999999950, 40000000050, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, 34779462279, -4779462179, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 40000000050, 40000000050, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 89981989495, []⟩,
  ⟨6156, 34779462279, -4779462179, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, -9999999950, 90000000000, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 90000000000, -9999999950, []⟩]

theorem check311b0 :
    validPanel 311 1 false rows311b0 = true ∧
    totals 311 1 false rows311b0 = ⟨9677812157088, 8020595388256, 2⟩ := by decide +kernel

def rows311b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 18919906017, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 18910900739, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 65000000050, 15000000050, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -10000000000, 40000000000, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, 24863253820, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 65000000050, 15000000050, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 47839811983, 32160188117, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -9999999950, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, 40000000050, -9999999950, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, -9999999950, 90000000000, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, 39981989495, 40000000050, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 90000000000, -9999999950, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, 40000000050, 40000000050, []⟩]

theorem check311b1 :
    validPanel 311 1 true rows311b1 = true ∧
    totals 311 1 true rows311b1 = ⟨7770297742496, 9928109801248, 2⟩ := by decide +kernel

def rows311c0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 18919906017, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 18910900739, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, 40000000050, -9999999950, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 90000000000, -9999999950, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, 90000000000, -9999999950, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 90000000000, -9999999950, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -9999999950, []⟩,
  ⟨5566, 90000000000, -9999999950, []⟩,
  ⟨5661, 40000000050, -9999999950, []⟩,
  ⟨5665, 40000000050, -9999999950, []⟩,
  ⟨5666, 90000000000, -9999999950, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, 90000000000, -9999999950, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -9999999950, []⟩,
  ⟨6556, 24827232710, -10000000000, []⟩,
  ⟨6651, 90000000000, -9999999950, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 90000000000, -9999999950, []⟩]

theorem check311c0 :
    validPanel 311 2 false rows311c0 = true ∧
    totals 311 2 false rows311c0 = ⟨38178407433344, (-20479999898400), 2⟩ := by decide +kernel

def rows311c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 18919906017, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 18910900739, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, -9999999950, 90000000000, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, -9999999950, 90000000000, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, -9999999950, 90000000000, []⟩,
  ⟨4433, -9999999950, 90000000000, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, -9999999950, 90000000000, []⟩,
  ⟨5561, -9999999950, 90000000000, []⟩,
  ⟨5565, -9999999950, 40000000050, []⟩,
  ⟨5566, -9999999950, 90000000000, []⟩,
  ⟨5661, -9999999950, 40000000050, []⟩,
  ⟨5665, -10000000000, 40000000050, []⟩,
  ⟨5666, -9999999950, 90000000000, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 90000000000, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, 24827232710, []⟩,
  ⟨6651, -9999999950, 90000000000, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, -9999999950, 90000000000, []⟩]

theorem check311c1 :
    validPanel 311 2 true rows311c1 = true ∧
    totals 311 2 true rows311c1 = ⟨(-20479999898400), 38178407433344, 2⟩ := by decide +kernel

def rows320a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000000, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000000, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check320a0 :
    validPanel 320 0 false rows320a0 = true ∧
    totals 320 0 false rows320a0 = ⟨83363732313600, 0, 0⟩ := by decide +kernel

def rows320a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check320a1 :
    validPanel 320 0 true rows320a1 = true ∧
    totals 320 0 true rows320a1 = ⟨83363732311744, 0, 0⟩ := by decide +kernel

def rows320b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 40000000050, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 40000000050, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, 40000000049, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 15000000050, 65000000050, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, 24863253820, -10000000000, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, 24863253820, -10000000000, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 15000000050, 65000000050, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 40000000050, -9999999950, []⟩,
  ⟨5565, -9999999950, -9999999950, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, 39990994772, -9999999950, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 40000000050, 19479676636, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 40000000050, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 40000000050, 39990994772, []⟩,
  ⟨6655, 40000000050, 40000000050, []⟩,
  ⟨6656, 40000000050, 19479676636, []⟩]

theorem check320b0 :
    validPanel 320 1 false rows320b0 = true ∧
    totals 320 1 false rows320b0 = ⟨14235336049312, 2063061582656, 0⟩ := by decide +kernel

def rows320b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -3749999950, 33750000050, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, 2500000050, 27500000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -3749999950, 33750000050, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 65000000050, 15000000050, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, 40000000050, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, 40000000050, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, -9999999950, 90000000000, []⟩,
  ⟨5561, -9999999950, 40000000050, []⟩,
  ⟨5565, -9999999950, -9999999950, []⟩,
  ⟨5566, -9999999950, 90000000000, []⟩,
  ⟨5661, -9999999950, 39990994772, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, -9999999950, 69479676636, []⟩,
  ⟨6151, -3749999950, 33750000050, []⟩,
  ⟨6155, 40000000050, -9999999950, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 89990994772, -9999999950, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, 19479676636, 40000000050, []⟩]

theorem check320b1 :
    validPanel 320 1 true rows320b1 = true ∧
    totals 320 1 true rows320b1 = ⟨(-5608613242720), 20791386752480, 0⟩ := by decide +kernel

def rows320c0 : List Cell := [
  ⟨1122, 3645498899, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 40000000050, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 40000000050, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, 40000000050, -9999999950, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 90000000000, -9999999950, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, 90000000000, -9999999950, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 90000000000, -9999999950, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -10000000000, []⟩,
  ⟨5566, 90000000000, -9999999950, []⟩,
  ⟨5661, 39990994772, -9999999950, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 69479676636, -9999999950, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, 90000000000, -9999999950, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -10000000000, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 89990994772, -9999999950, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 69479676636, -9999999950, []⟩]

theorem check320c0 :
    validPanel 320 2 false rows320c0 = true ∧
    totals 320 2 false rows320c0 = ⟨40609397253632, (-20479999899200), 0⟩ := by decide +kernel

def rows320c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 40000000050, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 40000000050, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -10000000000, 15009005328, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 36395441717, 43604558383, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, -9999999950, 90000000000, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, -9999999950, 90000000000, []⟩,
  ⟨4433, -9999999950, 90000000000, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, -9999999950, 90000000000, []⟩,
  ⟨5561, -9999999950, 90000000000, []⟩,
  ⟨5565, -9999999950, 40000000050, []⟩,
  ⟨5566, -9999999950, 90000000000, []⟩,
  ⟨5661, -9999999950, 39990994772, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, -9999999950, 69479676636, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 90000000000, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, -9999999950, 89990994772, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, -9999999950, 69479676636, []⟩]

theorem check320c1 :
    validPanel 320 2 true rows320c1 = true ∧
    totals 320 2 true rows320c1 = ⟨(-18995345765856), 38178407438112, 0⟩ := by decide +kernel

def rows321a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check321a0 :
    validPanel 321 0 false rows321a0 = true ∧
    totals 321 0 false rows321a0 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows321a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check321a1 :
    validPanel 321 0 true rows321a1 = true ∧
    totals 321 0 true rows321a1 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows321b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 40000000050, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 40000000050, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 15000000050, 65000000050, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, 24863253820, -9999999950, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, 40000000050, -10000000000, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, -9999999950, 90000000000, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, -9999999950, 90000000000, []⟩,
  ⟨5561, 15000000050, 15000000050, []⟩,
  ⟨5565, -9999999950, -9999999950, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, 39990994772, -9999999950, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 40000000050, 19479676636, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 40000000050, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 40000000050, 39990994772, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, 40000000050, 19479676636, []⟩]

theorem check321b0 :
    validPanel 321 1 false rows321b0 = true ∧
    totals 321 1 false rows321b0 = ⟨12077523990624, 2863061579456, 0⟩ := by decide +kernel

def rows321b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 40000000050, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 40000000050, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 65000000050, 15000000050, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -10000000000, 40000000050, []⟩,
  ⟨3344, 40000000050, 40000000050, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, 24863253820, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 65000000050, 15000000050, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 2500000050, 27500000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 40000000050, 40000000050, []⟩,
  ⟨5561, 15000000050, 15000000050, []⟩,
  ⟨5565, -9999999950, -9999999950, []⟩,
  ⟨5566, 40000000050, 40000000050, []⟩,
  ⟨5661, -9999999950, 39990994772, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 19479676636, 40000000050, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 40000000050, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, -9999999950, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 39990994772, 40000000050, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 19479676636, 40000000050, []⟩]

theorem check321b1 :
    validPanel 321 1 true rows321b1 = true ∧
    totals 321 1 true rows321b1 = ⟨(-1936938417344), 16877523990624, 0⟩ := by decide +kernel

def rows321c0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, 40000000050, -9999999950, []⟩,
  ⟨1623, 40000000050, -9999999950, []⟩,
  ⟨1624, 40000000050, -9999999950, []⟩,
  ⟨2211, -51124866, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, 40000000050, -9999999950, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, 40000000050, -9999999950, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, 40000000050, -9999999950, []⟩,
  ⟨3242, -9999999950, -9999999950, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, 90000000000, -9999999950, []⟩,
  ⟨3342, 90000000000, -9999999950, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, 90000000000, -9999999950, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, 40000000050, -10000000000, []⟩,
  ⟨3444, 15000000050, -9999999950, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, 90000000000, -9999999950, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, 90000000000, -9999999950, []⟩,
  ⟨4433, 90000000000, -9999999950, []⟩,
  ⟨4434, 15000000050, -9999999950, []⟩,
  ⟨5161, 40000000050, -9999999950, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 90000000000, -9999999950, []⟩,
  ⟨5561, 90000000000, -9999999950, []⟩,
  ⟨5565, 40000000050, -9999999950, []⟩,
  ⟨5566, 90000000000, -9999999950, []⟩,
  ⟨5661, 39990994772, -9999999950, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, 69479676636, -9999999950, []⟩,
  ⟨6151, 40000000050, -9999999950, []⟩,
  ⟨6155, 90000000000, -9999999950, []⟩,
  ⟨6156, 40000000050, -9999999950, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, 40000000050, -10000000000, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, 89990994772, -9999999950, []⟩,
  ⟨6655, 90000000000, -9999999950, []⟩,
  ⟨6656, 69479676636, -9999999950, []⟩]

theorem check321c0 :
    validPanel 321 2 false rows321c0 = true ∧
    totals 321 2 false rows321c0 = ⟨40936229411712, (-20479999899200), 0⟩ := by decide +kernel

def rows321c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, []⟩,
  ⟨1123, -9999999950, -9999999950, []⟩,
  ⟨1124, -9999999950, -9999999950, []⟩,
  ⟨1522, -9999999950, -9999999950, []⟩,
  ⟨1523, -9999999950, -9999999950, []⟩,
  ⟨1524, -9999999950, -9999999950, []⟩,
  ⟨1622, -9999999950, 40000000050, []⟩,
  ⟨1623, -9999999950, 40000000050, []⟩,
  ⟨1624, -9999999950, 40000000050, []⟩,
  ⟨2211, -9999999950, -9999999950, []⟩,
  ⟨2215, -9999999950, -9999999950, []⟩,
  ⟨2216, -9999999950, 40000000050, []⟩,
  ⟨2311, -9999999950, -9999999950, []⟩,
  ⟨2315, -9999999950, -9999999950, []⟩,
  ⟨2316, -9999999950, 40000000050, []⟩,
  ⟨2411, -9999999950, -9999999950, []⟩,
  ⟨2415, -9999999950, -9999999950, []⟩,
  ⟨2416, -9999999950, 40000000050, []⟩,
  ⟨3242, -10000000000, 22397750218, []⟩,
  ⟨3243, -9999999950, -9999999950, []⟩,
  ⟨3244, -9999999950, 90000000000, []⟩,
  ⟨3342, -9999999950, 90000000000, []⟩,
  ⟨3343, -9999999950, -9999999950, []⟩,
  ⟨3344, -9999999950, 90000000000, []⟩,
  ⟨3442, -9999999950, -9999999950, []⟩,
  ⟨3443, -9999999950, -9999999950, []⟩,
  ⟨3444, -9999999950, 15000000050, []⟩,
  ⟨4232, -9999999950, -9999999950, []⟩,
  ⟨4233, -9999999950, 90000000000, []⟩,
  ⟨4234, -9999999950, -9999999950, []⟩,
  ⟨4332, -9999999950, -9999999950, []⟩,
  ⟨4333, -9999999950, -9999999950, []⟩,
  ⟨4334, -9999999950, -9999999950, []⟩,
  ⟨4432, -9999999950, 90000000000, []⟩,
  ⟨4433, 40000000050, 40000000050, []⟩,
  ⟨4434, -9999999950, 15000000050, []⟩,
  ⟨5161, -9999999950, 40000000050, []⟩,
  ⟨5165, -9999999950, -9999999950, []⟩,
  ⟨5166, 51181936775, 28818063325, []⟩,
  ⟨5561, -9999999950, 90000000000, []⟩,
  ⟨5565, -10000000000, 40000000050, []⟩,
  ⟨5566, -9999999950, 90000000000, []⟩,
  ⟨5661, -9999999950, 39990994772, []⟩,
  ⟨5665, -9999999950, -9999999950, []⟩,
  ⟨5666, -9999999950, 69479676636, []⟩,
  ⟨6151, -9999999950, 40000000050, []⟩,
  ⟨6155, -9999999950, 90000000000, []⟩,
  ⟨6156, -9999999950, 40000000050, []⟩,
  ⟨6551, -9999999950, -9999999950, []⟩,
  ⟨6555, -9999999950, 40000000050, []⟩,
  ⟨6556, -9999999950, -9999999950, []⟩,
  ⟨6651, -9999999950, 89990994772, []⟩,
  ⟨6655, -9999999950, 90000000000, []⟩,
  ⟨6656, -9999999950, 69479676636, []⟩]

theorem check321c1 :
    validPanel 321 2 true rows321c1 = true ∧
    totals 321 2 true rows321c1 = ⟨(-17722177926400), 38178407438912, 0⟩ := by decide +kernel

def rows330a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000000, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000000, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check330a0 :
    validPanel 330 0 false rows330a0 = true ∧
    totals 330 0 false rows330a0 = ⟨83363732313600, 0, 0⟩ := by decide +kernel

def rows330a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check330a1 :
    validPanel 330 0 true rows330a1 = true ∧
    totals 330 0 true rows330a1 = ⟨83363732311744, 0, 0⟩ := by decide +kernel

def rows330b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, 19534894862, 4825525988, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, 34360420801, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, -9999999950, 65000000050, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 50]⟩,
  ⟨3342, 64999999950, -9999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 24999999950]⟩,
  ⟨3343, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000049, 50000000049, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, 39999999950, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 15000000050, 65000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4433, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4434, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, -930210325, 80930210425, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5561, 40000000050, -9999999950, [50, 50, 50, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨5565, -10000000000, -9999999950, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5661, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6151, 19534894862, 10465105238, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, -9999999950, 90000000000, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6156, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -10000000000, -9999999950, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, -930210325, 80930210425, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6655, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6656, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩]

theorem check330b0 :
    validPanel 330 1 false rows330b0 = true ∧
    totals 330 1 false rows330b0 = ⟨8500273686357, 9198133956864, 0⟩ := by decide +kernel

def rows330b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, 1411909479, 22948511371, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, -9999999950, 34360420801, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, 65000000050, -9999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 0, 0, 0]⟩,
  ⟨3342, -9999999950, 64999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 24999999950]⟩,
  ⟨3343, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, -9999999950, 39999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 74102977407, 5897022693, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4433, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4434, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, 74102977407, 5897022693, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5561, 40000000050, -9999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -9999999950, -10000000000, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5661, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6151, 7051488729, 22948511371, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6156, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -9999999950, -10000000000, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, 74102977407, 5897022693, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6655, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6656, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩]

theorem check330b1 :
    validPanel 330 1 true rows330b1 = true ∧
    totals 330 1 true rows330b1 = ⟨5415543407584, 12282864237640, 0⟩ := by decide +kernel

def rows330c0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, 34360420800, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, 34360420801, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨3342, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 25000000050, 25000000050, 49999999950]⟩,
  ⟨3343, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨4433, 39999999950, -9999999950, [49999999950, 49999999950, 49999999950, 50000000050, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨4434, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨5561, 39999999950, -9999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -10000000000, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5661, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6151, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6156, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -10000000000, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6655, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6656, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]

theorem check330c0 :
    validPanel 330 2 false rows330c0 = true ∧
    totals 330 2 false rows330c0 = ⟨38178407515424, (-20479999897600), 0⟩ := by decide +kernel

def rows330c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, -9999999950, 34360420800, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, -9999999950, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, -9999999950, 34360420801, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, -9999999950, 37558317048, [2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨3342, -9999999950, 65000000050, [24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 50, 50, 24999999950]⟩,
  ⟨3343, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4433, -9999999950, 39999999950, [49999999950, 49999999950, 49999999950, 50000000050, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨4434, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5561, -9999999950, 39999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -9999999950, -10000000000, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5661, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6151, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, -9999999950, 39999999950, [49999999950, 49999999950, 49999999950, 50000000050, 50000000050, 50000000050, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6156, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -9999999950, -10000000000, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6655, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6656, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]

theorem check330c1 :
    validPanel 330 2 true rows330c1 = true ∧
    totals 330 2 true rows330c1 = ⟨(-20479999897600), 38178407513024, 0⟩ := by decide +kernel

def rows331a0 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 45639579299, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 45639579299, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 45639579299, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 40000000000, 0, []⟩,
  ⟨2613, 40000000000, 0, []⟩,
  ⟨2614, 40000000000, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000050, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000050, 0, []⟩,
  ⟨3641, 40000000000, 0, []⟩,
  ⟨3645, 40000000000, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000050, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000050, 0, []⟩,
  ⟨4631, 40000000000, 0, []⟩,
  ⟨4635, 40000000000, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 40000000000, 0, []⟩,
  ⟨5263, 40000000000, 0, []⟩,
  ⟨5264, 40000000000, 0, []⟩,
  ⟨5362, 40000000000, 0, []⟩,
  ⟨5363, 40000000000, 0, []⟩,
  ⟨5364, 40000000000, 0, []⟩,
  ⟨5462, 40000000000, 0, []⟩,
  ⟨5463, 40000000000, 0, []⟩,
  ⟨5464, 40000000000, 0, []⟩,
  ⟨6252, 45639579300, 0, []⟩,
  ⟨6253, 45639579300, 0, []⟩,
  ⟨6254, 45639579300, 0, []⟩,
  ⟨6352, 40000000050, 0, []⟩,
  ⟨6353, 40000000050, 0, []⟩,
  ⟨6354, 40000000050, 0, []⟩,
  ⟨6452, 40000000050, 0, []⟩,
  ⟨6453, 40000000050, 0, []⟩,
  ⟨6454, 40000000050, 0, []⟩]

theorem check331a0 :
    validPanel 331 0 false rows331a0 = true ∧
    totals 331 0 false rows331a0 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows331a1 : List Cell := [
  ⟨1221, 40000000000, 0, []⟩,
  ⟨1225, 40000000000, 0, []⟩,
  ⟨1226, 40000000000, 0, []⟩,
  ⟨1321, 40000000000, 0, []⟩,
  ⟨1325, 40000000000, 0, []⟩,
  ⟨1326, 40000000000, 0, []⟩,
  ⟨1421, 40000000000, 0, []⟩,
  ⟨1425, 40000000000, 0, []⟩,
  ⟨1426, 40000000000, 0, []⟩,
  ⟨2112, 40000000000, 0, []⟩,
  ⟨2113, 40000000000, 0, []⟩,
  ⟨2114, 40000000000, 0, []⟩,
  ⟨2512, 40000000000, 0, []⟩,
  ⟨2513, 40000000000, 0, []⟩,
  ⟨2514, 40000000000, 0, []⟩,
  ⟨2612, 45639579299, 0, []⟩,
  ⟨2613, 45639579299, 0, []⟩,
  ⟨2614, 45639579299, 0, []⟩,
  ⟨3141, 40000000000, 0, []⟩,
  ⟨3145, 40000000000, 0, []⟩,
  ⟨3146, 40000000000, 0, []⟩,
  ⟨3541, 40000000000, 0, []⟩,
  ⟨3545, 40000000000, 0, []⟩,
  ⟨3546, 40000000000, 0, []⟩,
  ⟨3641, 40000000050, 0, []⟩,
  ⟨3645, 40000000050, 0, []⟩,
  ⟨3646, 40000000050, 0, []⟩,
  ⟨4131, 40000000000, 0, []⟩,
  ⟨4135, 40000000000, 0, []⟩,
  ⟨4136, 40000000000, 0, []⟩,
  ⟨4531, 40000000000, 0, []⟩,
  ⟨4535, 40000000000, 0, []⟩,
  ⟨4536, 40000000000, 0, []⟩,
  ⟨4631, 40000000050, 0, []⟩,
  ⟨4635, 40000000050, 0, []⟩,
  ⟨4636, 40000000050, 0, []⟩,
  ⟨5262, 45639579300, 0, []⟩,
  ⟨5263, 40000000050, 0, []⟩,
  ⟨5264, 40000000050, 0, []⟩,
  ⟨5362, 45639579300, 0, []⟩,
  ⟨5363, 40000000050, 0, []⟩,
  ⟨5364, 40000000050, 0, []⟩,
  ⟨5462, 45639579300, 0, []⟩,
  ⟨5463, 40000000050, 0, []⟩,
  ⟨5464, 40000000050, 0, []⟩,
  ⟨6252, 40000000000, 0, []⟩,
  ⟨6253, 40000000000, 0, []⟩,
  ⟨6254, 40000000000, 0, []⟩,
  ⟨6352, 40000000000, 0, []⟩,
  ⟨6353, 40000000000, 0, []⟩,
  ⟨6354, 40000000000, 0, []⟩,
  ⟨6452, 40000000000, 0, []⟩,
  ⟨6453, 40000000000, 0, []⟩,
  ⟨6454, 40000000000, 0, []⟩]

theorem check331a1 :
    validPanel 331 0 true rows331a1 = true ∧
    totals 331 0 true rows331a1 = ⟨83363732313472, 0, 0⟩ := by decide +kernel

def rows331b0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, -9999999950, 34360420800, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, 27500000050, -3139579199, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, -9999999950, 65000000050, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 50]⟩,
  ⟨3342, 64999999950, -9999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 24999999950]⟩,
  ⟨3343, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, 39999999950, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 15000000050, 65000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4433, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4434, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5561, 40000000050, -9999999950, [50, 50, 50, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨5565, -10000000000, -9999999950, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5661, 15000000050, 15000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6151, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, 15000000050, 65000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6156, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -10000000000, -9999999950, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, -9999999950, 90000000000, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6655, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6656, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩]

theorem check331b0 :
    validPanel 331 1 false rows331b0 = true ∧
    totals 331 1 false rows331b0 = ⟨10100273686360, 7598133956864, 0⟩ := by decide +kernel

def rows331b1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, 3110420800, 21250000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, 3110420801, 21250000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, 27500000050, 2500000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, 65000000050, -9999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 0, 0, 0]⟩,
  ⟨3342, -9999999950, 64999999950, [25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 25000000050, 50, 50, 24999999950]⟩,
  ⟨3343, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, -9999999950, 39999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 65000000050, 15000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4433, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4434, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, 90000000000, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5561, 40000000050, -9999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -9999999950, -10000000000, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5661, 27500000050, 2500000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6151, 8750000050, 21250000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6156, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -9999999950, -10000000000, [50000000050, 50, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6655, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6656, 40000000050, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩]

theorem check331b1 :
    validPanel 331 1 true rows331b1 = true ∧
    totals 331 1 true rows331b1 = ⟨7998133956864, 9700273686760, 0⟩ := by decide +kernel

def rows331c0 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, 34360420800, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, 34360420801, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨3342, 65000000050, -9999999950, [24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 50, 50, 24999999950]⟩,
  ⟨3343, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -10000000000, -9999999950, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4433, 39999999950, -9999999950, [49999999950, 49999999950, 49999999950, 50000000050, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨4434, 15000000050, -9999999950, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5561, 39999999950, -9999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -10000000000, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5661, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6151, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, 39999999950, -9999999950, [49999999950, 49999999950, 49999999950, 50000000050, 50000000050, 50000000050, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6156, 40000000050, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -10000000000, -9999999950, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, 40000000050, -9999999950, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6655, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6656, 90000000000, -9999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]

theorem check331c0 :
    validPanel 331 2 false rows331c0 = true ∧
    totals 331 2 false rows331c0 = ⟨38178407513024, (-20479999897600), 0⟩ := by decide +kernel

def rows331c1 : List Cell := [
  ⟨1122, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1123, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1124, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1522, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1523, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1524, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1622, -9999999950, 34360420800, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1623, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨1624, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2211, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2215, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2216, -9999999950, 34360420801, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2311, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2315, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2316, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2411, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2415, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨2416, -9999999950, 37558317048, [2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052, 2441683052]⟩,
  ⟨3242, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3243, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3244, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨3342, -9999999950, 65000000050, [24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 24999999950, 50, 50, 24999999950]⟩,
  ⟨3343, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 65136746280, 65136746280, 50000000050, 50000000050, 50000000050]⟩,
  ⟨3344, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨3442, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3443, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨3444, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4232, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4233, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 50, 50, 50]⟩,
  ⟨4234, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4332, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4333, -9999999950, -10000000000, [50, 50, 50000000050, 100000000000, 50000000050, 50000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨4334, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨4432, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨4433, -9999999950, 89999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4434, -9999999950, 15000000050, [50, 50, 50, 25000000050, 25000000050, 25000000050, 50000000050, 50000000050, 50000000050]⟩,
  ⟨5161, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5165, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5166, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨5561, -9999999950, 39999999950, [50, 50, 50, 50000000050, 50000000050, 50000000050, 50, 50, 50]⟩,
  ⟨5565, -9999999950, -10000000000, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨5566, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5661, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5665, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨5666, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6151, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6155, -9999999950, 39999999950, [49999999950, 49999999950, 49999999950, 50000000050, 50000000050, 50000000050, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6156, -9999999950, 40000000050, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6551, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6555, -9999999950, -10000000000, [50000000050, 50000000050, 50000000050, 50000000050, 50000000050, 100000000000, 50, 50, 50]⟩,
  ⟨6556, -9999999950, -9999999950, [50, 50, 50, 50, 50, 50, 50, 50, 50]⟩,
  ⟨6651, -9999999950, 40000000050, [49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950, 49999999950]⟩,
  ⟨6655, -9999999950, 89999999950, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6656, -9999999950, 90000000000, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]

theorem check331c1 :
    validPanel 331 2 true rows331c1 = true ∧
    totals 331 2 true rows331c1 = ⟨(-20479999897600), 38178407512824, 0⟩ := by decide +kernel

def prices000 : Prices := combined 0 (means 0
    (totals 0 0 false rows000a0) (totals 0 0 true rows000a1)
    (totals 0 1 false rows000b0) (totals 0 1 true rows000b1)
    (totals 0 2 false rows000c0) (totals 0 2 true rows000c1))

theorem price000 : validPrices prices000 545340671703 545340663526 527176194591 300 = true := by
  unfold prices000
  rw [check000a0.2, check000a1.2, check000b0.2, check000b1.2, check000c0.2, check000c1.2]
  decide +kernel

def prices100 : Prices := combined 100 (means 100
    (totals 100 0 false rows100a0) (totals 100 0 true rows100a1)
    (totals 100 1 false rows100b0) (totals 100 1 true rows100b1)
    (totals 100 2 false rows100c0) (totals 100 2 true rows100c1))

theorem price100 : validPrices prices100 545340667869 545340662596 528238412053 370 = true := by
  unfold prices100
  rw [check100a0.2, check100a1.2, check100b0.2, check100b1.2, check100c0.2, check100c1.2]
  decide +kernel

def prices200 : Prices := combined 200 (means 200
    (totals 200 0 false rows200a0) (totals 200 0 true rows200a1)
    (totals 200 1 false rows200b0) (totals 200 1 true rows200b1)
    (totals 200 2 false rows200c0) (totals 200 2 true rows200c1))

theorem price200 : validPrices prices200 545340667850 545340662592 526949027348 1081 = true := by
  unfold prices200
  rw [check200a0.2, check200a1.2, check200b0.2, check200b1.2, check200c0.2, check200c1.2]
  decide +kernel

def prices310 : Prices := combined 310 (means 310
    (totals 310 0 false rows310a0) (totals 310 0 true rows310a1)
    (totals 310 1 false rows310b0) (totals 310 1 true rows310b1)
    (totals 310 2 false rows310c0) (totals 310 2 true rows310c1))

theorem price310 : validPrices prices310 545340678883 545404634212 526225959627 1170 = true := by
  unfold prices310
  rw [check310a0.2, check310a1.2, check310b0.2, check310b1.2, check310c0.2, check310c1.2]
  decide +kernel

def prices311 : Prices := combined 311 (means 311
    (totals 311 0 false rows311a0) (totals 311 0 true rows311a1)
    (totals 311 1 false rows311b0) (totals 311 1 true rows311b1)
    (totals 311 2 false rows311c0) (totals 311 2 true rows311c1))

theorem price311 : validPrices prices311 545340678884 545404634212 526225959627 1170 = true := by
  unfold prices311
  rw [check311a0.2, check311a1.2, check311b0.2, check311b1.2, check311c0.2, check311c1.2]
  decide +kernel

def prices320 : Prices := combined 320 (means 320
    (totals 320 0 false rows320a0) (totals 320 0 true rows320a1)
    (totals 320 1 false rows320b0) (totals 320 1 true rows320b1)
    (totals 320 2 false rows320c0) (totals 320 2 true rows320c1))

theorem price320 : validPrices prices320 545340678882 545404634213 526315142293 1163 = true := by
  unfold prices320
  rw [check320a0.2, check320a1.2, check320b0.2, check320b1.2, check320c0.2, check320c1.2]
  decide +kernel

def prices321 : Prices := combined 321 (means 321
    (totals 321 0 false rows321a0) (totals 321 0 true rows321a1)
    (totals 321 1 false rows321b0) (totals 321 1 true rows321b1)
    (totals 321 2 false rows321c0) (totals 321 2 true rows321c1))

theorem price321 : validPrices prices321 545340678882 545404634213 526160664487 1161 = true := by
  unfold prices321
  rw [check321a0.2, check321a1.2, check321b0.2, check321b1.2, check321c0.2, check321c1.2]
  decide +kernel

def prices330 : Prices := combined 330 (means 330
    (totals 330 0 false rows330a0) (totals 330 0 true rows330a1)
    (totals 330 1 false rows330b0) (totals 330 1 true rows330b1)
    (totals 330 2 false rows330c0) (totals 330 2 true rows330c1))

theorem price330 : validPrices prices330 545340678825 545404634225 526160664499 1183 = true := by
  unfold prices330
  rw [check330a0.2, check330a1.2, check330b0.2, check330b1.2, check330c0.2, check330c1.2]
  decide +kernel

def prices331 : Prices := combined 331 (means 331
    (totals 331 0 false rows331a0) (totals 331 0 true rows331a1)
    (totals 331 1 false rows331b0) (totals 331 1 true rows331b1)
    (totals 331 2 false rows331c0) (totals 331 2 true rows331c1))

theorem price331 : validPrices prices331 545340678825 545404634225 526160664498 1183 = true := by
  unfold prices331
  rw [check331a0.2, check331a1.2, check331b0.2, check331b1.2, check331c0.2, check331c1.2]
  decide +kernel

end Table
/-! ## Four-slot cuts at a parent and child

The next thresholds are auxiliary integers, in the same units as the witness
entries. The proofs check both sides independently. Each child table sum
dominates its threshold, and each parent entry together with the floor
of the lower companion and that threshold pays a whole unit whenever the
four-slot odd pattern requires it. For parent type 3 each threshold has
nine entries, indexed by the child's two history symbols.
-/

namespace Table
def threshold1 (k : Nat) : List Int :=
  match k with
  | 1122 => [-19999999900]
  | 1123 => [-19999999900]
  | 1124 => [-19999999900]
  | 1522 => [-19999999900]
  | 1523 => [-19999999900]
  | 1524 => [-19999999900]
  | 1622 => [8919906067]
  | 1623 => [30000000100]
  | 1624 => [30000000100]
  | 2211 => [-19999999900]
  | 2215 => [-19999999900]
  | 2216 => [8910900789]
  | 2311 => [-19999999900]
  | 2315 => [-19999999900]
  | 2316 => [30000000100]
  | 2411 => [-19999999900]
  | 2415 => [-19999999900]
  | 2416 => [30000000100]
  | 3242 => [-19999999900]
  | 3243 => [-19999999900]
  | 3244 => [80000000050]
  | 3342 => [80000000050]
  | 3343 => [-19999999900]
  | 3344 => [80000000050]
  | 3442 => [-19999999900]
  | 3443 => [-19999999900]
  | 3444 => [5000000100]
  | 4232 => [-19999999900]
  | 4233 => [80000000050]
  | 4234 => [-19999999900]
  | 4332 => [-19999999900]
  | 4333 => [-19999999900]
  | 4334 => [-19999999900]
  | 4432 => [80000000050]
  | 4433 => [80000000050]
  | 4434 => [5000000100]
  | 5161 => [30000000100]
  | 5165 => [-19999999900]
  | 5166 => [80000000050]
  | 5561 => [80000000050]
  | 5565 => [30000000100]
  | 5566 => [80000000050]
  | 5661 => [30000000100]
  | 5665 => [-19999999900]
  | 5666 => [80000000050]
  | 6151 => [30000000100]
  | 6155 => [79981989545]
  | 6156 => [30000000100]
  | 6551 => [-19999999900]
  | 6555 => [30000000100]
  | 6556 => [-19999999900]
  | 6651 => [80000000050]
  | 6655 => [80000000050]
  | 6656 => [80000000050]
  | _ => []

def threshold2 (k : Nat) : List Int :=
  match k with
  | 1122 => [-19999999900]
  | 1123 => [-19999999900]
  | 1124 => [-19999999900]
  | 1522 => [-19999999900]
  | 1523 => [-19999999900]
  | 1524 => [-19999999900]
  | 1622 => [30000000100]
  | 1623 => [30000000100]
  | 1624 => [30000000100]
  | 2211 => [-19999999900]
  | 2215 => [-19999999900]
  | 2216 => [30000000100]
  | 2311 => [-19999999900]
  | 2315 => [-19999999900]
  | 2316 => [30000000100]
  | 2411 => [-19999999900]
  | 2415 => [-19999999900]
  | 2416 => [30000000100]
  | 3242 => [-19999999900]
  | 3243 => [-19999999900]
  | 3244 => [80000000050]
  | 3342 => [80000000050]
  | 3343 => [-19999999900]
  | 3344 => [80000000050]
  | 3442 => [-19999999900]
  | 3443 => [-19999999900]
  | 3444 => [5000000100]
  | 4232 => [-19999999900]
  | 4233 => [80000000050]
  | 4234 => [-19999999900]
  | 4332 => [-19999999900]
  | 4333 => [-19999999900]
  | 4334 => [-19999999900]
  | 4432 => [80000000050]
  | 4433 => [80000000050]
  | 4434 => [5000000100]
  | 5161 => [30000000100]
  | 5165 => [-19999999900]
  | 5166 => [80000000050]
  | 5561 => [30000000100]
  | 5565 => [-19999999900]
  | 5566 => [80000000050]
  | 5661 => [29990994822]
  | 5665 => [-19999999900]
  | 5666 => [59479676686]
  | 6151 => [30000000100]
  | 6155 => [30000000100]
  | 6156 => [30000000100]
  | 6551 => [-19999999900]
  | 6555 => [-19999999900]
  | 6556 => [-19999999900]
  | 6651 => [79990994822]
  | 6655 => [80000000050]
  | 6656 => [59479676686]
  | _ => []

def threshold3 (k : Nat) : List Int :=
  match k with
  | 1122 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1123 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1124 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1522 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1523 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1524 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 1622 => [24360420900, 24360420900, 24360420900, 24360420900, 24360420900, 24360420900, 24360420900, 24360420900, 24360420900]
  | 1623 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 1624 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 2211 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2215 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2216 => [24360420901, 24360420901, 24360420901, 24360420901, 24360420901, 24360420901, 24360420901, 24360420901, 24360420901]
  | 2311 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2315 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2316 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 2411 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2415 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 2416 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 3242 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 3243 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 3244 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 30000000150, 30000000150, 30000000150]
  | 3342 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 55000000050, 55000000050, 79999999950]
  | 3343 => [-19999999900, -19999999900, 30000000100, 80000000050, 45136746330, 45136746330, 30000000100, 30000000100, 30000000100]
  | 3344 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 3442 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 3443 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 3444 => [5000000150, 5000000150, 5000000150, 30000000150, 30000000150, 30000000150, 55000000149, 55000000149, 55000000150]
  | 4232 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 4233 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 30000000050, 30000000050, 30000000050]
  | 4234 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 4332 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 4333 => [-19999999900, -19999999900, 30000000100, 80000000050, 30000000100, 30000000100, 30000000100, 30000000100, 30000000100]
  | 4334 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 4432 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 4433 => [79999999950, 79999999950, 79999999950, 80000000000, 79999999950, 79999999950, 79999999950, 79999999950, 79999999950]
  | 4434 => [5000000150, 5000000150, 5000000150, 30000000150, 30000000150, 30000000150, 55000000150, 55000000150, 55000000150]
  | 5161 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 5165 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 5166 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 5561 => [30000000050, 30000000050, 30000000050, 80000000050, 80000000050, 80000000050, 30000000050, 30000000050, 30000000050]
  | 5565 => [30000000100, -19999999900, 30000000100, 30000000100, 30000000100, 80000000050, -19999999900, -19999999900, -19999999900]
  | 5566 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 5661 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 5665 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 5666 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 6151 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 6155 => [79999999950, 79999999950, 79999999950, 80000000050, 80000000050, 80000000050, 79999999950, 79999999950, 79999999950]
  | 6156 => [30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150, 30000000150]
  | 6551 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 6555 => [30000000100, -19999999900, 30000000100, 30000000100, 30000000100, 80000000050, -19999999900, -19999999900, -19999999900]
  | 6556 => [-19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850, -19999999850]
  | 6651 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | 6655 => [80000000000, 80000000000, 80000000000, 80000000000, 80000000000, 80000000000, 80000000000, 80000000000, 80000000000]
  | 6656 => [80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050, 80000000050]
  | _ => []

def threshold (m k : Nat) : List Int :=
  if m == 1 then threshold1 k else if m == 2 then threshold2 k else threshold3 k

/-- A single cell gives the thresholds for the children in all histories.
When the last parent symbol is forgotten, all three possible values are
checked by taking the least parent increment in each block of three. -/
def minIncrement (c : Cell) (first : Nat) : Nat :=
  let h := c.history
  min (min (h[3*first]?.getD 0) (h[3*first+1]?.getD 0)) (h[3*first+2]?.getD 0)

def symbol (label : Nat) : Nat :=
  if label ≤ 2 then 0 else if positive label then 2 else 1

def ownLabel (state : Nat) (negRight right : Bool) : Nat :=
  if state == 0 then (if negRight == right then 1 else 2)
  else (if state == 1 then 3 else 5) + (if negRight == right then 0 else 1)

def checkPayment (state : Nat) (negRight right : Bool) (c : Cell)
    (lower : Nat) (required : List Int) (parentKind unusedSymbol : Nat) : Bool :=
  let own := ownLabel state negRight right
  if !paidPair own lower then true else
  let val := if state == 0 || !right then c.left else c.right
  let test (first : Nat) :=
    let j := if parentKind == 3 then 3*unusedSymbol+first else 0
    let inc : Int := if right == negRight then minIncrement c first else 0
    match required[j]? with
    | some req => decide (unit ≤ req + val + inc + floorOf lower)
    | none => false
  if parentKind == 3 then test 0 && test 1 && test 2 else test 0

def checkChild (layout state : Nat) (negRight : Bool) (c : Cell)
    (second flip : Bool) : Bool :=
  let m := layout/100
  let selected := if m == 3 && !second then c.key/100 else c.key%100
  let unused := if second then c.key/100%10 else c.key%10
  let x := ownLabel state negRight flip
  let y := ownLabel state negRight (!flip)
  let a := selected/10
  let b := selected%10
  if bit x != bit a || bit y != bit b then true else
  let key := 1000*x + 100*a + 10*y + b
  let required := threshold m key
  let hist := symbol unused
  (required.length == (if m == 3 then 9 else 1)) &&
    checkPayment state negRight flip c a required m hist &&
    checkPayment state negRight (!flip) c b required m hist

def checkOwnSum (layout state : Nat) (c : Cell) : Bool :=
  if layout < 300 || state == 0 then true else
  let required := threshold (layout/10%10) c.key
  let baseline := c.left+c.right
  if layout < 330 then
    match required with
    | [r] => decide (r ≤ baseline)
    | _ => false
  else
    required.length == 9 && c.history.length == 9 &&
      (required.zip c.history).all (fun z => z.1 ≤ baseline + z.2)

def checkTransition (layout state : Nat) (negRight : Bool) (c : Cell) : Bool :=
  checkOwnSum layout state c &&
    checkChild layout state negRight c false false &&
    (if layout == 100 then true else if layout == 200 then
      checkChild layout state negRight c false true else
      checkChild layout state negRight c true (layout%10 == 1))

theorem cuts100a0 : (rows100a0.all (checkTransition 100 0 false)) = true := by decide +kernel

theorem cuts100a1 : (rows100a1.all (checkTransition 100 0 true)) = true := by decide +kernel

theorem cuts100b0 : (rows100b0.all (checkTransition 100 1 false)) = true := by decide +kernel

theorem cuts100b1 : (rows100b1.all (checkTransition 100 1 true)) = true := by decide +kernel

theorem cuts100c0 : (rows100c0.all (checkTransition 100 2 false)) = true := by decide +kernel

theorem cuts100c1 : (rows100c1.all (checkTransition 100 2 true)) = true := by decide +kernel

theorem cuts200a0 : (rows200a0.all (checkTransition 200 0 false)) = true := by decide +kernel

theorem cuts200a1 : (rows200a1.all (checkTransition 200 0 true)) = true := by decide +kernel

theorem cuts200b0 : (rows200b0.all (checkTransition 200 1 false)) = true := by decide +kernel

theorem cuts200b1 : (rows200b1.all (checkTransition 200 1 true)) = true := by decide +kernel

theorem cuts200c0 : (rows200c0.all (checkTransition 200 2 false)) = true := by decide +kernel

theorem cuts200c1 : (rows200c1.all (checkTransition 200 2 true)) = true := by decide +kernel

theorem cuts310a0 : (rows310a0.all (checkTransition 310 0 false)) = true := by decide +kernel

theorem cuts310a1 : (rows310a1.all (checkTransition 310 0 true)) = true := by decide +kernel

theorem cuts310b0 : (rows310b0.all (checkTransition 310 1 false)) = true := by decide +kernel

theorem cuts310b1 : (rows310b1.all (checkTransition 310 1 true)) = true := by decide +kernel

theorem cuts310c0 : (rows310c0.all (checkTransition 310 2 false)) = true := by decide +kernel

theorem cuts310c1 : (rows310c1.all (checkTransition 310 2 true)) = true := by decide +kernel

theorem cuts311a0 : (rows311a0.all (checkTransition 311 0 false)) = true := by decide +kernel

theorem cuts311a1 : (rows311a1.all (checkTransition 311 0 true)) = true := by decide +kernel

theorem cuts311b0 : (rows311b0.all (checkTransition 311 1 false)) = true := by decide +kernel

theorem cuts311b1 : (rows311b1.all (checkTransition 311 1 true)) = true := by decide +kernel

theorem cuts311c0 : (rows311c0.all (checkTransition 311 2 false)) = true := by decide +kernel

theorem cuts311c1 : (rows311c1.all (checkTransition 311 2 true)) = true := by decide +kernel

theorem cuts320a0 : (rows320a0.all (checkTransition 320 0 false)) = true := by decide +kernel

theorem cuts320a1 : (rows320a1.all (checkTransition 320 0 true)) = true := by decide +kernel

theorem cuts320b0 : (rows320b0.all (checkTransition 320 1 false)) = true := by decide +kernel

theorem cuts320b1 : (rows320b1.all (checkTransition 320 1 true)) = true := by decide +kernel

theorem cuts320c0 : (rows320c0.all (checkTransition 320 2 false)) = true := by decide +kernel

theorem cuts320c1 : (rows320c1.all (checkTransition 320 2 true)) = true := by decide +kernel

theorem cuts321a0 : (rows321a0.all (checkTransition 321 0 false)) = true := by decide +kernel

theorem cuts321a1 : (rows321a1.all (checkTransition 321 0 true)) = true := by decide +kernel

theorem cuts321b0 : (rows321b0.all (checkTransition 321 1 false)) = true := by decide +kernel

theorem cuts321b1 : (rows321b1.all (checkTransition 321 1 true)) = true := by decide +kernel

theorem cuts321c0 : (rows321c0.all (checkTransition 321 2 false)) = true := by decide +kernel

theorem cuts321c1 : (rows321c1.all (checkTransition 321 2 true)) = true := by decide +kernel

theorem cuts330a0 : (rows330a0.all (checkTransition 330 0 false)) = true := by decide +kernel

theorem cuts330a1 : (rows330a1.all (checkTransition 330 0 true)) = true := by decide +kernel

theorem cuts330b0 : (rows330b0.all (checkTransition 330 1 false)) = true := by decide +kernel

theorem cuts330b1 : (rows330b1.all (checkTransition 330 1 true)) = true := by decide +kernel

theorem cuts330c0 : (rows330c0.all (checkTransition 330 2 false)) = true := by decide +kernel

theorem cuts330c1 : (rows330c1.all (checkTransition 330 2 true)) = true := by decide +kernel

theorem cuts331a0 : (rows331a0.all (checkTransition 331 0 false)) = true := by decide +kernel

theorem cuts331a1 : (rows331a1.all (checkTransition 331 0 true)) = true := by decide +kernel

theorem cuts331b0 : (rows331b0.all (checkTransition 331 1 false)) = true := by decide +kernel

theorem cuts331b1 : (rows331b1.all (checkTransition 331 1 true)) = true := by decide +kernel

theorem cuts331c0 : (rows331c0.all (checkTransition 331 2 false)) = true := by decide +kernel

theorem cuts331c1 : (rows331c1.all (checkTransition 331 2 true)) = true := by decide +kernel


/-- The complete input to the panel checks, indexed by layout, state and orientation. -/
def panelTables : List (Nat × Nat × Bool × List Cell) := [
  (0, 0, false, rows000a0),
  (0, 0, true, rows000a1),
  (0, 1, false, rows000b0),
  (0, 1, true, rows000b1),
  (0, 2, false, rows000c0),
  (0, 2, true, rows000c1),
  (100, 0, false, rows100a0),
  (100, 0, true, rows100a1),
  (100, 1, false, rows100b0),
  (100, 1, true, rows100b1),
  (100, 2, false, rows100c0),
  (100, 2, true, rows100c1),
  (200, 0, false, rows200a0),
  (200, 0, true, rows200a1),
  (200, 1, false, rows200b0),
  (200, 1, true, rows200b1),
  (200, 2, false, rows200c0),
  (200, 2, true, rows200c1),
  (310, 0, false, rows310a0),
  (310, 0, true, rows310a1),
  (310, 1, false, rows310b0),
  (310, 1, true, rows310b1),
  (310, 2, false, rows310c0),
  (310, 2, true, rows310c1),
  (311, 0, false, rows311a0),
  (311, 0, true, rows311a1),
  (311, 1, false, rows311b0),
  (311, 1, true, rows311b1),
  (311, 2, false, rows311c0),
  (311, 2, true, rows311c1),
  (320, 0, false, rows320a0),
  (320, 0, true, rows320a1),
  (320, 1, false, rows320b0),
  (320, 1, true, rows320b1),
  (320, 2, false, rows320c0),
  (320, 2, true, rows320c1),
  (321, 0, false, rows321a0),
  (321, 0, true, rows321a1),
  (321, 1, false, rows321b0),
  (321, 1, true, rows321b1),
  (321, 2, false, rows321c0),
  (321, 2, true, rows321c1),
  (330, 0, false, rows330a0),
  (330, 0, true, rows330a1),
  (330, 1, false, rows330b0),
  (330, 1, true, rows330b1),
  (330, 2, false, rows330c0),
  (330, 2, true, rows330c1),
  (331, 0, false, rows331a0),
  (331, 0, true, rows331a1),
  (331, 1, false, rows331b0),
  (331, 1, true, rows331b1),
  (331, 2, false, rows331c0),
  (331, 2, true, rows331c1)]

theorem full_panel_verification :
    ∀ x ∈ panelTables, validPanel x.1 x.2.1 x.2.2.1 x.2.2.2 = true ∧
      (x.1 = 0 ∨ x.2.2.2.all (checkTransition x.1 x.2.1 x.2.2.1) = true) := by
  simp only [panelTables, List.forall_mem_cons]
  exact ⟨
    ⟨check000a0.1, Or.inl trivial⟩,
    ⟨check000a1.1, Or.inl trivial⟩,
    ⟨check000b0.1, Or.inl trivial⟩,
    ⟨check000b1.1, Or.inl trivial⟩,
    ⟨check000c0.1, Or.inl trivial⟩,
    ⟨check000c1.1, Or.inl trivial⟩,
    ⟨check100a0.1, Or.inr cuts100a0⟩,
    ⟨check100a1.1, Or.inr cuts100a1⟩,
    ⟨check100b0.1, Or.inr cuts100b0⟩,
    ⟨check100b1.1, Or.inr cuts100b1⟩,
    ⟨check100c0.1, Or.inr cuts100c0⟩,
    ⟨check100c1.1, Or.inr cuts100c1⟩,
    ⟨check200a0.1, Or.inr cuts200a0⟩,
    ⟨check200a1.1, Or.inr cuts200a1⟩,
    ⟨check200b0.1, Or.inr cuts200b0⟩,
    ⟨check200b1.1, Or.inr cuts200b1⟩,
    ⟨check200c0.1, Or.inr cuts200c0⟩,
    ⟨check200c1.1, Or.inr cuts200c1⟩,
    ⟨check310a0.1, Or.inr cuts310a0⟩,
    ⟨check310a1.1, Or.inr cuts310a1⟩,
    ⟨check310b0.1, Or.inr cuts310b0⟩,
    ⟨check310b1.1, Or.inr cuts310b1⟩,
    ⟨check310c0.1, Or.inr cuts310c0⟩,
    ⟨check310c1.1, Or.inr cuts310c1⟩,
    ⟨check311a0.1, Or.inr cuts311a0⟩,
    ⟨check311a1.1, Or.inr cuts311a1⟩,
    ⟨check311b0.1, Or.inr cuts311b0⟩,
    ⟨check311b1.1, Or.inr cuts311b1⟩,
    ⟨check311c0.1, Or.inr cuts311c0⟩,
    ⟨check311c1.1, Or.inr cuts311c1⟩,
    ⟨check320a0.1, Or.inr cuts320a0⟩,
    ⟨check320a1.1, Or.inr cuts320a1⟩,
    ⟨check320b0.1, Or.inr cuts320b0⟩,
    ⟨check320b1.1, Or.inr cuts320b1⟩,
    ⟨check320c0.1, Or.inr cuts320c0⟩,
    ⟨check320c1.1, Or.inr cuts320c1⟩,
    ⟨check321a0.1, Or.inr cuts321a0⟩,
    ⟨check321a1.1, Or.inr cuts321a1⟩,
    ⟨check321b0.1, Or.inr cuts321b0⟩,
    ⟨check321b1.1, Or.inr cuts321b1⟩,
    ⟨check321c0.1, Or.inr cuts321c0⟩,
    ⟨check321c1.1, Or.inr cuts321c1⟩,
    ⟨check330a0.1, Or.inr cuts330a0⟩,
    ⟨check330a1.1, Or.inr cuts330a1⟩,
    ⟨check330b0.1, Or.inr cuts330b0⟩,
    ⟨check330b1.1, Or.inr cuts330b1⟩,
    ⟨check330c0.1, Or.inr cuts330c0⟩,
    ⟨check330c1.1, Or.inr cuts330c1⟩,
    ⟨check331a0.1, Or.inr cuts331a0⟩,
    ⟨check331a1.1, Or.inr cuts331a1⟩,
    ⟨check331b0.1, Or.inr cuts331b0⟩,
    ⟨check331b1.1, Or.inr cuts331b1⟩,
    ⟨check331c0.1, Or.inr cuts331c0⟩,
    ⟨check331c1.1, Or.inr cuts331c1⟩,
    by simp⟩

theorem table_sizes :
    panelTables.length = 54 ∧
    (panelTables.map (fun t => t.2.2.2.length)).sum = 2166 ∧
    (panelTables.map (fun t => (t.2.2.2.filter (fun c => !c.history.isEmpty)).length)).sum = 432 :=
  by decide +kernel
end Table

/-! ## Applying the verified layout prices -/

inductive Layout
  | l000 | l100 | l200 | l310 | l311 | l320 | l321 | l330 | l331

def Layout.prices : Layout → Table.Prices
  | .l000 => Table.prices000
  | .l100 => Table.prices100
  | .l200 => Table.prices200
  | .l310 => Table.prices310
  | .l311 => Table.prices311
  | .l320 => Table.prices320
  | .l321 => Table.prices321
  | .l330 => Table.prices330
  | .l331 => Table.prices331

def PriceBounds (p : Table.Prices) : Prop :=
    target+margin ≤ p.mark ∧ target+margin ≤ p.pos₀ ∧ target+margin ≤ p.pos₁ ∧
    p.neg₀ ≤ target-margin ∧ p.neg₁ ≤ target-margin ∧ 3/10 < p.capacity

theorem checked_prices {p : Table.Prices} {a b c d : Nat}
    (h : Table.validPrices p a b c d = true) : PriceBounds p := by
  simp only [Table.validPrices, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold PriceBounds
  grind

theorem layout_prices (l : Layout) : PriceBounds l.prices := by
  cases l
  · exact checked_prices Table.price000
  · exact checked_prices Table.price100
  · exact checked_prices Table.price200
  · exact checked_prices Table.price310
  · exact checked_prices Table.price311
  · exact checked_prices Table.price320
  · exact checked_prices Table.price321
  · exact checked_prices Table.price330
  · exact checked_prices Table.price331

inductive Kind
  | nonslot
  | mark (layout : Layout)
  | slot (layout : Layout) (right : Bool)

def rowPrice (w : Rat) : Kind → Rat
  | .nonslot => if 0 ≤ w then mix (13/24) (7/12-1/48) (7/12-u/12)
                else mix (1/2) (7/12) (7/12+η/12)
  | .mark l => l.prices.mark
  | .slot l right =>
    if 0 ≤ w then (if right then l.prices.pos₁ else l.prices.pos₀)
    else (if right then l.prices.neg₁ else l.prices.neg₀)

def Allowed (w : Rat) : Kind → Prop
  | .mark _ => 0 ≤ w
  | _ => True

theorem row_estimate (w : Rat) (kind : Kind) (ok : Allowed w kind) :
    target*w+margin*(if 0 ≤ w then w else -w) ≤ rowPrice w kind*w := by
  cases kind with
  | nonslot =>
    have h := nonslot_prices
    apply signed_row
    · intro hw
      rw [rowPrice, ite_eq_left hw]
      exact h.1
    · intro hw
      rw [rowPrice, ite_eq_right (show ¬0 ≤ w by grind)]
      exact h.2
  | mark l =>
    have h := (layout_prices l).1
    change 0 ≤ w at ok
    exact signed_row w _ (fun _ => h) (by intro; grind)
  | slot l right =>
    have h := layout_prices l
    unfold PriceBounds at h
    apply signed_row
    · intro hw
      rw [rowPrice, ite_eq_left hw]
      split <;> grind
    · intro hw
      rw [rowPrice, ite_eq_right (show ¬0 ≤ w by grind)]
      split <;> grind

variable {ρ Y : Type}

def totalWeight (rows : List ρ) (w : ρ → Rat) : Rat := (rows.map w).sum

def totalMass (rows : List ρ) (w : ρ → Rat) : Rat :=
  (rows.map (fun r => if 0 ≤ w r then w r else -w r)).sum

def comparisonValue (rows : List ρ) (w : ρ → Rat) (kind : ρ → Kind) : Rat :=
  (rows.map (fun r => rowPrice (w r) (kind r)*w r)).sum

def score (rows : List ρ) (w : ρ → Rat) (hit : Y → ρ → Bool) (y : Y) : Rat :=
  (rows.map (fun r => if hit y r then w r else 0)).sum

theorem aggregate (rows : List ρ) (w : ρ → Rat) (kind : ρ → Kind)
    (ok : ∀ r ∈ rows, Allowed (w r) (kind r)) :
    0 ≤ totalMass rows w ∧
    target*totalWeight rows w + margin*totalMass rows w ≤ comparisonValue rows w kind := by
  unfold totalWeight totalMass comparisonValue
  induction rows with
  | nil => simp <;> grind
  | cons x xs ih =>
    have h₁ := row_estimate (w x) (kind x) (ok x (by simp))
    have h₂ := ih (fun r hr => ok r (by simp [hr]))
    have h₃ : 0 ≤ (if 0 ≤ w x then w x else -w x) := by split <;> grind
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The end of the projection proof, conditional on the three procedures
attaining the indicated combined price before truncation. The conclusion
chooses one of the three actual functionals. -/
theorem projection_of_comparisons (rows : List ρ) (w : ρ → Rat) (kind : ρ → Kind)
    (hit : Y → ρ → Bool) (y₁ y₂ y₃ : Y) (idealThird : Rat)
    (ok : ∀ r ∈ rows, Allowed (w r) (kind r))
    (comparisons : comparisonValue rows w kind ≤
      mix (score rows w hit y₁) (score rows w hit y₂) idealThird)
    (loss : idealThird-truncation*totalMass rows w ≤ score rows w hit y₃) :
    ∃ y ∈ [y₁,y₂,y₃], target*totalWeight rows w ≤ score rows w hit y := by
  obtain ⟨hm,h⟩ := aggregate rows w kind ok
  have best := best_realized_score _ _ _ _ _ _ hm (Rat.le_trans h comparisons) loss
  rw [Rat.max_def, Rat.max_def] at best
  split at best
  · split at best
    · exact ⟨_, by simp, best⟩
    · exact ⟨_, by simp, best⟩
  · split at best
    · exact ⟨_, by simp, best⟩
    · exact ⟨_, by simp, best⟩

end Reservations.Signed
