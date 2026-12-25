import Reservations.CertPhysical

/-! Exact integer evaluation of the nonmixed floor matrices in §5.4. 
One denominator per floor suffices for all eight coordinates and all outcomes. -/
namespace Reservations.Exterior.CertKernel.Floor
open PanelChart MatrixLaw

structure Units where
  (den p2 p3 p4 p5 p6 l1 l2 l3 l4 l5 tail : Nat)

def Units.pair (u : Units) (n : Nat) : Nat :=
  if n = 2 then u.p2 else if n = 3 then u.p3 else if n = 4 then u.p4
  else if n = 5 then u.p5 else u.p6

def Units.half (u : Units) (n : Nat) : Nat :=
  if n = 1 then u.l1 else if n = 2 then u.l2 else if n = 3 then u.l3
  else if n = 4 then u.l4 else u.l5

def raw (u : Units) (o : Out) (i j : Fin 8) : Nat :=
  if 5 ≤ cnt o then u.tail else
  Nat.add (if i ≠ j ∨ i = 7 then u.pair (2 + cnt o - succ o i - succ o j) else 0)
    (Nat.add (u.half (1 + cnt o - succ o i)) (u.half (1 + cnt o - succ o j)))

def blend (a : Fin 8) (f : Fin 8 → Nat) : Nat :=
  if a = 3 then Nat.add (Nat.add (f 1) (f 2)) (f 3) else Nat.mul 3 (f a)

def entry (u : Units) (o : Out) (a b : Fin 8) : Nat :=
  blend a (fun i => blend b (raw u o i))

def coords : List (Fin 8) := [0,1,2,3,4,5,6,7]

def outcomes : List Out :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].flatMap fun z => ([0,1,2,3,4,5] : List (Fin 6)).map fun k => (x,y,z,k)

def compareAt (u : Units) (T : TB) (o : Out) (a b : Fin 8) : Bool :=
  Nat.ble (Nat.mul 100000000 (entry u o a b)) (Nat.mul (Nat.mul 9 u.den) (tabulated T o a b))

def test (u : Units) (T : TB) : Bool :=
  outcomes.all fun o => coords.all fun a => coords.all fun b => compareAt u T o a b

end Reservations.Exterior.CertKernel.Floor
