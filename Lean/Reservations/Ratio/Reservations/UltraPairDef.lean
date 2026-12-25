import Reservations.UltraGrid

namespace Reservations.Exterior.CertKernel.Ultra

def aug (X : Grid) (q : ℕ) := tab X + q*top
def up (t : ℕ) (m : M) : Grid := fun i j => getN m i j-t
def down (t : ℕ) (m : M) : Grid := fun i j => t-getN m i j

structure PairOK (t : ℕ) (m : M) (u d : ℕ) : Prop where
  cap : ∀ i j, i < 8 → j < 8 → up t m i j ≤ 100000000
  upper : u = aug (up t m) 100000000
  lower : d = tab (down t m)

structure FiveOK (t : ℕ) (m : T5) (x : Pairs) : Prop where
  j0 : PairOK t m.j0 x.u0 x.d0
  j1 : PairOK t m.j1 x.u1 x.d1
  j2 : PairOK t m.j2 x.u2 x.d2
  j3 : PairOK t m.j3 x.u3 x.d3
  j4 : PairOK t m.j4 x.u4 x.d4

end Reservations.Exterior.CertKernel.Ultra
