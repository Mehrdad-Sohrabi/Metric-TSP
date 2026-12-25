import Reservations.UltraEngine
import Reservations.CountCore
namespace Reservations.Exterior.CertKernel.Ultra
def check (E : Endpoint) (T : Packed) (s : ℕ) (r : Count.Row) :=
  Nat.blt 0 r.total && pieces E T 0 s r.bands.h0 r.bands (bpts E s)

def run (E : Endpoint) (T : Packed) (s : ℕ) := ((Count.rows s).filter Count.active).all (check E T s)
end Reservations.Exterior.CertKernel.Ultra
