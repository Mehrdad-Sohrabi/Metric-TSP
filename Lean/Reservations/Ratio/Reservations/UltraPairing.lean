import Reservations.UltraSegments

namespace Reservations.Exterior.CertKernel.Ultra

theorem numeric_to_check {E : Endpoint} {T : Packed} {s : Nat} (r : Count.Row)
    {p : P5} (pass : pointCheck E T s p = true)
    (h : 0 < r.total) (hp : r.bands = p) : check E T s r = true := by
  rw [check,hp,Nat.blt_eq.mpr h]
  exact pass

end Reservations.Exterior.CertKernel.Ultra
