import Reservations.UltraEngine
/-! Fixed-size expansion of the seven elimination steps. Every speedup is checked by definitional equality. -/
namespace Reservations.Exterior.CertKernel.Ultra.Quick
set_option maxHeartbeats 1400000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000

def p6 (p a : Nat) :=
  let x7 := coeff a p 14960
  pivotBody p a (extract a 14688)
    x7
    x7 17136 (cap6 p a) Ultra.pivot7

def p5 (p a : Nat) :=
  let x6 := coeff a p 12512
  let x7 := coeff a p 12784
  pivotBody p a (extract a 12240)
    (Nat.add x6 (Nat.shiftLeft x7 272))
    (Nat.add x6 (Nat.shiftLeft x7 2176)) 14688 (cap5 p a) p6

def p4 (p a : Nat) :=
  let x5 := coeff a p 10064
  let x6 := coeff a p 10336
  let x7 := coeff a p 10608
  pivotBody p a (extract a 9792)
    (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 272)) 272))
    (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 2176)) 2176)) 12240 (cap4 p a) p5

def p3 (p a : Nat) :=
  let x4 := coeff a p 7616
  let x5 := coeff a p 7888
  let x6 := coeff a p 8160
  let x7 := coeff a p 8432
  pivotBody p a (extract a 7344)
    (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 272)) 272)) 272))
    (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 2176)) 2176)) 2176)) 9792 (cap3 p a) p4

def p2 (p a : Nat) :=
  let x3 := coeff a p 5168
  let x4 := coeff a p 5440
  let x5 := coeff a p 5712
  let x6 := coeff a p 5984
  let x7 := coeff a p 6256
  pivotBody p a (extract a 4896)
    (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 272)) 272)) 272)) 272))
    (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 2176)) 2176)) 2176)) 2176)) 7344 (cap2 p a) p3

def p1 (p a : Nat) :=
  let x2 := coeff a p 2720
  let x3 := coeff a p 2992
  let x4 := coeff a p 3264
  let x5 := coeff a p 3536
  let x6 := coeff a p 3808
  let x7 := coeff a p 4080
  pivotBody p a (extract a 2448)
    (Nat.add x2 (Nat.shiftLeft (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 272)) 272)) 272)) 272)) 272))
    (Nat.add x2 (Nat.shiftLeft (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 2176)) 2176)) 2176)) 2176)) 2176)) 4896 (cap1 p a) p2

def p0 (p a : Nat) :=
  let x1 := coeff a p 272
  let x2 := coeff a p 544
  let x3 := coeff a p 816
  let x4 := coeff a p 1088
  let x5 := coeff a p 1360
  let x6 := coeff a p 1632
  let x7 := coeff a p 1904
  pivotBody p a (extract a 0)
    (Nat.add x1 (Nat.shiftLeft (Nat.add x2 (Nat.shiftLeft (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 272)) 272)) 272)) 272)) 272)) 272))
    (Nat.add x1 (Nat.shiftLeft (Nat.add x2 (Nat.shiftLeft (Nat.add x3 (Nat.shiftLeft (Nat.add x4 (Nat.shiftLeft (Nat.add x5 (Nat.shiftLeft (Nat.add x6 (Nat.shiftLeft x7 2176)) 2176)) 2176)) 2176)) 2176)) 2176)) 2448 (cap0 p a) p1

theorem p6_eq : p6 = Ultra.pivot6 := by
  funext p a
  unfold p6 Ultra.pivot6
  rfl

theorem p5_eq : p5 = Ultra.pivot5 := by
  funext p a
  unfold p5 Ultra.pivot5
  rw [p6_eq]
  rfl

theorem p4_eq : p4 = Ultra.pivot4 := by
  funext p a
  unfold p4 Ultra.pivot4
  rw [p5_eq]
  rfl

theorem p3_eq : p3 = Ultra.pivot3 := by
  funext p a
  unfold p3 Ultra.pivot3
  rw [p4_eq]
  rfl

theorem p2_eq : p2 = Ultra.pivot2 := by
  funext p a
  unfold p2 Ultra.pivot2
  rw [p3_eq]
  rfl

theorem p1_eq : p1 = Ultra.pivot1 := by
  funext p a
  unfold p1 Ultra.pivot1
  rw [p2_eq]
  rfl

theorem p0_eq : p0 = Ultra.pivot0 := by
  funext p a
  unfold p0 Ultra.pivot0
  rw [p1_eq]
  rfl



def rnd (pos negS negZ dv e2 : Nat) : Bool :=
  let p := Nat.sub pos (Nat.add negS (Nat.mul e2 dv))
  let q := Nat.shiftRight negZ 17408
  let n := Nat.sub negZ (Nat.shiftLeft q 17408)
  (Nat.ble (Nat.add negS (Nat.mul e2 dv)) pos && Nat.ble q tiny && Nat.ble p tiny) &&
    (dd p n || p0 p n)

theorem rnd_eq : rnd = Ultra.rnd := by
  funext p n w d e
  unfold rnd Ultra.rnd
  rw [p0_eq]

def trialWith (rnd : Nat → Nat → Nat → Nat → Nat → Bool) (V A lo hi dl dh : Nat) (low : Bool) (H0 H1 e1 e2 pmin : Nat) (e : PackEM) : Bool :=
  let m0 := Nat.add 100 (Nat.add V lo)
  let m1 := Nat.add 100 (Nat.add V hi)
  let p0 := Nat.max pmin m0
  let p1 := Nat.max pmin m1
  let mn0 := Nat.min lo (Nat.sub 200 lo)
  let mn1 := Nat.min hi (Nat.sub 200 hi)
  let q00 := lo
  let q01 := hi
  let q10 := Nat.add lo mn0
  let q11 := Nat.add hi mn1
  let r00 := lo
  let r01 := hi
  let r10 := Nat.sub lo mn0
  let r11 := Nat.sub hi mn1
  let t0 := cond low (Nat.add H0 e1) H0
  let t1 := cond low (Nat.add H1 e1) H1
  let e2' := cond low 0 e2
  let Y0000 := q00
  let Z0000 := r00
  let ca0000 := Nat.mul (Nat.sub 200 Y0000) (Nat.sub 200 Z0000)
  let cb0000 := Nat.mul (Nat.sub 200 Y0000) Z0000
  let cc0000 := Nat.mul Y0000 (Nat.sub 200 Z0000)
  let cf0000 := Nat.mul Y0000 Z0000
  let P00000 := lin4 ca0000 e.e000 cb0000 e.e001 cc0000 e.e010 cf0000 e.e011
  let P10000 := lin4 ca0000 e.e100 cb0000 e.e101 cc0000 e.e110 cf0000 e.e111
  let vl00000 := lin2 (Nat.sub 100 dl) P00000 dl P10000
  let pp00000 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0000 A))
  let vl10000 := lin2 (Nat.sub 100 dh) P00000 dh P10000
  let pp10000 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0000 A))
  let Y0001 := q00
  let Z0001 := r10
  let ca0001 := Nat.mul (Nat.sub 200 Y0001) (Nat.sub 200 Z0001)
  let cb0001 := Nat.mul (Nat.sub 200 Y0001) Z0001
  let cc0001 := Nat.mul Y0001 (Nat.sub 200 Z0001)
  let cf0001 := Nat.mul Y0001 Z0001
  let P00001 := lin4 ca0001 e.e000 cb0001 e.e001 cc0001 e.e010 cf0001 e.e011
  let P10001 := lin4 ca0001 e.e100 cb0001 e.e101 cc0001 e.e110 cf0001 e.e111
  let vl00001 := lin2 (Nat.sub 100 dl) P00001 dl P10001
  let pp00001 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0001 A))
  let vl10001 := lin2 (Nat.sub 100 dh) P00001 dh P10001
  let pp10001 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0001 A))
  let Y0010 := q10
  let Z0010 := r00
  let ca0010 := Nat.mul (Nat.sub 200 Y0010) (Nat.sub 200 Z0010)
  let cb0010 := Nat.mul (Nat.sub 200 Y0010) Z0010
  let cc0010 := Nat.mul Y0010 (Nat.sub 200 Z0010)
  let cf0010 := Nat.mul Y0010 Z0010
  let P00010 := lin4 ca0010 e.e000 cb0010 e.e001 cc0010 e.e010 cf0010 e.e011
  let P10010 := lin4 ca0010 e.e100 cb0010 e.e101 cc0010 e.e110 cf0010 e.e111
  let vl00010 := lin2 (Nat.sub 100 dl) P00010 dl P10010
  let pp00010 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0010 A))
  let vl10010 := lin2 (Nat.sub 100 dh) P00010 dh P10010
  let pp10010 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0010 A))
  let Y0011 := q10
  let Z0011 := r10
  let ca0011 := Nat.mul (Nat.sub 200 Y0011) (Nat.sub 200 Z0011)
  let cb0011 := Nat.mul (Nat.sub 200 Y0011) Z0011
  let cc0011 := Nat.mul Y0011 (Nat.sub 200 Z0011)
  let cf0011 := Nat.mul Y0011 Z0011
  let P00011 := lin4 ca0011 e.e000 cb0011 e.e001 cc0011 e.e010 cf0011 e.e011
  let P10011 := lin4 ca0011 e.e100 cb0011 e.e101 cc0011 e.e110 cf0011 e.e111
  let vl00011 := lin2 (Nat.sub 100 dl) P00011 dl P10011
  let pp00011 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0011 A))
  let vl10011 := lin2 (Nat.sub 100 dh) P00011 dh P10011
  let pp10011 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0011 A))
  let Y0100 := q00
  let Z0100 := r01
  let ca0100 := Nat.mul (Nat.sub 200 Y0100) (Nat.sub 200 Z0100)
  let cb0100 := Nat.mul (Nat.sub 200 Y0100) Z0100
  let cc0100 := Nat.mul Y0100 (Nat.sub 200 Z0100)
  let cf0100 := Nat.mul Y0100 Z0100
  let P00100 := lin4 ca0100 e.e000 cb0100 e.e001 cc0100 e.e010 cf0100 e.e011
  let P10100 := lin4 ca0100 e.e100 cb0100 e.e101 cc0100 e.e110 cf0100 e.e111
  let vl00100 := lin2 (Nat.sub 100 dl) P00100 dl P10100
  let pp00100 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0100 A))
  let vl10100 := lin2 (Nat.sub 100 dh) P00100 dh P10100
  let pp10100 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0100 A))
  let Y0101 := q00
  let Z0101 := r11
  let ca0101 := Nat.mul (Nat.sub 200 Y0101) (Nat.sub 200 Z0101)
  let cb0101 := Nat.mul (Nat.sub 200 Y0101) Z0101
  let cc0101 := Nat.mul Y0101 (Nat.sub 200 Z0101)
  let cf0101 := Nat.mul Y0101 Z0101
  let P00101 := lin4 ca0101 e.e000 cb0101 e.e001 cc0101 e.e010 cf0101 e.e011
  let P10101 := lin4 ca0101 e.e100 cb0101 e.e101 cc0101 e.e110 cf0101 e.e111
  let vl00101 := lin2 (Nat.sub 100 dl) P00101 dl P10101
  let pp00101 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0101 A))
  let vl10101 := lin2 (Nat.sub 100 dh) P00101 dh P10101
  let pp10101 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0101 A))
  let Y0110 := q10
  let Z0110 := r01
  let ca0110 := Nat.mul (Nat.sub 200 Y0110) (Nat.sub 200 Z0110)
  let cb0110 := Nat.mul (Nat.sub 200 Y0110) Z0110
  let cc0110 := Nat.mul Y0110 (Nat.sub 200 Z0110)
  let cf0110 := Nat.mul Y0110 Z0110
  let P00110 := lin4 ca0110 e.e000 cb0110 e.e001 cc0110 e.e010 cf0110 e.e011
  let P10110 := lin4 ca0110 e.e100 cb0110 e.e101 cc0110 e.e110 cf0110 e.e111
  let vl00110 := lin2 (Nat.sub 100 dl) P00110 dl P10110
  let pp00110 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0110 A))
  let vl10110 := lin2 (Nat.sub 100 dh) P00110 dh P10110
  let pp10110 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0110 A))
  let Y0111 := q10
  let Z0111 := r11
  let ca0111 := Nat.mul (Nat.sub 200 Y0111) (Nat.sub 200 Z0111)
  let cb0111 := Nat.mul (Nat.sub 200 Y0111) Z0111
  let cc0111 := Nat.mul Y0111 (Nat.sub 200 Z0111)
  let cf0111 := Nat.mul Y0111 Z0111
  let P00111 := lin4 ca0111 e.e000 cb0111 e.e001 cc0111 e.e010 cf0111 e.e011
  let P10111 := lin4 ca0111 e.e100 cb0111 e.e101 cc0111 e.e110 cf0111 e.e111
  let vl00111 := lin2 (Nat.sub 100 dl) P00111 dl P10111
  let pp00111 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca0111 A))
  let vl10111 := lin2 (Nat.sub 100 dh) P00111 dh P10111
  let pp10111 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca0111 A))
  let Y1000 := q01
  let Z1000 := r00
  let ca1000 := Nat.mul (Nat.sub 200 Y1000) (Nat.sub 200 Z1000)
  let cb1000 := Nat.mul (Nat.sub 200 Y1000) Z1000
  let cc1000 := Nat.mul Y1000 (Nat.sub 200 Z1000)
  let cf1000 := Nat.mul Y1000 Z1000
  let P01000 := lin4 ca1000 e.e000 cb1000 e.e001 cc1000 e.e010 cf1000 e.e011
  let P11000 := lin4 ca1000 e.e100 cb1000 e.e101 cc1000 e.e110 cf1000 e.e111
  let vl01000 := lin2 (Nat.sub 100 dl) P01000 dl P11000
  let pp01000 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1000 A))
  let vl11000 := lin2 (Nat.sub 100 dh) P01000 dh P11000
  let pp11000 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1000 A))
  let Y1001 := q01
  let Z1001 := r10
  let ca1001 := Nat.mul (Nat.sub 200 Y1001) (Nat.sub 200 Z1001)
  let cb1001 := Nat.mul (Nat.sub 200 Y1001) Z1001
  let cc1001 := Nat.mul Y1001 (Nat.sub 200 Z1001)
  let cf1001 := Nat.mul Y1001 Z1001
  let P01001 := lin4 ca1001 e.e000 cb1001 e.e001 cc1001 e.e010 cf1001 e.e011
  let P11001 := lin4 ca1001 e.e100 cb1001 e.e101 cc1001 e.e110 cf1001 e.e111
  let vl01001 := lin2 (Nat.sub 100 dl) P01001 dl P11001
  let pp01001 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1001 A))
  let vl11001 := lin2 (Nat.sub 100 dh) P01001 dh P11001
  let pp11001 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1001 A))
  let Y1010 := q11
  let Z1010 := r00
  let ca1010 := Nat.mul (Nat.sub 200 Y1010) (Nat.sub 200 Z1010)
  let cb1010 := Nat.mul (Nat.sub 200 Y1010) Z1010
  let cc1010 := Nat.mul Y1010 (Nat.sub 200 Z1010)
  let cf1010 := Nat.mul Y1010 Z1010
  let P01010 := lin4 ca1010 e.e000 cb1010 e.e001 cc1010 e.e010 cf1010 e.e011
  let P11010 := lin4 ca1010 e.e100 cb1010 e.e101 cc1010 e.e110 cf1010 e.e111
  let vl01010 := lin2 (Nat.sub 100 dl) P01010 dl P11010
  let pp01010 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1010 A))
  let vl11010 := lin2 (Nat.sub 100 dh) P01010 dh P11010
  let pp11010 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1010 A))
  let Y1011 := q11
  let Z1011 := r10
  let ca1011 := Nat.mul (Nat.sub 200 Y1011) (Nat.sub 200 Z1011)
  let cb1011 := Nat.mul (Nat.sub 200 Y1011) Z1011
  let cc1011 := Nat.mul Y1011 (Nat.sub 200 Z1011)
  let cf1011 := Nat.mul Y1011 Z1011
  let P01011 := lin4 ca1011 e.e000 cb1011 e.e001 cc1011 e.e010 cf1011 e.e011
  let P11011 := lin4 ca1011 e.e100 cb1011 e.e101 cc1011 e.e110 cf1011 e.e111
  let vl01011 := lin2 (Nat.sub 100 dl) P01011 dl P11011
  let pp01011 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1011 A))
  let vl11011 := lin2 (Nat.sub 100 dh) P01011 dh P11011
  let pp11011 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1011 A))
  let Y1100 := q01
  let Z1100 := r01
  let ca1100 := Nat.mul (Nat.sub 200 Y1100) (Nat.sub 200 Z1100)
  let cb1100 := Nat.mul (Nat.sub 200 Y1100) Z1100
  let cc1100 := Nat.mul Y1100 (Nat.sub 200 Z1100)
  let cf1100 := Nat.mul Y1100 Z1100
  let P01100 := lin4 ca1100 e.e000 cb1100 e.e001 cc1100 e.e010 cf1100 e.e011
  let P11100 := lin4 ca1100 e.e100 cb1100 e.e101 cc1100 e.e110 cf1100 e.e111
  let vl01100 := lin2 (Nat.sub 100 dl) P01100 dl P11100
  let pp01100 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1100 A))
  let vl11100 := lin2 (Nat.sub 100 dh) P01100 dh P11100
  let pp11100 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1100 A))
  let Y1101 := q01
  let Z1101 := r11
  let ca1101 := Nat.mul (Nat.sub 200 Y1101) (Nat.sub 200 Z1101)
  let cb1101 := Nat.mul (Nat.sub 200 Y1101) Z1101
  let cc1101 := Nat.mul Y1101 (Nat.sub 200 Z1101)
  let cf1101 := Nat.mul Y1101 Z1101
  let P01101 := lin4 ca1101 e.e000 cb1101 e.e001 cc1101 e.e010 cf1101 e.e011
  let P11101 := lin4 ca1101 e.e100 cb1101 e.e101 cc1101 e.e110 cf1101 e.e111
  let vl01101 := lin2 (Nat.sub 100 dl) P01101 dl P11101
  let pp01101 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1101 A))
  let vl11101 := lin2 (Nat.sub 100 dh) P01101 dh P11101
  let pp11101 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1101 A))
  let Y1110 := q11
  let Z1110 := r01
  let ca1110 := Nat.mul (Nat.sub 200 Y1110) (Nat.sub 200 Z1110)
  let cb1110 := Nat.mul (Nat.sub 200 Y1110) Z1110
  let cc1110 := Nat.mul Y1110 (Nat.sub 200 Z1110)
  let cf1110 := Nat.mul Y1110 Z1110
  let P01110 := lin4 ca1110 e.e000 cb1110 e.e001 cc1110 e.e010 cf1110 e.e011
  let P11110 := lin4 ca1110 e.e100 cb1110 e.e101 cc1110 e.e110 cf1110 e.e111
  let vl01110 := lin2 (Nat.sub 100 dl) P01110 dl P11110
  let pp01110 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1110 A))
  let vl11110 := lin2 (Nat.sub 100 dh) P01110 dh P11110
  let pp11110 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1110 A))
  let Y1111 := q11
  let Z1111 := r11
  let ca1111 := Nat.mul (Nat.sub 200 Y1111) (Nat.sub 200 Z1111)
  let cb1111 := Nat.mul (Nat.sub 200 Y1111) Z1111
  let cc1111 := Nat.mul Y1111 (Nat.sub 200 Z1111)
  let cf1111 := Nat.mul Y1111 Z1111
  let P01111 := lin4 ca1111 e.e000 cb1111 e.e001 cc1111 e.e010 cf1111 e.e011
  let P11111 := lin4 ca1111 e.e100 cb1111 e.e101 cc1111 e.e110 cf1111 e.e111
  let vl01111 := lin2 (Nat.sub 100 dl) P01111 dl P11111
  let pp01111 := Nat.sub 400000000000000 (Nat.mul dl (Nat.mul ca1111 A))
  let vl11111 := lin2 (Nat.sub 100 dh) P01111 dh P11111
  let pp11111 := Nat.sub 400000000000000 (Nat.mul dh (Nat.mul ca1111 A))
  let VG000 := vl00000
  let PPG000 := pp00000
  let VG001 := add2 vl00001 vl00010
  let PPG001 := (Nat.add pp00001 pp00010)
  let VG002 := vl00011
  let PPG002 := pp00011
  let VG010 := add2 vl00100 vl01000
  let PPG010 := (Nat.add pp00100 pp01000)
  let VG011 := add4 vl00101 vl00110 vl01001 vl01010
  let PPG011 := (Nat.add (Nat.add (Nat.add pp00101 pp00110) pp01001) pp01010)
  let VG012 := add2 vl00111 vl01011
  let PPG012 := (Nat.add pp00111 pp01011)
  let VG020 := vl01100
  let PPG020 := pp01100
  let VG021 := add2 vl01101 vl01110
  let PPG021 := (Nat.add pp01101 pp01110)
  let VG022 := vl01111
  let PPG022 := pp01111
  let VG100 := vl10000
  let PPG100 := pp10000
  let VG101 := add2 vl10001 vl10010
  let PPG101 := (Nat.add pp10001 pp10010)
  let VG102 := vl10011
  let PPG102 := pp10011
  let VG110 := add2 vl10100 vl11000
  let PPG110 := (Nat.add pp10100 pp11000)
  let VG111 := add4 vl10101 vl10110 vl11001 vl11010
  let PPG111 := (Nat.add (Nat.add (Nat.add pp10101 pp10110) pp11001) pp11010)
  let VG112 := add2 vl10111 vl11011
  let PPG112 := (Nat.add pp10111 pp11011)
  let VG120 := vl11100
  let PPG120 := pp11100
  let VG121 := add2 vl11101 vl11110
  let PPG121 := (Nat.add pp11101 pp11110)
  let VG122 := vl11111
  let PPG122 := pp11111
  let PM00 := (Nat.mul p0 (Nat.sub m0 dl))
  let MT00 := (Nat.mul (Nat.sub m0 dl) t0)
  let PM01 := (Nat.add (Nat.mul p0 (Nat.sub m1 dl)) (Nat.mul p1 (Nat.sub m0 dl)))
  let MT01 := (Nat.add (Nat.mul (Nat.sub m1 dl) t0) (Nat.mul (Nat.sub m0 dl) t1))
  let PM02 := (Nat.mul p1 (Nat.sub m1 dl))
  let MT02 := (Nat.mul (Nat.sub m1 dl) t1)
  let PM10 := (Nat.mul p0 (Nat.sub m0 dh))
  let MT10 := (Nat.mul (Nat.sub m0 dh) t0)
  let PM11 := (Nat.add (Nat.mul p0 (Nat.sub m1 dh)) (Nat.mul p1 (Nat.sub m0 dh)))
  let MT11 := (Nat.add (Nat.mul (Nat.sub m1 dh) t0) (Nat.mul (Nat.sub m0 dh) t1))
  let PM12 := (Nat.mul p1 (Nat.sub m1 dh))
  let MT12 := (Nat.mul (Nat.sub m1 dh) t1)
  let PL0 := p0
  let PL1 := (Nat.add p0 p1)
  let PL2 := p1
  let NZ000 := lin1 PM00 VG000
  let C000 := rnd (Nat.mul 100 (Nat.mul PL0 PPG000)) (Nat.mul 400000000 (Nat.mul MT00 1)) NZ000 40000000000 e2'
  let NZ001 := lin1 PM00 VG001
  let C001 := rnd (Nat.mul 100 (Nat.mul PL0 PPG001)) (Nat.mul 400000000 (Nat.mul MT00 2)) NZ001 80000000000 e2'
  let NZ002 := lin1 PM00 VG002
  let C002 := rnd (Nat.mul 100 (Nat.mul PL0 PPG002)) (Nat.mul 400000000 (Nat.mul MT00 1)) NZ002 40000000000 e2'
  let NZ010 := lin2 PM00 VG010 PM01 VG000
  let C010 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG010) (Nat.mul PL1 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1))) NZ010 160000000000 e2'
  let NZ011 := lin2 PM00 VG011 PM01 VG001
  let C011 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG011) (Nat.mul PL1 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 4) (Nat.mul MT01 2))) NZ011 320000000000 e2'
  let NZ012 := lin2 PM00 VG012 PM01 VG002
  let C012 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG012) (Nat.mul PL1 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1))) NZ012 160000000000 e2'
  let NZ020 := lin3 PM00 VG020 PM01 VG010 PM02 VG000
  let C020 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG020) (Nat.mul PL1 PPG010)) (Nat.mul PL2 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1))) NZ020 240000000000 e2'
  let NZ021 := lin3 PM00 VG021 PM01 VG011 PM02 VG001
  let C021 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG021) (Nat.mul PL1 PPG011)) (Nat.mul PL2 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 4)) (Nat.mul MT02 2))) NZ021 480000000000 e2'
  let NZ022 := lin3 PM00 VG022 PM01 VG012 PM02 VG002
  let C022 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG022) (Nat.mul PL1 PPG012)) (Nat.mul PL2 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1))) NZ022 240000000000 e2'
  let NZ030 := lin2 PM01 VG020 PM02 VG010
  let C030 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG020) (Nat.mul PL2 PPG010))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2))) NZ030 160000000000 e2'
  let NZ031 := lin2 PM01 VG021 PM02 VG011
  let C031 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG021) (Nat.mul PL2 PPG011))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 2) (Nat.mul MT02 4))) NZ031 320000000000 e2'
  let NZ032 := lin2 PM01 VG022 PM02 VG012
  let C032 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG022) (Nat.mul PL2 PPG012))) (Nat.mul 400000000 (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2))) NZ032 160000000000 e2'
  let NZ040 := lin1 PM02 VG020
  let C040 := rnd (Nat.mul 100 (Nat.mul PL2 PPG020)) (Nat.mul 400000000 (Nat.mul MT02 1)) NZ040 40000000000 e2'
  let NZ041 := lin1 PM02 VG021
  let C041 := rnd (Nat.mul 100 (Nat.mul PL2 PPG021)) (Nat.mul 400000000 (Nat.mul MT02 2)) NZ041 80000000000 e2'
  let NZ042 := lin1 PM02 VG022
  let C042 := rnd (Nat.mul 100 (Nat.mul PL2 PPG022)) (Nat.mul 400000000 (Nat.mul MT02 1)) NZ042 40000000000 e2'
  let NZ100 := lin2 PM00 VG100 PM10 VG000
  let C100 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG100) (Nat.mul PL0 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 1) (Nat.mul MT10 1))) NZ100 80000000000 e2'
  let NZ101 := lin2 PM00 VG101 PM10 VG001
  let C101 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG101) (Nat.mul PL0 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 2) (Nat.mul MT10 2))) NZ101 160000000000 e2'
  let NZ102 := lin2 PM00 VG102 PM10 VG002
  let C102 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG102) (Nat.mul PL0 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.mul MT00 1) (Nat.mul MT10 1))) NZ102 80000000000 e2'
  let NZ110 := lin4 PM00 VG110 PM01 VG100 PM10 VG010 PM11 VG000
  let C110 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG110) (Nat.mul PL1 PPG100)) (Nat.mul PL0 PPG010)) (Nat.mul PL1 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1)) (Nat.mul MT10 2)) (Nat.mul MT11 1))) NZ110 320000000000 e2'
  let NZ111 := lin4 PM00 VG111 PM01 VG101 PM10 VG011 PM11 VG001
  let C111 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG111) (Nat.mul PL1 PPG101)) (Nat.mul PL0 PPG011)) (Nat.mul PL1 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 4) (Nat.mul MT01 2)) (Nat.mul MT10 4)) (Nat.mul MT11 2))) NZ111 640000000000 e2'
  let NZ112 := lin4 PM00 VG112 PM01 VG102 PM10 VG012 PM11 VG002
  let C112 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG112) (Nat.mul PL1 PPG102)) (Nat.mul PL0 PPG012)) (Nat.mul PL1 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 1)) (Nat.mul MT10 2)) (Nat.mul MT11 1))) NZ112 320000000000 e2'
  let NZ120 := lin6 PM00 VG120 PM01 VG110 PM02 VG100 PM10 VG020 PM11 VG010 PM12 VG000
  let C120 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG120) (Nat.mul PL1 PPG110)) (Nat.mul PL2 PPG100)) (Nat.mul PL0 PPG020)) (Nat.mul PL1 PPG010)) (Nat.mul PL2 PPG000))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1)) (Nat.mul MT10 1)) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ120 480000000000 e2'
  let NZ121 := lin6 PM00 VG121 PM01 VG111 PM02 VG101 PM10 VG021 PM11 VG011 PM12 VG001
  let C121 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG121) (Nat.mul PL1 PPG111)) (Nat.mul PL2 PPG101)) (Nat.mul PL0 PPG021)) (Nat.mul PL1 PPG011)) (Nat.mul PL2 PPG001))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 2) (Nat.mul MT01 4)) (Nat.mul MT02 2)) (Nat.mul MT10 2)) (Nat.mul MT11 4)) (Nat.mul MT12 2))) NZ121 960000000000 e2'
  let NZ122 := lin6 PM00 VG122 PM01 VG112 PM02 VG102 PM10 VG022 PM11 VG012 PM12 VG002
  let C122 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul PL0 PPG122) (Nat.mul PL1 PPG112)) (Nat.mul PL2 PPG102)) (Nat.mul PL0 PPG022)) (Nat.mul PL1 PPG012)) (Nat.mul PL2 PPG002))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul MT00 1) (Nat.mul MT01 2)) (Nat.mul MT02 1)) (Nat.mul MT10 1)) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ122 480000000000 e2'
  let NZ130 := lin4 PM01 VG120 PM02 VG110 PM11 VG020 PM12 VG010
  let C130 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG120) (Nat.mul PL2 PPG110)) (Nat.mul PL1 PPG020)) (Nat.mul PL2 PPG010))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2)) (Nat.mul MT11 1)) (Nat.mul MT12 2))) NZ130 320000000000 e2'
  let NZ131 := lin4 PM01 VG121 PM02 VG111 PM11 VG021 PM12 VG011
  let C131 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG121) (Nat.mul PL2 PPG111)) (Nat.mul PL1 PPG021)) (Nat.mul PL2 PPG011))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 2) (Nat.mul MT02 4)) (Nat.mul MT11 2)) (Nat.mul MT12 4))) NZ131 640000000000 e2'
  let NZ132 := lin4 PM01 VG122 PM02 VG112 PM11 VG022 PM12 VG012
  let C132 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.add (Nat.mul PL1 PPG122) (Nat.mul PL2 PPG112)) (Nat.mul PL1 PPG022)) (Nat.mul PL2 PPG012))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.add (Nat.mul MT01 1) (Nat.mul MT02 2)) (Nat.mul MT11 1)) (Nat.mul MT12 2))) NZ132 320000000000 e2'
  let NZ140 := lin2 PM02 VG120 PM12 VG020
  let C140 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG120) (Nat.mul PL2 PPG020))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 1) (Nat.mul MT12 1))) NZ140 80000000000 e2'
  let NZ141 := lin2 PM02 VG121 PM12 VG021
  let C141 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG121) (Nat.mul PL2 PPG021))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 2) (Nat.mul MT12 2))) NZ141 160000000000 e2'
  let NZ142 := lin2 PM02 VG122 PM12 VG022
  let C142 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL2 PPG122) (Nat.mul PL2 PPG022))) (Nat.mul 400000000 (Nat.add (Nat.mul MT02 1) (Nat.mul MT12 1))) NZ142 80000000000 e2'
  let NZ200 := lin1 PM10 VG100
  let C200 := rnd (Nat.mul 100 (Nat.mul PL0 PPG100)) (Nat.mul 400000000 (Nat.mul MT10 1)) NZ200 40000000000 e2'
  let NZ201 := lin1 PM10 VG101
  let C201 := rnd (Nat.mul 100 (Nat.mul PL0 PPG101)) (Nat.mul 400000000 (Nat.mul MT10 2)) NZ201 80000000000 e2'
  let NZ202 := lin1 PM10 VG102
  let C202 := rnd (Nat.mul 100 (Nat.mul PL0 PPG102)) (Nat.mul 400000000 (Nat.mul MT10 1)) NZ202 40000000000 e2'
  let NZ210 := lin2 PM10 VG110 PM11 VG100
  let C210 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG110) (Nat.mul PL1 PPG100))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 1))) NZ210 160000000000 e2'
  let NZ211 := lin2 PM10 VG111 PM11 VG101
  let C211 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG111) (Nat.mul PL1 PPG101))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 4) (Nat.mul MT11 2))) NZ211 320000000000 e2'
  let NZ212 := lin2 PM10 VG112 PM11 VG102
  let C212 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL0 PPG112) (Nat.mul PL1 PPG102))) (Nat.mul 400000000 (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 1))) NZ212 160000000000 e2'
  let NZ220 := lin3 PM10 VG120 PM11 VG110 PM12 VG100
  let C220 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG120) (Nat.mul PL1 PPG110)) (Nat.mul PL2 PPG100))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 1) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ220 240000000000 e2'
  let NZ221 := lin3 PM10 VG121 PM11 VG111 PM12 VG101
  let C221 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG121) (Nat.mul PL1 PPG111)) (Nat.mul PL2 PPG101))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 2) (Nat.mul MT11 4)) (Nat.mul MT12 2))) NZ221 480000000000 e2'
  let NZ222 := lin3 PM10 VG122 PM11 VG112 PM12 VG102
  let C222 := rnd (Nat.mul 100 (Nat.add (Nat.add (Nat.mul PL0 PPG122) (Nat.mul PL1 PPG112)) (Nat.mul PL2 PPG102))) (Nat.mul 400000000 (Nat.add (Nat.add (Nat.mul MT10 1) (Nat.mul MT11 2)) (Nat.mul MT12 1))) NZ222 240000000000 e2'
  let NZ230 := lin2 PM11 VG120 PM12 VG110
  let C230 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG120) (Nat.mul PL2 PPG110))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 1) (Nat.mul MT12 2))) NZ230 160000000000 e2'
  let NZ231 := lin2 PM11 VG121 PM12 VG111
  let C231 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG121) (Nat.mul PL2 PPG111))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 2) (Nat.mul MT12 4))) NZ231 320000000000 e2'
  let NZ232 := lin2 PM11 VG122 PM12 VG112
  let C232 := rnd (Nat.mul 100 (Nat.add (Nat.mul PL1 PPG122) (Nat.mul PL2 PPG112))) (Nat.mul 400000000 (Nat.add (Nat.mul MT11 1) (Nat.mul MT12 2))) NZ232 160000000000 e2'
  let NZ240 := lin1 PM12 VG120
  let C240 := rnd (Nat.mul 100 (Nat.mul PL2 PPG120)) (Nat.mul 400000000 (Nat.mul MT12 1)) NZ240 40000000000 e2'
  let NZ241 := lin1 PM12 VG121
  let C241 := rnd (Nat.mul 100 (Nat.mul PL2 PPG121)) (Nat.mul 400000000 (Nat.mul MT12 2)) NZ241 80000000000 e2'
  let NZ242 := lin1 PM12 VG122
  let C242 := rnd (Nat.mul 100 (Nat.mul PL2 PPG122)) (Nat.mul 400000000 (Nat.mul MT12 1)) NZ242 40000000000 e2'

  C000 && C001 && C002 && C010 && C011 && C012 && C020 && C021 && C022 && C030 && C031 && C032 && C040 && C041 && C042 && C100 && C101 && C102 && C110 && C111 && C112 && C120 && C121 && C122 && C130 && C131 && C132 && C140 && C141 && C142 && C200 && C201 && C202 && C210 && C211 && C212 && C220 && C221 && C222 && C230 && C231 && C232 && C240 && C241 && C242


def trial := trialWith rnd

theorem trial_eq : trial = Ultra.trial := by
  rw [trial,rnd_eq]
  rfl

def leafTest (E : Endpoint) (T : Packed) (V A : Nat) (p : P5) (l h d t : Nat) : Bool :=
  let e := em0 (choose (Nat.sub (Nat.add 100 (Nat.add V l)) (Nat.add t 1)) T.first T.rest) p
  let p0 := Nat.max E.pmin (Nat.add 100 (Nat.add V l))
  let p1 := Nat.max E.pmin (Nat.add 100 (Nat.add V h))
  trial V A l h d t (Nat.blt (Nat.add V l) E.lowT) (Hf E p0) (Hf E p1) E.e1 E.e2 E.pmin e

theorem leaf_eq : leafTest = Ultra.leafTest := by
  funext E T V A p l h d t
  unfold leafTest Ultra.leafTest
  rw [trial_eq]

def blk (E : Endpoint) (T : Packed) (_k V A : Nat) (p : P5) :=
  blkAux (leafTest E T V A p)

/-- All `w`-pieces (consecutive breakpoints), each with `d ∈ [0, 1]`. -/
def pieces (E : Endpoint) (T : Packed) (k V A : Nat) (p : P5) : List Nat → Bool
  | a :: b :: rest => blk E T k V A p 17 a b 0 100 && pieces E T k V A p (b :: rest)
  | _ => true



def pointCheck (E : Endpoint) (T : Packed) (s : Nat) (p : P5) :=
  pieces E T 0 s p.h0 p (bpts E s)

theorem pieces_eq (E : Endpoint) (T : Packed) (k V A : Nat) (p : P5) (xs : List Nat) :
    pieces E T k V A p xs = Ultra.pieces E T k V A p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [pieces,Ultra.pieces,ih]
      unfold blk Ultra.blk
      rw [leaf_eq]

theorem yes {E : Endpoint} {T : Packed} {s : Nat} {p : P5}
    (h : pointCheck E T s p = true) : Ultra.pointCheck E T s p = true := by
  unfold pointCheck at h
  rw [pieces_eq] at h
  exact h

end Reservations.Exterior.CertKernel.Ultra.Quick
#print axioms Reservations.Exterior.CertKernel.Ultra.Quick.yes
