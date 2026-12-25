import Reservations.TransferSeparateRates

/-!
# Walsh certificates for the eight double-panel tests

The indices use the six binary coordinates c, f, h, k, w, t in
increasing order. A term with a possibly nonzero conditional mean
must have a nonnegative coefficient. The finite checks use integer
numerators throughout, with the constant term 2048 corresponding
to 1/16 of the sixteen-orientation sum.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}

inductive Atom where
  | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r31 | r32 | r48 | r51 | r61 | r62

def Atom.row {V : Type} [Add V] (R : Rows V) : Atom → V
  | .r1 => R.c
  | .r2 => R.f
  | .r3 => R.c+R.f
  | .r4 => R.h
  | .r5 => R.c+R.h
  | .r6 => R.f+R.h
  | .r7 => R.c+R.f+R.h
  | .r8 => R.k
  | .r9 => R.c+R.k
  | .r10 => R.f+R.k
  | .r11 => R.c+R.f+R.k
  | .r12 => R.h+R.k
  | .r13 => R.c+R.h+R.k
  | .r14 => R.f+R.h+R.k
  | .r15 => R.c+R.f+R.h+R.k
  | .r16 => R.w
  | .r17 => R.w+(R.c)
  | .r18 => R.w+(R.f)
  | .r19 => R.w+(R.c+R.f)
  | .r20 => R.w+(R.h)
  | .r21 => R.w+(R.c+R.h)
  | .r22 => R.w+(R.f+R.h)
  | .r23 => R.w+(R.c+R.f+R.h)
  | .r24 => R.w+(R.k)
  | .r25 => R.w+(R.c+R.k)
  | .r26 => R.w+(R.f+R.k)
  | .r27 => R.w+(R.c+R.f+R.k)
  | .r28 => R.w+(R.h+R.k)
  | .r31 => R.w+(R.c+R.f+R.h+R.k)
  | .r32 => R.t
  | .r48 => R.w+R.t
  | .r51 => R.w+R.t+(R.c+R.f)
  | .r61 => R.w+R.t+(R.c+R.h+R.k)
  | .r62 => R.w+R.t+(R.f+R.h+R.k)

def Atom.zero : Atom → Bool
  | .r1 => true
  | .r2 => true
  | .r3 => true
  | .r4 => true
  | .r5 => true
  | .r6 => true
  | .r7 => true
  | .r8 => true
  | .r9 => true
  | .r10 => true
  | .r11 => true
  | .r12 => true
  | .r13 => true
  | .r14 => true
  | .r15 => true
  | .r16 => true
  | .r17 => true
  | .r18 => true
  | .r19 => true
  | .r20 => true
  | .r21 => false
  | .r22 => false
  | .r23 => false
  | .r24 => true
  | .r25 => false
  | .r26 => false
  | .r27 => false
  | .r28 => false
  | .r31 => false
  | .r32 => true
  | .r48 => true
  | .r51 => false
  | .r61 => false
  | .r62 => false

abbrev Witness := List (ℤ × Atom)

def Witness.allowed (d : Witness) : Bool := d.all fun a => a.2.zero || 0 ≤ a.1

def cost (R : Rows F) : Witness → ℤ
  | [] => 2048
  | (c,r)::d => 4*c * sign (r.row R) + cost R d

def bet (R : Rows F) (g : Group) (d : Witness) (m : Mode) :=
  !aligned m R || decide (cost R d ≤ sixteen g.rate m R)

def test (g : Group) (d : Witness) (c f h k w t : F) : Bool :=
  let R : Rows F := ⟨c,f,h,k,w,t⟩
  bet R g d .free && bet R g d .left && bet R g d .right

def recipe : Group → Witness
  | .c => [(56,.r1), (56,.r2), (200,.r3), (256,.r4), (16,.r5),
    (-280,.r6), (88,.r8), (-312,.r9), (-16,.r10), (-168,.r11),
    (-40,.r12), (16,.r13), (16,.r14), (-768,.r16), (-72,.r17),
    (-72,.r18), (-240,.r20), (-104,.r24), (-216,.r19), (296,.r22),
    (16,.r23), (296,.r25), (152,.r27), (56,.r28), (16,.r31)]
  | .b3100 => [(24,.r3), (472,.r4), (326,.r5), (152,.r7), (570,.r8),
    (-64,.r9), (296,.r10), (216,.r11), (-232,.r12), (-30,.r13),
    (-64,.r14), (-192,.r15), (-1088,.r16), (128,.r32), (128,.r48),
    (-94,.r17), (-128,.r18), (-158,.r20), (-192,.r24), (-536,.r19),
    (232,.r22), (198,.r25), (6,.r28)]
  | .b3101 => [(-92,.r1), (-102,.r2), (446,.r4), (258,.r5), (-92,.r6),
    (116,.r7), (180,.r8), (-436,.r9), (-86,.r10), (-130,.r11),
    (2,.r13), (12,.r14), (30,.r15), (-918,.r16), (128,.r32),
    (170,.r48), (-130,.r17), (-130,.r18), (-192,.r20), (-366,.r19),
    (232,.r22), (384,.r25), (152,.r26), (192,.r27), (40,.r28),
    (42,.r51), (42,.r61), (42,.r62)]
  | .b3111 => [(-94,.r1), (-54,.r2), (118,.r4), (-64,.r5), (-315,.r6),
    (-133,.r7), (611,.r8), (-114,.r9), (177,.r10), (310,.r11),
    (25,.r13), (15,.r14), (-951,.r16), (-34,.r17), (-74,.r18),
    (-39,.r20), (-291,.r24), (-399,.r19), (261,.r22), (212,.r23),
    (291,.r25)]
  | .b3300 => [(345,.r4), (217,.r5), (-115,.r6), (43,.r7), (302,.r8),
    (-174,.r9), (158,.r10), (-30,.r12), (-855,.r16), (92,.r32),
    (174,.r48), (-233,.r17), (-233,.r18), (-2,.r20), (-146,.r24),
    (-281,.r19), (272,.r22), (208,.r23), (272,.r25), (64,.r27),
    (110,.r28), (48,.r31), (82,.r51), (82,.r61), (82,.r62)]
  | .b3301 => [(59,.r2), (217,.r4), (82,.r5), (-268,.r6), (275,.r8),
    (-164,.r9), (256,.r10), (-145,.r12), (-919,.r16), (83,.r32),
    (147,.r48), (-146,.r17), (-216,.r18), (-23,.r20), (-319,.r19),
    (324,.r22), (99,.r23), (383,.r25), (192,.r27), (191,.r28),
    (64,.r51), (64,.r61), (64,.r62)]
  | .b3310 => [(34,.r1), (320,.r2), (286,.r3), (94,.r4), (124,.r7),
    (286,.r8), (-98,.r9), (158,.r10), (30,.r13), (-768,.r16),
    (128,.r48), (-162,.r17), (-418,.r18), (-162,.r24), (-482,.r19),
    (64,.r21), (94,.r22), (320,.r25), (34,.r26), (94,.r27),
    (60,.r28), (30,.r31), (128,.r51), (128,.r61), (128,.r62)]
  | .b3311 => [(32,.r2), (287,.r4), (128,.r5), (-95,.r6), (319,.r8),
    (-128,.r9), (191,.r10), (-865,.r16), (127,.r48), (-192,.r17),
    (-288,.r18), (-31,.r20), (-192,.r24), (-257,.r19), (289,.r22),
    (192,.r23), (321,.r25), (127,.r27), (65,.r28), (63,.r31),
    (127,.r51), (127,.r61), (127,.r62)]

theorem recipe_allowed (g : Group) : Witness.allowed (recipe g) = true := by
  cases g <;> decide +kernel

end Reservations.Selection.System.Transfer.Separate
