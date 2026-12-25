import Shift.Score

/-! # Polynomial time for the exact score and target test -/

namespace Reservations.ShiftMachine
open Column Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encRat encList encPair mu P Q u Hrho Lminus factor

theorem phase_poly : ComputableInPolyTime (fun p : ℚ × ℚ => phase p.1 p.2)
    (encPair encRat encRat) encRat := by
  have ha := fst encRat encRat
  have hs := snd encRat encRat
  exact ite_decide (rat_le' hs ha) (rat_div' hs ha) (rat_div' hs (rat_mul' ha (const mu)))

theorem stair_poly : ComputableInPolyTime stair encRat encRat :=
  rat_div' id' (const (1-1/mu))

theorem floor_zero_poly : ComputableInPolyTime (fun y : ℚ => max y 0) encRat encRat :=
  pos_poly.of_enc_eq fun q => by
    apply congrArg encRat
    by_cases h : 0 ≤ q
    · rw [pos,ite_eq_left h,max_eq_left h]
    · rw [pos,ite_eq_right h,max_eq_right (le_of_not_ge h)]

theorem clip_poly : ComputableInPolyTime clip encRat encRat :=
  floor_zero_poly.comp (rat_sub' (rat_mul' (const (1+u)) id') (const 1))

theorem window_poly : ComputableInPolyTime window encRat encRat := by
  have hw := rat_mul' (const ((mu-1-u)*(1/mu))) stair_poly
  have hd := rat_sub' (const 1) (rat_mul' (const (1+u)) id')
  exact rat_add' hw (floor_zero_poly.comp hd)

attribute [local irreducible] phase stair clip window

theorem weight_poly :
    ComputableInPolyTime (fun p : Row × ℚ => weight p.1 p.2)
      (encPair rowEnc encRat) encRat := by
  have hr := fst rowEnc encRat
  have hy := snd rowEnc encRat
  have hst := stair_poly.comp hy
  have ha := rat_mul' (const Q) (rat_mul' hr.snd'.fst' hst)
  have hb := rat_mul' (const P) (rat_mul' hr.snd'.snd'.fst' (clip_poly.comp hy))
  have hc := rat_sub' (window_poly.comp hy) (rat_mul' (const Lminus) hst)
  have hd := rat_mul' (const factor) (rat_mul' hr.snd'.snd'.snd' hc)
  exact rat_sub' (rat_add' ha hb) hd

attribute [local irreducible] weight

theorem evaluate_poly :
    ComputableInPolyTime (fun p : ℚ × Row => evaluate p.1 p.2)
      (encPair encRat rowEnc) encRat := by
  have hs := fst encRat rowEnc
  have hr := snd encRat rowEnc
  exact weight_poly.comp (hr.prod (phase_poly.comp (hr.fst'.prod hs)))

attribute [local irreducible] evaluate

theorem score_poly :
    ComputableInPolyTime (fun p : Rows × ℚ => score p.1 p.2)
      (encPair rowsEnc encRat) encRat :=
  sum_poly.comp (mapWith evaluate_poly (snd rowsEnc encRat) (fst rowsEnc encRat))

theorem limit_poly : ComputableInPolyTime limit rowsEnc encRat := by
  have hproj := (fst encRat (encPair encRat encRat)).comp
    (snd encRat (encPair encRat (encPair encRat encRat)))
  have hs := sum_poly.comp (ComputableInPolyTime.map hproj)
  exact rat_mul' (const Hrho) (rat_add' (rat_mul' (const Q) hs) (const (P * u^2 / 2)))

attribute [local irreducible] score limit

theorem allowed_poly :
    ComputableInPolyTime (fun p : Rows × ℚ => allowed p.1 p.2)
      (encPair rowsEnc encRat) encBool := by
  have hp := fst rowsEnc encRat
  have hs := snd rowsEnc encRat
  have hlist := (ComputableInPolyTime.map
    (fst encRat (encPair encRat (encPair encRat encRat)))).comp hp
  have hrange := bool_and' (rat_lt' (const 1) hs) (rat_lt' hs (const mu))
  have hnot := bool_not.comp (contains hlist hs)
  exact bool_and' (bool_and' hrange hnot) (rat_lt' score_poly (limit_poly.comp hp))

end Reservations.ShiftMachine
