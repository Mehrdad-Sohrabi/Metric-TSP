import Shift.Select
import Shift.ScoreTime

/-!
# A single deterministic polynomial-time shift selector

The list of events has length linear in the number of input rows.
Every ordered pair produces three candidates. The time certificate
also covers arbitrary row lists that did not come from a valid instance.
-/

namespace Reservations.ShiftMachine
open Column Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encRat encList encPair mu u score limit

private theorem triple {α : Type} {enc : α ↪ List Bool} {a b c : α → ℚ}
    (ha : ComputableInPolyTime a enc encRat) (hb : ComputableInPolyTime b enc encRat)
    (hc : ComputableInPolyTime c enc encRat) :
    ComputableInPolyTime (fun p => [a p,b p,c p]) enc vectorEncoding := by
  have h := ComputableInPolyTime.cons encRat
  exact h.comp (ha.prod (h.comp (hb.prod (h.comp (hc.prod (const []))))))

theorem breaks_poly : ComputableInPolyTime breaks rowEnc vectorEncoding := by
  have ha := fst encRat (encPair encRat (encPair encRat encRat))
  exact triple ha (rat_div' ha (const (1+u))) (rat_div' (rat_mul' ha (const mu)) (const (1+u)))

theorem events_poly : ComputableInPolyTime events rowsEnc vectorEncoding := by
  have hi : ComputableInPolyTime (fun p : Rows => p) rowsEnc rowsEnc := id'
  have hb := flatMapWith (breaks_poly.comp (snd rowsEnc rowEnc)) hi hi
  have h := ComputableInPolyTime.cons encRat
  exact h.comp ((const 1).prod (h.comp ((const mu).prod hb)))

private abbrev K := (Rows × ℚ) × ℚ
private abbrev E := encPair (encPair rowsEnc encRat) encRat

theorem first_poly : ComputableInPolyTime (fun p : K => first p.1.2 p.2) E encRat := by
  have hl := (fst (encPair rowsEnc encRat) encRat).snd'
  have hh := snd (encPair rowsEnc encRat) encRat
  exact rat_div' (rat_add' (rat_mul' (const 2) hl) hh) (const 3)

theorem second_poly : ComputableInPolyTime (fun p : K => second p.1.2 p.2) E encRat := by
  have hl := (fst (encPair rowsEnc encRat) encRat).snd'
  have hh := snd (encPair rowsEnc encRat) encRat
  exact rat_div' (rat_add' hl (rat_mul' (const 2) hh)) (const 3)

private theorem mid_poly {α : Type} {enc : α ↪ List Bool} {a b : α → ℚ}
    (ha : ComputableInPolyTime a enc encRat) (hb : ComputableInPolyTime b enc encRat) :
    ComputableInPolyTime (fun p => mid (a p) (b p)) enc encRat :=
  rat_div' (rat_add' ha hb) (const 2)

attribute [local irreducible] first second mid

theorem slope_poly : ComputableInPolyTime
    (fun p : K => slope (score p.1.1) p.1.2 p.2) E encRat := by
  have hrs := (fst (encPair rowsEnc encRat) encRat).fst'
  have ha := score_poly.comp (hrs.prod first_poly)
  have hb := score_poly.comp (hrs.prod second_poly)
  exact rat_div' (rat_sub' hb ha) (rat_sub' second_poly first_poly)

attribute [local irreducible] slope

theorem crossing_poly : ComputableInPolyTime
    (fun p : K => crossing (score p.1.1) (limit p.1.1) p.1.2 p.2) E encRat := by
  have hrs := (fst (encPair rowsEnc encRat) encRat).fst'
  have ha := score_poly.comp (hrs.prod first_poly)
  exact rat_add' first_poly (rat_div' (rat_sub' (limit_poly.comp hrs) ha) slope_poly)

attribute [local irreducible] crossing

theorem probes_poly : ComputableInPolyTime
    (fun p : K => probes (score p.1.1) (limit p.1.1) p.1.2 p.2) E vectorEncoding := by
  have hl := (fst (encPair rowsEnc encRat) encRat).snd'
  have hh := snd (encPair rowsEnc encRat) encRat
  exact triple (mid_poly hl hh) (mid_poly hl crossing_poly) (mid_poly crossing_poly hh)

attribute [local irreducible] events probes

theorem choices_poly : ComputableInPolyTime choices rowsEnc vectorEncoding := by
  have hp := fst rowsEnc encRat
  have hrow := flatMapWith probes_poly id' (events_poly.comp hp)
  have hall := flatMapWith hrow id' events_poly
  exact ((listAppend encRat).comp (events_poly.prod hall)).of_enc_eq fun rs => by
    simp only [Function.comp_apply, choices]

attribute [local irreducible] choices allowed

theorem select_poly : ComputableInPolyTime select rowsEnc encRat := by
  have hkeep := filterWith allowed_poly id' choices_poly
  exact (ComputableInPolyTime.headD (encA := encRat) (encL := vectorEncoding) 1).comp hkeep

def shift (p : Raw) := select (rows p)

theorem shift_poly : ComputableInPolyTime shift suppliedEncoding encRat :=
  select_poly.comp rows_poly

end Reservations.ShiftMachine
