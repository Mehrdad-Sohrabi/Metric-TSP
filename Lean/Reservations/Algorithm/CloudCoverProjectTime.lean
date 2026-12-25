import CloudCoverProject
import CloudCoverAgendaTime

/-! Projecting all copies onto all nodes is polynomial, with no
iteration over subsets of a child set. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev childEnc := encPair encNat addrEnc
abbrev layerEnc := encPair encNat (encPair (encList childEnc) (encList pairEnc))
abbrev wireEnc := encPair pairEnc (encPair pairEnc pairEnc)
abbrev plansEnc := encPair (encList layerEnc) (encPair (encList wireEnc) addrEnc)
abbrev queryEnc := encPair plansEnc ratListEnc

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem locate_time :
    ComputableInPolyTime (fun p : Layer × ℕ => locate p.1 p.2)
      (encPair layerEnc encNat) encNat := by
  have hf := fst layerEnc encNat
  have hx := snd layerEnc encNat
  have test := contains (snd encNat childEnc).snd' (fst encNat childEnc)
  have hl := filterWith test hx hf.snd'.fst'
  have hv := (ComputableInPolyTime.map (fst encNat addrEnc)).comp hl
  exact listGetDWithInput hv (const 0) 0

theorem permitted_time :
    ComputableInPolyTime (fun p : Layer × Pair => permitted p.1 p.2)
      (encPair layerEnc pairEnc) encBool := by
  have hf := fst layerEnc pairEnc
  have ht := snd layerEnc pairEnc
  have eq := beq hf.fst' ht.snd'
  exact ComputableInPolyTime.ite (beq ht.fst' (const 0)) (const true)
    (ComputableInPolyTime.ite (beq ht.fst' (const 1)) (bool_not.comp eq) eq)

theorem project_time :
    ComputableInPolyTime (fun p : Layer × Wire => project p.1 p.2)
      (encPair layerEnc wireEnc) arcEnc := by
  have hf := fst layerEnc wireEnc
  have hw := snd layerEnc wireEnc
  have hk := permitted_time.comp (hf.prod hw.snd'.fst')
  have head := locate_time.comp (hf.prod hw.snd'.snd'.fst')
  have tail := locate_time.comp (hf.prod hw.snd'.snd'.snd')
  have test := bool_and' hk (bool_not.comp (beq head (const 0)))
  exact hw.fst'.fst'.prod (ComputableInPolyTime.ite test (head.prod tail) (const (0,0)))

theorem expand_time : ComputableInPolyTime expand plansEnc scheduleEnc := by
  have hl := fst (encList layerEnc) (encPair (encList wireEnc) addrEnc)
  have hb := snd (encList layerEnc) (encPair (encList wireEnc) addrEnc)
  have hc := (ComputableInPolyTime.map (fst pairEnc (encPair pairEnc pairEnc))).comp hb.fst'
  have hw := fst (encList wireEnc) layerEnc
  have hf := snd (encList wireEnc) layerEnc
  have child := (ComputableInPolyTime.map (fst encNat addrEnc)).comp hf.snd'.fst'
  have projected := mapWith project_time hf hw
  have fields := hf.fst'.prod (child.prod (hf.snd'.snd'.prod projected))
  exact (hc.prod hb.snd').prod (mapWith fields hb.fst' hl)

theorem cover_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (cover solve) queryEnc ratListEnc :=
  (compute_time h).comp ((expand_time.comp (fst plansEnc ratListEnc)).prod (snd plansEnc ratListEnc))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.cover_time
