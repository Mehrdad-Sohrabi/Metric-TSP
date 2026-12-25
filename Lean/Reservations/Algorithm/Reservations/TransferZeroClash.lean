import Reservations.TransferZeroTight

/-!
# A shared eligible neighbor of a tight endpoint

The opposite pivot is already reached through the mate and the
other contact. A route through the shared eligible neighbor would
therefore give three neighbors violating the separation lemma.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}

variable [Fintype I] {l : I → V × V}
    (T : ZeroData Z) (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D) (ready : T.Ready)
    {V' : Type} {R : Display V' A} {x y a c t : J}


theorem Uses.yes (h : Paths.Uses D M i b) : D.Represented (D.mark i) := by
  obtain ⟨t,d,e,f⟩ := h
  exact ⟨M,t,b,d,e,f⟩

include reg hh hg ex ready

theorem same_use (ch : Chart D M R) (h : T.tightPair j k) (top : level D j = D.ht M)
    (ja : adj D j a) (first : Paths.Uses D M a b) (hit : touched D {j} c) :
    Paths.Uses D M c b := by
  obtain ⟨e,d,q⟩ := contact reg hh top hit
  by_cases eq : d = b
  · exact eq ▸ q
  rw [bool_neP eq] at q
  exact (T.orientation reg hh hg ex ready ch h top ja first e q).elim

theorem unique_touch (ch : Chart D M R) (h : T.tightPair j k) (top : level D j = D.ht M)
    (ja : adj D j a) (first : Paths.Uses D M a b) (_x0 : zeroOwner D x) (jx : j ≠ x)
    (xa : adj D x a) (xt : level D x = D.ht M)
    (hit : touched D {j} c) (xc : adj D x c) : c = a := by
  by_contra ca
  have jc := (contact reg hh top hit).1
  have p := T.same_use reg hh hg ex ready ch h top ja first hit
  exact common ch.clean (adj_arc ch reg hh ja top).reverse (adj_arc ch reg hh xa xt).reverse
    (ch.spoke reg hh first).reverse (adj_arc ch reg hh jc top).reverse
    (adj_arc ch reg hh xc xt).reverse (ch.spoke reg hh p).reverse
    (hh.inj.ne (Ne.symm ca)) (hh.inj.ne jx) (hh.sep _ _ _) (hh.sep _ _ _)

theorem forbid_clash (ch : Chart D M R) (h : T.tightPair j k) (top : level D j = D.ht M)
    (ja : adj D j a) (first : Paths.Uses D M a b) (pos : 0 < T.room a)
    (x0 : zeroOwner D x) (jx : j ≠ x) (off : ¬adj D j x) (xa : adj D x a)
    (xt : level D x = D.ht M) (xtouch : touched D {x} t) (xr : via D M x (!b) t) : False := by
  have hz := h.1
  have hy := h.2.1
  have jk := h.2.2.1
  have kt := adj_top jk top
  have large := T.heavy reg hh hg ex ready h
  have zero {u : J} (e : adj D j u) : ¬Paths.Uses D M u (!b) := T.orientation reg hh hg ex ready ch h top ja first e
  have noA {u : J} (v : via D M u (!b) a) : False := by
    rcases v.2 with d|⟨w,e,g⟩
    · exact zero ja d
    exact pos.ne (T.path a (Uses.yes first) ⟨w,Uses.yes g,e⟩).symm
  obtain ⟨c,touch,vc⟩ := T.reaches reg hh ex ready ch hz top large (!b)
  have jc := vc.1
  have sc := T.same_use reg hh hg ex ready ch h top ja first touch
  have ca : c ≠ a := fun e => noA (e ▸ vc)
  have ck : c ≠ k := fun e => touch.1 (e.symm ▸ hy)
  have ak : a ≠ k := fun e => hy.1 (e ▸ Uses.yes first)
  have route : via D M j (!b) k := by
    obtain ⟨d,r⟩ := T.tight_reaches reg hh h (T.single_vertex reg hh hg ex ready _ hz) top
    by_cases e : d = b
    · subst d
      have bad := via_two reg hh ch hz top b
      apply False.elim
      exact bad.not_gt (two_lt_card_iff.mpr ⟨a,c,k,mem_filter.mpr ⟨mem_univ _,ja,.inl first⟩,
        mem_filter.mpr ⟨mem_univ _,jc,.inl sc⟩,mem_filter.mpr ⟨mem_univ _,r⟩,ca.symm,ak,ck⟩)
    exact bool_neP e ▸ r
  have tk : t ≠ k := fun e => xtouch.1 (e.symm ▸ hy)
  have tc : t ≠ c := by
    intro e
    subst t
    exact ca (T.unique_touch reg hh hg ex ready ch h top ja first x0 jx xa xt touch xr.1)
  have tj := hh.inj.ne (show t ≠ j from fun e => xtouch.1 (e.symm ▸ hz))
  have viaA (u : J) (ju : adj D j u) (au : a ≠ u) (tu : t ≠ u) :
      Join R (D.test (D.ht M)) (D.mark j) (D.mark u) (D.mark a) (D.value M (!b)) := by
    have xu := hh.inj.ne (show x ≠ u from fun e => off (e.symm ▸ ju))
    have nx := hh.inj.ne jx.symm
    have nt := hh.inj.ne tu
    refine ((adj_arc ch reg hh xa xt).reverse.joins (hh.inj.ne (adj_ne_self ja).symm)
      (hh.inj.ne au) nx xu).trans (((adj_arc ch reg hh xr.1 xt).joins nx xu tj nt).trans ?_)
    rcases xr.2 with d|⟨w,e,g⟩
    · exact (ch.spoke reg hh d).reverse.joins tj nt (hh.sep _ _ _).symm (hh.sep _ _ _).symm
    have wj := hh.inj.ne (show w ≠ j from fun i => hz.1 (i ▸ Uses.yes g))
    have wu := hh.inj.ne (show w ≠ u from fun i => zero ju (i ▸ g))
    exact ((adj_arc ch reg hh e (adj_top xr.1 xt)).joins tj nt wj wu).trans
      ((ch.spoke reg hh g).reverse.joins wj wu (hh.sep _ _ _).symm (hh.sep _ _ _).symm)
  exact fork ch.clean (adj_arc ch reg hh ja top) (adj_arc ch reg hh jc top) (adj_arc ch reg hh jk top)
    (hh.inj.ne ca.symm) (hh.inj.ne ck) (hh.inj.ne ak)
    ((keeps_route reg hh ch hz top vc ja ca).trans (keeps_route reg hh ch hz top route ja ak.symm).symm)
    ((viaA c jc ca.symm tc).trans (keeps_route reg hh ch hz top route jc ck.symm).symm)
    ((viaA k jk ak tk).trans (keeps_route reg hh ch hz top vc jk ck).symm)


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.forbid_clash
