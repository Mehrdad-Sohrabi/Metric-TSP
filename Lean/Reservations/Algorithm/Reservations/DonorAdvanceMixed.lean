import Reservations.DonorAdvanceMateLowerPrice
import Reservations.DonorAdvanceMateQuote

/-! # §13. The common layout reduces the path tests to low/high ordinary edges

The sole remaining local check concerns an ordinary incidence with
different levels and a doubled high residual. All low/low
incidences, including the independent ones, are discharged here.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity LocalBits Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)


namespace Adaptive.Model

def Mixed (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) → Ordinary p q i → low p → high q →
      twice D (row q) →
      Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b

def Test (reg : D.Regular) (hh : D.Distinct)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) : Prop :=
  Mixed Z raw (Classical.choose (rich_exists reg hh sel))

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include reg hh hg

theorem low_paid (w : SheetsRich Z raw M)
    (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (E : Edge p q i b) (rq : D.Represented (row q)) (o : Ordinary p q i)
    (lo : low p) (lq : low q) (tw : twice D (row p)) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have one := RDouble.no_double_low hg reg hh E o lo lq tw
  by_cases t : paired p
  · have z := MatePay.paid reg hh hp hq E o one rq ⟨lo,t⟩ lq tw w a
    have v := absent hp (fun g => g.2.2 t)
    have u := absent hq (fun g => one g.2.1)
    exact ⟨carry reg hh v u z.1,carry reg hh u v z.2⟩
  exact unpaired_paid reg hh a hp hq E o one rq lq w ⟨lo,tw,t⟩ hg

theorem ordinary (w : SheetsRich Z raw M) (r : Mixed Z raw M)
    (a : Adj Z j k) (hp : Z j = .single p)
    (hq : Z k = .single q) (E : Edge p q i b) (rp : D.Represented (row p))
    (rq : D.Represented (row q)) (o : Ordinary p q i) (lo : low p)
    (ds : twice D (row p) ∨ twice D (row q)) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  rcases (E.flip.regular_main reg hh o.flip).eq_or_lt with h|l
  · by_cases d : twice D (row q)
    · exact r a E.slot p q hp hq rp rq o lo h.symm d
    have tw := ds.resolve_right d
    by_cases pair : paired p
    · have z := MatePay.mixed_paid reg hh hp hq a E o d rq ⟨lo,pair⟩ h.symm tw w
      have v := absent hp (fun g => g.2.2 pair)
      have u := absent hq (fun g => d g.2.1)
      exact ⟨carry reg hh v u z.1,carry reg hh u v z.2⟩
    exact mixed_one reg hh a hp hq E o d rq h.symm w ⟨lo,tw,pair⟩
  rcases ds with tw|tw
  · exact low_paid reg hh hg w a hp hq E rq o lo l tw
  exact (low_paid reg hh hg w a.symm hq hp E.flip rp o.flip l lo tw).symm

theorem ordinary_paid (w : SheetsRich Z raw M) (r : Mixed Z raw M)
    (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (E : Edge p q i b) (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (o : Ordinary p q i) :
    Due Z (cost Z raw) (select Z M) j k i b := by
  by_cases ds : twice D (row p) ∨ twice D (row q)
  · rcases (E.regular_main reg hh o).eq_or_lt with hi|lo
    · have l : low q := (E.flip.regular_main reg hh o.flip).lt_of_ne
        (fun g => E.not_both reg hh hi.symm g.symm)
      exact (ordinary reg hh hg w r a.symm hq hp E.flip rq rp o.flip l ds.symm).2
    exact (ordinary reg hh hg w r a hp hq E rp rq o lo ds).1
  push Not at ds

  apply carry reg hh (absent hp (fun g => ds.1 g.2.1)) (absent hq (fun g => ds.2 g.2.1))
  apply (MatePay.compare ..).trans
  exact Adaptive.carry (Adaptive.unchanged hp (fun g => ds.1 g.2.1))
    (Adaptive.unchanged hq (fun g => ds.2 g.2.1))
    ((HighRebate.old ..).trans ((Turning.versus ..).trans
      (RSingle.rich_price reg hh a hp hq E w o ds.1 ds.2 rp rq)))

theorem additional (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (w : SheetsRich Z raw M) (r : Mixed Z raw M)
    (v : LocalMenus Z (count Z raw) (select Z M)) :
    (v.localData reg hh).Additional (cost Z raw) := by
  intro j k i b a e p q hp hq rp rq ne
  have E := edge reg hh a p q e
  have paid : Due Z (cost Z raw) (select Z M) j k i b := by
    by_cases t : q.i = i
    · exact (pair reg hh w v a e hp hq rp rq t (sel j p hp)).1
    by_cases u : p.i = i
    · exact (pair reg hh w v a.symm E.flip.slot hq hp rq rp u (sel k q hq)).2
    exact ordinary_paid reg hh hg w r a hp hq E rp rq ⟨u,t,ne⟩
  change _ ≤ ((LocalMenus.picks (D:=D) (select Z M) j k).side.port.weight
    (LocalMenus.picks (D:=D) (select Z M) k j).side.port:ℝ)
  rw [LocalMenus.picks,LocalMenus.picks,E.label,E.flip.label]
  exact paid


omit hg in
theorem room (a : Adj Z j k) (hp : Z j = .single p) (off : ¬D.pairedChild j)
    (sel : Pick Z p (raw j)) (C : Bool) :
    enlarged Z (Isolated.revise Z (count Z raw)) j C =
    enlarged Z (Isolated.revise Z raw) j C := by
  by_cases h : hasEntry Z j
  · simp only [enlarged,surplus,TwoFlows.reserved,local_single _ p hp,hp,Isolated.revise,count,
      ite_eq_left h]
  refine Eq.trans ?_ (Adaptive.room reg hh a hp off sel C)
  simp only [enlarged,surplus,TwoFlows.reserved,local_single _ p hp,hp,unchanged reg hh h]

theorem Test.words (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (mat : matched Z raw) (c : Test reg hh sel) : Words Z (enlarged Z (Isolated.revise Z raw)) := by
  obtain ⟨w,extra⟩ := Classical.choose_spec (rich_exists reg hh sel)
  have v : LocalMenus Z (count Z raw) (select Z (Classical.choose (rich_exists reg hh sel))) :=
    local_menus reg hh mat (RSingle.rich_menus reg hh (w.book reg hh) w extra)
  have z := words_with_rebates (splits reg hh hg pre mat)
    ((v.localData reg hh).rebated (cost Z raw) reg hh hg (fun a => cover reg hh a)
      (v.aligned reg hh) (additional reg hh hg sel w c v))
  have ve {j k} (a : Adj Z j k) (u : J → ℕ) :
      vertex (enlarged Z (Isolated.revise Z (count Z raw))) u j =
      vertex (enlarged Z (Isolated.revise Z raw)) u j := by
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    have eq := room reg hh a hp off (sel j p hp)
    simp only [vertex,PathHall.room,eq]
  refine ⟨enlarged_nn _ _,?_,?_,?_⟩
  · intro u hu a b ab ha hb
    simpa only [ve ab,ve ab.symm] using z.two u hu ab ha hb
  · intro u hu a b c ab bc ac ha hb hc
    simpa only [ve ab,ve bc,ve bc.symm] using z.three u hu ab bc ac ha hb hc
  · intro u hu a b c d ab bc cd ac bd ha hb hc hd
    simpa only [ve ab,ve bc,ve cd,ve cd.symm] using z.four u hu ab bc cd ac bd ha hb hc hd

end Adaptive.Model
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.Test.words
