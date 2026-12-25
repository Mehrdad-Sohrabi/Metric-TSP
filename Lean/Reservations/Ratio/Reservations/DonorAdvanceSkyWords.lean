import Reservations.DonorAdvanceSkyPair

/-! # §13. Verify every inequality on a represented path of length at most four -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge UpperPanel
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k l i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)
variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include reg hh hg

theorem ordinary (w : SheetsRich Z raw M)
    (a : Adj Z j k) (hp : Z j = .single p)
    (hq : Z k = .single q) (E : Edge p q i b) (rp : D.Represented (row p))
    (rq : D.Represented (row q)) (o : Ordinary p q i) (lo : low p)
    (ds : twice D (row p) ∨ twice D (row q)) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have x := below hp lo
  rcases (E.flip.regular_main reg hh o.flip).eq_or_lt with h|l
  · by_cases d : twice D (row q)
    · exact mixed reg hh hg a hp hq E o rp lo h.symm d w
    have y := absent hq (fun g => d g.2.1)
    have tw := ds.resolve_right d
    by_cases mate : paired p
    · have z := Adaptive.MatePay.mixed_paid reg hh hp hq a E o d rq ⟨lo,mate⟩ h.symm tw w
      have v := Adaptive.Model.absent hp (fun g => g.2.2 mate)
      have u := Adaptive.Model.absent hq (fun g => d g.2.1)
      exact ⟨carry x y (Adaptive.Model.carry reg hh v u z.1),
        carry y x (Adaptive.Model.carry reg hh u v z.2)⟩
    have z := Adaptive.Model.mixed_one reg hh a hp hq E o d rq h.symm w ⟨lo,tw,mate⟩
    exact ⟨carry x y z.1,carry y x z.2⟩
  have y := below hq l
  rcases ds with tw|tw
  · have z := Adaptive.Model.low_paid reg hh hg w a hp hq E rq o lo l tw
    exact ⟨carry x y z.1,carry y x z.2⟩
  have z := Adaptive.Model.low_paid reg hh hg w a.symm hq hp E.flip rp o.flip l lo tw
  exact ⟨carry x y z.2,carry y x z.1⟩

theorem ordinary_paid (w : SheetsRich Z raw M)
    (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (E : Edge p q i b) (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (o : Ordinary p q i) :
    Due Z (cost Z raw) (select Z M) j k i b := by
  by_cases ds : twice D (row p) ∨ twice D (row q)
  · rcases (E.regular_main reg hh o).eq_or_lt with hi|lo
    · have l : low q := (E.flip.regular_main reg hh o.flip).lt_of_ne
        (fun g => E.not_both reg hh hi.symm g.symm)
      exact (ordinary reg hh hg w a.symm hq hp E.flip rq rp o.flip l ds.symm).2
    exact (ordinary reg hh hg w a hp hq E rp rq o lo ds).1
  push Not at ds
  apply carry (absent hp (fun g => ds.1 g.2.1)) (absent hq (fun g => ds.2 g.2.1))
  apply Adaptive.Model.carry reg hh (Adaptive.Model.absent hp (fun g => ds.1 g.2.1))
    (Adaptive.Model.absent hq (fun g => ds.2 g.2.1))
  apply (Adaptive.MatePay.compare ..).trans
  exact Adaptive.carry (Adaptive.unchanged hp (fun g => ds.1 g.2.1))
    (Adaptive.unchanged hq (fun g => ds.2 g.2.1))
    ((HighRebate.old ..).trans ((Turning.versus ..).trans
      (RSingle.rich_price reg hh a hp hq E w o ds.1 ds.2 rp rq)))

theorem additional (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (w : SheetsRich Z raw M)
    (u : LocalMenus Z (Adaptive.Model.count Z raw) (Adaptive.Model.select Z M))
    (v : LocalMenus Z (Adaptive.Model.count Z raw) (select Z M)) :
    (v.localData reg hh).Additional (cost Z raw) := by
  intro j k i b a e p q hp hq rp rq ne
  have E := edge reg hh a p q e
  have paid : Due Z (cost Z raw) (select Z M) j k i b := by
    by_cases t : q.i = i
    · exact (pair reg hh w v a e hp hq rq t u rp (sel j p hp)).1
    by_cases y : p.i = i
    · exact (pair reg hh w v a.symm E.flip.slot hq hp rp y u rq (sel k q hq)).2
    exact ordinary_paid reg hh hg w a hp hq E rp rq ⟨y,t,ne⟩
  change _ ≤ ((LocalMenus.picks (D:=D) (select Z M) j k).side.port.weight
    (LocalMenus.picks (D:=D) (select Z M) k j).side.port:ℝ)
  rw [LocalMenus.picks,LocalMenus.picks,E.label,E.flip.label]
  exact paid

theorem words (rest : D.ChildRestriction) (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (ma : Adaptive.Model.matched Z raw) (mb : matched Z raw) :
    Words Z (enlarged Z (Isolated.revise Z raw)) := by
  obtain ⟨w,extra⟩ := Classical.choose_spec (rich_exists reg hh sel)
  let M := Classical.choose (rich_exists reg hh sel)
  have u : LocalMenus Z (Adaptive.Model.count Z raw) (Adaptive.Model.select Z M) :=
    Adaptive.Model.local_menus reg hh ma
      (RSingle.rich_menus reg hh (w.book reg hh) w extra)
  have v : LocalMenus Z (Adaptive.Model.count Z raw) (select Z M) := menus reg hh mb sel u
  have z := words_with_rebates (splits reg hh hg rest pre ma mb)
    ((v.localData reg hh).rebated (cost Z raw) reg hh hg (fun a => cover reg hh a)
      (v.aligned reg hh) (additional reg hh hg sel w u v))
  have ve {j k} (a : Adj Z j k) (u : J → ℕ) :
      vertex (enlarged Z (Isolated.revise Z (Adaptive.Model.count Z raw))) u j =
      vertex (enlarged Z (Isolated.revise Z raw)) u j := by
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    have eq := Adaptive.Model.room reg hh a hp off (sel j p hp)
    simp only [vertex,PathHall.room,eq]
  refine ⟨enlarged_nn _ _,?_,?_,?_⟩
  · intro u hu a b ab ha hb
    simpa only [ve ab,ve ab.symm] using z.two u hu ab ha hb
  · intro u hu a b c ab bc ac ha hb hc
    simpa only [ve ab,ve bc,ve bc.symm] using z.three u hu ab bc ac ha hb hc
  · intro u hu a b c d ab bc cd ac bd ha hb hc hd
    simpa only [ve ab,ve bc,ve cd,ve cd.symm] using z.four u hu ab bc cd ac bd ha hb hc hd


end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher.words
