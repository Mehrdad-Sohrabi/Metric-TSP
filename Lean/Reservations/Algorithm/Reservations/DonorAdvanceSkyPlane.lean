import Reservations.DonorAdvanceSky

/-! # §13. The F+U form cannot have an ordinary incidence

Suppress the common upper pivot, leaving X, X+S, X+R and X+D.
Writing R = Y+S = W+Z and D = S+Z, contract W. The remaining
lower slots Y,Z,S give the three nonzero sums below X, and the
four indicated rows give their translates and X itself.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)

def At (P : ResidualPair D (row q)) (p : D.SinglePair j) (i : J) (b up : Bool) : Prop :=
  if up then Adaptive.FirstAt P p i b else Adaptive.Model.AtLower P p i b

variable (e : Edge p q i b) (o : PortLaw.Ordinary p q i)
include hh e o

theorem placement (P : ResidualPair D (row q)) :
    ∃ up, At P p i b up ∨ At P.swap p i b up := by
  rcases lt_or_gt_of_ne (show D.ht p.i ≠ D.ht i from fun h => o.left (D.inj h)) with lt|lt
  · let C : RowPair D (row q) := ⟨i,p.i,b,p.b,lt,e.right.trans (add_comm _ _)⟩
    refine ⟨true,?_⟩
    rcases P.cases_pair hh C with y|y
    · exact .inl ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
        congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
    exact .inr ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
      congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
  let C : RowPair D (row q) := ⟨p.i,i,p.b,b,lt,e.right⟩
  refine ⟨false,?_⟩
  rcases P.cases_pair hh C with y|y
  · exact .inl ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
      congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
  exact .inr ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
    congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg reg

private theorem obstruct {W Z : A} (hi : high q) (ly : D.ht p.i < D.ht q.i) (ls : D.ht i < D.ht q.i)
    (lw : D.IsoLowSlot (D.ht q.i) W) (lz : D.IsoLowSlot (D.ht q.i) Z)
    (ne : D.value i b ≠ W) (eq : row q = W+Z) (mark : D.mark q.i = D.value i b + Z) :
    False := by
  let Y := D.value p.i p.b
  let X := D.value q.i q.b
  let S := D.value i b
  let d := fun _ : J => q.c
  have l : D.IsoLowSlot (D.ht q.i) Y := ⟨_,_,ly,rfl⟩
  have s : D.IsoLowSlot (D.ht q.i) S := ⟨_,_,ls,rfl⟩
  have main : Y+S = W+Z := e.right.symm.trans eq
  have aux : Y+Z+W = S := by
    rw [add_assoc,add_comm Z,←main,←add_assoc,double_zero,zero_add]
  have rel : Y+W = D.mark q.i := by
    rw [mark,←show Y+Z+W = D.value i b from aux,add_right_comm,add_assoc Y,double_zero,add_zero]
  have nyw : Y ≠ W := fun h => hh.nz q.i (by rw [←rel,h,double_zero])
  have nzw : Z ≠ W := by
    intro h
    rw [h,double_zero] at main
    exact o.left (D.slot_unique hh (add_right_cancel (main.trans (double_zero S).symm))).1
  have nyz : Y+Z ≠ 0 := by
    intro h
    exact ne (aux.symm.trans (by rw [h,zero_add]))
  let T : Finset A := {W,W}
  have occ : ∀ z ∈ T, z ≠ 0 ∧ D.IsoPresentAt d (D.ht q.i) z ∧ D.test (D.ht q.i) z = 0 := by
    intro z h
    obtain rfl : z = W := by simpa [T] using h
    exact ⟨lw.nz,lw.present d,lw.off⟩
  have avoid {z : A} (a : z ≠ 0) (b : z ≠ W) : z ∉ Submodule.span F (T : Set A) := by
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair a b b (by rw [double_zero]; exact a)
  have mem : W ∈ Submodule.span F (T : Set A) := Submodule.subset_span (by simp [T])
  have prior : D.IsoPresentAt d (D.ht q.i) (X+S) := by
    have lt : D.ht q.i < D.ht j := q.earlier.trans ((congrArg D.ht e.same.symm).trans_lt p.below)
    refine ⟨D.slot j (!(d j)),(D.iso_project_mark d lt).trans ?_⟩
    have kill : D.iso_project d (D.ht q.i) (D.value q.k q.c) = 0 := D.iso_project_kill d q.earlier
    rw [e.slot,q.pair,map_add,map_add,kill,add_zero,D.iso_project_fix d (D.top _ _).1,
      D.iso_project_fix d (fun m h => (D.top i b).1 m (ls.trans_le (by omega)))]
  apply D.iso_no_seven hg (D.top q.i q.b).2 l.off lz.off T occ
    (avoid l.nz nyw) (avoid lz.nz nzw) (avoid nyz (lw.no_sum hh l lz).symm)
    (D.iso_actual_mod (l.present d)) (D.iso_actual_mod (lz.present d))
    (D.iso_actual_mod (D.iso_slot_present d le_rfl _))
  · exact D.iso_plus_mod (aux.symm ▸ s.present d) mem
  · refine D.iso_plus_mod ?_ mem
    rw [add_right_comm,rel,add_comm,D.mark_partner]
    exact D.iso_slot_present d le_rfl _
  · refine D.iso_plus_mod ?_ mem
    rw [add_right_comm,add_comm Z W,←eq,row,add_assoc,double_zero,add_zero]
    have top := (D.height_top reg (hh.nz q.k)).1
    rw [show D.height (D.mark q.k) = D.ht q.i from hi] at top
    exact D.iso_mark_present d q.earlier top
  refine D.iso_plus_mod ?_ mem
  rw [add_right_comm,aux,add_comm]
  exact prior

private theorem forbid {up : Bool} (hi : high q) (pos : At P p i b up)
    (eq : D.mark q.i = value P .fu) : False := by
  have lt := panel_below P reg hh hi
  have left := P.tk.trans lt
  have right := P.zk.trans lt
  have alt : D.mark q.i = D.value P.t P.e + D.value P.k (!P.d) := by
    rw [eq,←D.mark_partner,P.owner,add_comm (D.value P.k _),
      ←add_assoc,←add_assoc,double_zero,zero_add]
    rfl
  have w : D.IsoLowSlot (D.ht q.i) (D.value P.k (!P.d)) := ⟨_,_,lt,rfl⟩
  have z : D.IsoLowSlot (D.ht q.i) (D.value P.z P.f) := ⟨_,_,right,rfl⟩
  cases up
  · change Adaptive.Model.AtLower P p i b at pos
    apply obstruct reg hh e o hg hi (pos.up ▸ lt) (pos.lower ▸ left) z w _ (P.right.trans (add_comm _ _))
    · rw [←pos.lower,←pos.flag];exact alt
    rw [←pos.lower,←pos.flag]
    exact fun h => P.distinct hh (D.slot_unique hh h).1
  change Adaptive.FirstAt P p i b at pos
  apply obstruct reg hh e o hg hi (pos.lower ▸ left) (pos.up ▸ lt) w z _ P.right
  · rw [←pos.up,←pos.sign];exact eq.trans (add_comm _ _)
  rw [←pos.up,←pos.sign]
  intro h
  have v := (D.slot_unique hh h).2
  revert v
  cases P.d <;> decide

theorem ordinary_good (hi : high q) (tw : twice D (row q)) : Good q := by
  refine ⟨hi,tw,?_⟩
  intro P eq
  obtain ⟨u,pos|pos⟩ := placement hh e o P
  · exact forbid reg hh e o hg hi pos eq
  apply forbid reg hh e o hg hi pos
  change D.mark q.i = D.value P.t P.e + D.value P.k (!P.d)
  rw [eq,←D.mark_partner,P.owner,add_comm (D.value P.k _),
    ←add_assoc,←add_assoc,double_zero,zero_add]
  rfl

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.ordinary_good
