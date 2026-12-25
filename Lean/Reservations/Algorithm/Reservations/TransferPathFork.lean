import Reservations.TransferPathShores

/-!
# The three-neighbor obstruction

Deleting the center and one of three neighbors must separate the
other two. We record connectivity by invariance of all two-colorings
that agree along the surviving edges.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}


def Join (R : Display V A) (p : Mask A) (u b a c : A) :=
  ∀ f : A → Prop, (∀ {v w}, Arc R p v w → v ≠ u → v ≠ b → w ≠ u → w ≠ b → (f v ↔ f w)) →
    (f a ↔ f c)

theorem Join.symm (h : Join R p u b a c) : Join R p u b c a :=
  fun f e => (h f e).symm

theorem Join.trans (h : Join R p u b a c) (k : Join R p u b c d) :
    Join R p u b a d := fun f e => (h f e).trans (k f e)

theorem Arc.joins (h : Arc R p a c) (au : a ≠ u) (ab : a ≠ b) (cu : c ≠ u) (cb : c ≠ b) :
    Join R p u b a c := fun _ f => f h au ab cu cb

theorem middle (cl : Clean R) (x : Arc R p u a) (y : Arc R p u b) (z : Arc R p u c)
    (ab : a ≠ b) (cb : c ≠ b)
    (l : x.side ⊆ y.side) (h : y.side ⊆ z.side)
    (route : Join R p u b a c) : False := by
  let f (t : A) := (R.edge t).1 ∈ y.side
  have eq : f a ↔ f c := by
    apply route f
    intro v w e vu vb wu wb
    exact sameSide (y.laminar cl e)
      ((e.crossing e.src).mpr (.inl rfl)) ((e.crossing e.dst).mpr (.inr rfl))
      (fun k => ((y.crossing e.src).mp k).elim vu vb)
      (fun k => ((y.crossing e.dst).mp k).elim wu wb)
  have left : f a := by
    have xa := (x.cross x.dst).mpr (.inr rfl)
    have ya : ¬across (R.edge a) y.side :=
      fun e => ((y.cross x.dst).mp e).elim x.ne.symm ab
    rcases xa with ⟨a,_⟩|⟨a,_⟩
    · exact l a
    by_contra no
    exact ya (.inr ⟨l a,no⟩)
  have right := eq.mp left
  have cy : ¬across (R.edge c) y.side :=
    fun e => ((y.cross z.dst).mp e).elim z.ne.symm cb
  have cy2 : (R.edge c).2 ∈ y.side := by
    by_contra bad
    exact cy (.inl ⟨right,bad⟩)
  exact ((z.cross z.dst).mpr (.inr rfl)).elim (fun a => a.2 (h cy2)) (fun b => b.2 (h right))

theorem fork (cl : Clean R) (x : Arc R p u a) (y : Arc R p u b) (z : Arc R p u c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ua : Join R p u a b c) (ub : Join R p u b a c) (uc : Join R p u c a b) : False := by
  rcases x.linear cl y with xy|yx
  · rcases y.linear cl z with yz|zy
    · exact middle cl x y z ab bc.symm xy yz ub
    rcases x.linear cl z with xz|zx
    · exact middle cl x z y ac bc xz zy uc
    exact middle cl z x y ac.symm ab.symm zx xy ua.symm
  rcases x.linear cl z with xz|zx
  · exact middle cl y x z ab.symm ac.symm yx xz ua
  rcases y.linear cl z with yz|zy
  · exact middle cl y z x bc ac yz zx uc.symm
  exact middle cl z y x bc.symm ab zy yx ub.symm

theorem common (cl : Clean R) (u1 : Arc R p u a) (u2 : Arc R p u b) (u3 : Arc R p u c)
    (v1 : Arc R p v a) (v2 : Arc R p v b) (v3 : Arc R p v c)
    (uv : u ≠ v) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  refine fork cl u1 u2 u3 ab bc ac ?_ ?_ ?_
  · exact (v2.joins uv.symm v1.ne u2.ne.symm ab.symm).symm.trans
      (v3.joins uv.symm v1.ne u3.ne.symm ac.symm)
  · exact (v1.joins uv.symm v2.ne u1.ne.symm ab).symm.trans
      (v3.joins uv.symm v2.ne u3.ne.symm bc.symm)
  exact (v1.joins uv.symm v3.ne u1.ne.symm ac).symm.trans
    (v2.joins uv.symm v3.ne u2.ne.symm bc)

theorem chain (cl : Clean R) (ab : Arc R p a b) (bc : Arc R p b c) (cd : Arc R p c d)
    (de : Arc R p d e) (ua : Arc R p u a) (uc : Arc R p u c) (ue : Arc R p u e)
    (vb : Arc R p v b) (vd : Arc R p v d) (ac : a ≠ c) (bd : b ≠ d)
    (av : a ≠ v) (cv : c ≠ v) (ub : u ≠ b) (uv : u ≠ v)
    (da : d ≠ a) (eb : e ≠ b) (ec : e ≠ c) : False := by
  refine fork cl ab.reverse bc vb.reverse ac cv av ?_ ?_ ?_
  · exact (cd.joins bc.ne.symm ac.symm bd.symm da).trans
      (vd.joins vb.ne av.symm bd.symm da).symm
  · exact (ua.joins ub uc.ne ab.ne ac).symm.trans
      ((ue.joins ub uc.ne eb ec).trans
      ((de.joins bd.symm cd.ne.symm eb ec).symm.trans
      (vd.joins vb.ne cv.symm bd.symm cd.ne.symm).symm))
  exact (ua.joins ub uv ab.ne av).symm.trans (uc.joins ub uv bc.ne.symm cv)

end Reservations.Selection.System.Transfer.Paths

#print axioms Reservations.Selection.System.Transfer.Paths.chain
