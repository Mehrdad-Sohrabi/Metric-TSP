import CloudKeepPattern
import CloudCoverPlaced
import Reservations.SpecialPoolHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Instantiation at a retained hierarchy. Every ordered direction pair
with the given head yields a special wall. The choice of an arm made here
is temporary; all arms are enumerated by the final program. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Flex SmallCut Finset Laminar Bands TSPGap Grid Classical Purchase Purchase.Offer RecursiveTSP Cover Twins
open Purchase.Offer.Diagram
set_option maxHeartbeats 250000
set_option maxRecDepth 9200
section
variable {n m : ℕ} {K : Flex.Cells} {L : Family n} {r : Fin n}
  {heads : Fin m → Heads L} {labels : Fin m → Finset (Label n)}
  {D : Diagram (offer r heads labels) L.cells}
  {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
structure Displays (hk : ListsFamily L K) (f : Dir (Fin m) → ℕ)
    (w : Blueprint) (X : Placed D) : Prop where
  header : w.1 = ((nodeNumbers hk).id X.wall.q,(X.addr false).val,(X.addr true).val)
  dirs : w.2.2 = (f (X.wall.dir false),f (X.wall.dir true))
  side : ∀ b (i : Fin n), i.val ∈ cond b w.2.1.2 w.2.1.1 ↔ i.castSucc ∈ X.wall.side b

theorem lift_city (E : Piece n) (i : Fin n) : i.castSucc ∈ Family.lift E ↔ i ∈ E := by
  rw [Family.mem_lift]
  constructor
  · rintro ⟨j,h,e⟩
    exact Fin.castSucc_injective _ e ▸ h
  exact fun h => ⟨i,h,rfl⟩

theorem display_of_pattern (hk : ListsFamily L K) {w : Blueprint}
    {Q : d.Region} {i j : Fin Q.children.card} {dir : Bool → Dir (Fin m)} {z : Bool → Fin n}
    {f : Dir (Fin m) → ℕ}
    (hp : PatternFor C heads f (nodeNumbers hk).id Q i j dir z w)
    (X : Placed D)
    (hq : X.wall.q = (heads (dir false).1).owner)
    (hd : X.wall.dir = dir)
    (ha : ∀ b, X.addr b = (z b).castSucc)
    (hsides : ∀ b, X.wall.side b =
      ↑(Family.lift (regionSide C Q (cond b j i) (cond b i j)))) :
    Displays hk f w X := by
  constructor
  · rw [hq,ha,ha]
    exact hp.header
  · rw [hd]
    exact hp.dirs
  · intro b y
    rw [hsides]
    change _ ↔ y.castSucc ∈ Family.lift _
    rw [lift_city,← mem_members (i:=y)]
    cases b
    · exact iff_of_eq (congrArg (fun E : Piece n => y ∈ E) hp.left)
    · exact iff_of_eq (congrArg (fun E : Piece n => y ∈ E) hp.right)

end

variable {n : ℕ} {U : Sides} {V K : Flex.Cells} {R : List Flex.Record}
  {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {T : Finset (Label n)}
  (hn : 0 < n) (hc : IsMetric c) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
  {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable {heads : Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T)) → Heads (Ret d hn keep htop hsingle)} (hs : HeadSpec hn C heads)
    {a : Dir (Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))) ≃ Fin U.length}
    {por : Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T)) → Label n → ℝ} {r : Fin n} {amount : Piece n → ℝ}

theorem placement_sound (hk : ListsFamily (Ret d hn keep htop hsingle) K) (hd : Channels heads U a)
    (hv : Backs heads (U:=U) a V) (hr : Flex.Records (T:=T) hn C por r amount R)
    {w : Blueprint} (hw : w ∈ patterns n K U V R) :
    ∃ X : Placed (headDiag hn C hc hn2 hT root hs), Displays hk (fun b => (a b).val) w X := by
  obtain ⟨Q,i,j,edge,ne,dir,z,head,back,hp⟩ := patterns_sound hk hd hv hr hw
  let q := (heads (dir false).1).owner
  let child : (Ret d hn keep htop hsingle).Child q := ⟨(heads (dir false).1).head (dir false).2,
    (heads (dir false).1).isChild (dir false).2⟩
  have hh (b) : (heads (dir b).1).head (dir b).2 = child.val :=
    Subtype.ext ((head b).trans (head false).symm)
  have ho (b) : (heads (dir b).1).owner = q :=
    (Ret d hn keep htop hsingle).parent_unique ((heads (dir b).1).isChild (dir b).2)
      (show (heads (dir b).1).head (dir b).2 ∈ (Ret d hn keep htop hsingle).children q by rw [hh]; exact child.property)
  have pt (v : Bool) : (regionSide C Q (cond v j i) (cond v i j)).Nonempty := by
    obtain ⟨y,hy⟩ := (Q.mem_children.mp (Q.kid_mem (cond v j i))).1.nonempty
    exact ⟨y,mem_biUnion.mpr ⟨_,self_mem_splitSide _ _ _,hy⟩⟩
  choose b hb using pt
  let P := regionSpecial hn root (fullLabels d C (T:=T)) hs hn2 hT hc q child Q (head false)
    i j edge ne dir ho hh (fun v t => (b t,z v)) (fun _ => hb)
      (fun v _ => (heads (dir v).1).inside _ (back v))
  let X : Placed (headDiag hn C hc hn2 hT root hs) := ⟨P,fun v => (z v).castSucc,fun v => (lift_city _ _).mpr (back v)⟩
  exact ⟨X,display_of_pattern hk hp X rfl rfl (fun _ => rfl) (fun _ => rfl)⟩

variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K₀ : Finset (Label n)}
  {hK : IsKruskal (-c) K₀}
  {F : PrimaryFlow (offer root heads (fullLabels d C (T:=T))) x c
    ((C.fullPrescription T).links L hc hK).s}

theorem placement_complete (hk : ListsFamily (Ret d hn keep htop hsingle) K) (hd : Channels heads U a)
    (hv : Backs heads (U:=U) a V) (hr : Flex.Records (T:=T) hn C por r amount R)
    (cheap : ∀ l, 0 < F.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    (B : PoolWallWith hn C L hc hK root F) (k l : Fin B.k) :
    ∃ w ∈ patterns n K U V R, ∃ X : Placed (headDiag hn C hc hn2 hT root hs), Displays hk (fun b => (a b).val) w X ∧
      X.wall = B.pairSpecial hn2 hT hs cheap k l := by
  let dir (b : Bool) := cond b (B.dir l) (B.dir k)
  have head (b) : ((heads (dir b).1).head (dir b).2).val = B.R.P := by
    have he : (heads (dir b).1).head (dir b).2 = B.w.val := by cases b <;> exact B.head _
    exact (congrArg Subtype.val he).trans B.hw
  have back (b) : ((heads (dir b).1).head (!(dir b).2)).val.Nonempty :=
    (Ret d hn keep htop hsingle).ne _ ((heads (dir b).1).head (!(dir b).2)).property
  choose z hz using back
  obtain ⟨w,hw,hp⟩ := patterns_complete hk hd hv hr B.R B.a B.b B.hab B.hne dir z head hz
  let X : Placed (headDiag hn C hc hn2 hT root hs) := ⟨B.pairSpecial hn2 hT hs cheap k l,fun v => (z v).castSucc,
    fun v => (lift_city _ _).mpr (hz v)⟩
  exact ⟨w,hw,X,display_of_pattern hk hp X (B.owner k).symm
    rfl (fun _ => rfl) (fun _ => rfl),rfl⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.placement_sound
#print axioms Reservations.Paper.DirectedLP.placement_complete
