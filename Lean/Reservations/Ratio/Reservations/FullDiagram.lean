import Reservations.JoinedCells
import Reservations.ThresholdDiagram
import Reservations.FreeLinks

/-!
# The threshold diagram on the full prescription

The links of `ChildTrees.fullPrescription` are the child-tree edges of all
regions, followed by the zero-cost Kruskal edges. Each paid link gets heads
at the two ends of its cheapest label and the labels between its two
children; each free link gets its two cities as sides and the edge itself as
its label. With these heads the offer links every child-tree adjacency and
every zero-cost edge across its sides, so by `joined_cell` every child cell
and every side is joined. Only the connectivity of the virtual edges remains
a hypothesis of the diagram.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid
open scoped Classical
set_option maxHeartbeats 3000000

variable {n : ℕ} {c x : Vec n} (d : Bands c x) (hn : 0 < n)
  {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

/-- The retained family at one threshold. -/
abbrev Ret (d : Bands c x) (hn : 0 < n) (keep : Finset (Fin n) → Prop) (htop : keep univ)
    (hsingle : ∀ v, keep {v}) : Family n :=
  (ofBands d hn).restrict keep htop hsingle

/-- The two ends of the cheapest label of an adjacency, in its two children. -/
theorem least_ends (a : Adjacency d) :
    ∃ pq : Fin n × Fin n, pq.1 ∈ a.U ∧ pq.2 ∈ a.V ∧ a.least = s(pq.1,pq.2) := by
  obtain ⟨p,hp,q,hq,h⟩ := (mem_filter.mp a.cheapest.1).2
  exact ⟨(p,q),hp,hq,h⟩

/-- Heads of a paid adjacency at the ends of its cheapest label. -/
def paidHeads (a : Adjacency d) : Heads (Ret d hn keep htop hsingle) :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) a
    (least_ends d a).choose_spec.1 (least_ends d a).choose_spec.2.1).choose

theorem paidHeads_spec (a : Adjacency d) :
    (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).side false = a.U ∧
    (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).side true = a.V := by
  have h := (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) a
    (least_ends d a).choose_spec.1 (least_ends d a).choose_spec.2.1).choose_spec
  exact ⟨h.1,h.2.1⟩

theorem paidHeads_owner (a : Adjacency d) :
    (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).owner =
      (Ret d hn keep htop hsingle).least (a.U ∪ a.V)
        ((a.parent.mem_children.mp a.left).1.nonempty.mono subset_union_left) :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) a
    (least_ends d a).choose_spec.1 (least_ends d a).choose_spec.2.1).choose_spec.2.2.2.2

variable {T : Finset (Label n)}

theorem zero_edge (hT : IsKruskal (-c) T) (k : Fin (zeroEdges c T).card) :
    ((zeroEdges c T).equivFin.symm k).val.out.1 ≠ ((zeroEdges c T).equivFin.symm k).val.out.2 ∧
    c s(((zeroEdges c T).equivFin.symm k).val.out.1,
      ((zeroEdges c T).equivFin.symm k).val.out.2) = 0 := by
  have hm := ((zeroEdges c T).equivFin.symm k).2
  obtain ⟨hTm,hz⟩ := mem_filter.mp hm
  have eq : s(((zeroEdges c T).equivFin.symm k).val.out.1,
      ((zeroEdges c T).equivFin.symm k).val.out.2) = ((zeroEdges c T).equivFin.symm k).val :=
    Quot.out_eq _
  refine ⟨fun h => hT.1.1 _ hTm ?_,by rw [eq]; exact hz⟩
  rw [← eq,h]
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- Heads of a free link, at its two cities. -/
def freeHeads (hT : IsKruskal (-c) T) (k : Fin (zeroEdges c T).card) :
    Heads (Ret d hn keep htop hsingle) :=
  (exists_heads_free d hn (keep := keep) (htop := htop) (hsingle := hsingle)
    (zero_edge hT k).1 (zero_edge hT k).2).choose

theorem freeHeads_owner (hT : IsKruskal (-c) T) (k : Fin (zeroEdges c T).card) :
    (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).owner =
      (Ret d hn keep htop hsingle).least
        ({((zeroEdges c T).equivFin.symm k).val.out.1} ∪ {((zeroEdges c T).equivFin.symm k).val.out.2})
        ((singleton_nonempty _).mono subset_union_left) :=
  (exists_heads_free d hn (keep := keep) (htop := htop) (hsingle := hsingle)
    (zero_edge hT k).1 (zero_edge hT k).2).choose_spec.2.2

theorem freeHeads_spec (hT : IsKruskal (-c) T) (k : Fin (zeroEdges c T).card) :
    (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).side false =
      {((zeroEdges c T).equivFin.symm k).val.out.1} ∧
    (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).side true =
      {((zeroEdges c T).equivFin.symm k).val.out.2} := by
  have h := (exists_heads_free d hn (keep := keep) (htop := htop) (hsingle := hsingle)
    (zero_edge hT k).1 (zero_edge hT k).2).choose_spec
  exact ⟨h.1,h.2.1⟩

variable (C : ChildTrees d)

/-- Heads of all links of the full prescription. -/
def fullHeads (hT : IsKruskal (-c) T) :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle) :=
  Fin.addCases
    (fun j => paidHeads d hn (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2))
    (fun k => freeHeads d hn hT k)

/-- Allowed labels of all links: the labels between the two children of a paid link, and the
edge itself for a free link. -/
def fullLabels :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Finset (Label n) :=
  Fin.addCases
    (fun j => (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2).labels)
    (fun k => {((zeroEdges c T).equivFin.symm k).val})

variable {d hn C}

/-- Child-tree adjacencies link their two children in the full offer. -/
theorem full_paid (hT : IsKruskal (-c) T) (root : Fin n) (R : d.Region) (e : ↥(C.tree R)) :
    ∃ k, (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).Links k
      ↑(Family.lift (R.kid (C.ends R e).1)) ↑(Family.lift (R.kid (C.ends R e).2)) := by
  refine ⟨Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩),?_⟩
  have h := offer_links (root := root)
    (heads := fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
    (labels := fullLabels d C (T := T)) (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩))
  have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
      (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩)) =
      paidHeads d hn (C.adj R e) := by
    unfold fullHeads
    rw [Fin.addCases_left,Equiv.symm_apply_apply]
  rw [eq,(paidHeads_spec d hn (C.adj R e)).1,(paidHeads_spec d hn (C.adj R e)).2] at h
  exact h

/-- Zero-cost Kruskal edges link their two cities in the full offer. -/
theorem full_free (hT : IsKruskal (-c) T) (root : Fin n) (u v : Fin n) (hm : s(u,v) ∈ T)
    (hz : c s(u,v) = 0) (_huv : u ≠ v) :
    ∃ k, (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).Links k ↑(Family.lift {u}) ↑(Family.lift {v}) := by
  have mem : s(u,v) ∈ zeroEdges c T := mem_filter.mpr ⟨hm,hz⟩
  set k := (zeroEdges c T).equivFin ⟨s(u,v),mem⟩
  refine ⟨Fin.natAdd _ k,?_⟩
  have h := offer_links (root := root)
    (heads := fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
    (labels := fullLabels d C (T := T)) (Fin.natAdd _ k)
  have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
      (Fin.natAdd _ k) = freeHeads d hn hT k := by
    unfold fullHeads
    rw [Fin.addCases_right]
  rw [eq,(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2] at h
  have hk : ((zeroEdges c T).equivFin.symm k).val = s(u,v) := by
    simp [k]
  have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
      ((zeroEdges c T).equivFin.symm k).val.out.2) = s(u,v) := by
    rw [← hk]
    exact Quot.out_eq _
  rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
  · rw [e1,e2] at h
    exact h
  · rw [e1,e2] at h
    exact h.symm

/-- Every member of the band family other than all cities is joined in the full offer. -/
theorem full_joined_member (hT : IsKruskal (-c) T) (hc : IsMetric c) (root : Fin n)
    {A : Finset (Fin n)} (hA : A ∈ (ofBands d hn).sets) (hne : A ≠ univ) :
    (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).Joined ↑(Family.lift A) := by
  rcases (mem_ofBands d hn).mp hA with ⟨i,hi⟩|h|⟨v,rfl⟩
  · exact joined_cell _ C hT hc (full_paid hT root) (full_free hT root) hi
  · exact (hne h).elim
  · rw [lift_coe_singleton]
    exact .singleton _

/-- `Diagram.original` for the full offer. -/
theorem full_original (hT : IsKruskal (-c) T) (hc : IsMetric c) (root : Fin n)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).Joined
      ↑(Family.lift ((fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b)) := by
  induction i using Fin.addCases with
  | left j =>
    unfold fullHeads
    rw [Fin.addCases_left]
    set a := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2
    obtain ⟨h0,h1⟩ := paidHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) a
    have cellU := (a.parent.mem_children.mp a.left).1
    have cellV := (a.parent.mem_children.mp a.right).1
    cases b
    · rw [h0]
      exact joined_cell _ C hT hc (full_paid hT root) (full_free hT root) cellU
    · rw [h1]
      exact joined_cell _ C hT hc (full_paid hT root) (full_free hT root) cellV
  | right k =>
    unfold fullHeads
    rw [Fin.addCases_right]
    obtain ⟨h0,h1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    cases b
    · rw [h0,lift_coe_singleton]
      exact .singleton _
    · rw [h1,lift_coe_singleton]
      exact .singleton _

/-- `Diagram.internal` for the full offer. -/
theorem full_internal (hT : IsKruskal (-c) T) (hc : IsMetric c) (root : Fin n)
    (p : (Ret d hn keep htop hsingle).Node) (dd : (Ret d hn keep htop hsingle).Child p) :
    (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).Joined {y | (Ret d hn keep htop hsingle).cells.locate p y = some dd} := by
  have eq : {y | (Ret d hn keep htop hsingle).cells.locate p y = some dd} =
      ↑(Family.lift dd.val.val) := by
    ext y
    exact (Ret d hn keep htop hsingle).found p y dd
  rw [eq]
  have hmem : dd.val.val ∈ (ofBands d hn).sets :=
    ((Family.mem_restrict _).mp dd.val.2).1
  have hne : dd.val.val ≠ univ := by
    intro h
    have lt := ((Ret d hn keep htop hsingle).mem_children.mp dd.2).1
    have := (Family.lt_iff _).mp lt
    rw [h] at this
    exact this.2 (subset_univ _)
  exact full_joined_member hT hc root hmem hne

end Reservations.Laminar
