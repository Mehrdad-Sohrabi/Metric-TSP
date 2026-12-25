import CloudCoverLinked
import CloudCoverSolo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each group is printed once in each orientation and all other
labels are printed with their full multiplicities. The grouped data
still distinguish the occurrences used in the signed cover. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Cover.CycleTree Laminar Multi Wall Purchase Purchase.Offer
open Purchase.Offer.Diagram Paths.Graphic
set_option maxHeartbeats 2300000
set_option maxRecDepth 9600

abbrev LinkedRow := Pair × Pair × ℕ
abbrev Grouped := List LinkedRow × List ℕ

def putRow (o : Display) (j : Repair) : LinkedRow :=
  (j.1,(primaryLabel o j.1.1,primaryLabel o j.1.2),j.2)

def grouped (o : LinkedDisplay) : Grouped :=
  (o.2.map (putRow o.1),(solo o.1).map tokenLabel)

noncomputable section
open scoped Classical
variable {n m : ℕ} {C P : Type} [Fintype C]
    {F : Offer n (Fin m) P C} {Z : C → ℝ} {c : Edge n → ℝ}
    {take : Dir (Fin m) ↪ Units Z} {M : Packets c Z take (costs F c)}
    {xs : List ℚ} {a : C ≃ Fin xs.length}
    {d : Dir (Fin m) → ℕ} {o : LinkedDisplay}
    {K : Type} [Fintype K] {least : Fin m → Edge n} {budget : ℝ}

def selectedEdge (G : Groups n (Fin m) K) (i : Dir (Fin m)) :=
  if i.2 then G.right i.1 else G.left i.1

def readRow (G : Groups n (Fin m) K) (d : Dir (Fin m) → ℕ) (i : Dir (Fin m)) : LinkedRow :=
  ((d i+1,d (i.1,!i.2)+1),
    (Scan.number (selectedEdge G i)+1,Scan.number (selectedEdge G (i.1,!i.2))+1),
    Scan.number (G.repair i.1)+1)

def Encodes (G : Groups n (Fin m) K) (u : Grouped) :=
  (∃ d : Dir (Fin m) → ℕ, Function.Injective d ∧ Lists u.1 (readRow G d)) ∧
    Lists u.2 (fun k => Scan.number (G.extra k)+1)

theorem encode_slots (inj : Function.Injective d)
    (matching : Lists o.2 (mateRow d M.least))
    (first : ∀ t, (take t).2.val = 0)
    (mark : o.1.1.Perm ((univ : Finset (Dir (Fin m))).toList.map
      (fun t => (d t+1,(a (take t).1).val))))
    (perm : o.1.2.Perm (records F a Scan.number Z M.main))
    (hit : ∀ b, b ∈ o.1.2 ↔ ∃ k : Units Z, issuedRow a Scan.number M k = b) :
    Encodes M.groups (grouped o) := by
  refine ⟨⟨d,inj,?_⟩,?_⟩
  · have h := matching.map (putRow o.1)
    have eq : (fun i => putRow o.1 (mateRow d M.least i)) = readRow M.groups d := by
      funext i
      simp only [putRow,mateRow,primaryLabel_spec inj first mark hit]
      rcases i with ⟨i,_|_⟩ <;> rfl
    rw [eq] at h
    exact h
  · have h := (solo_listed first mark perm hit).map tokenLabel
    have eq (k : ↥M.rest) :
        tokenLabel (slotToken a M k.val) = Scan.number (M.groups.extra k)+1 := by
      rw [tokenLabel_eq]
      have he : M.emit k.val = some (M.groups.extra k) :=
        (Option.some_get (mem_filter.mp k.property).2).symm
      rw [he]
      rfl
    simp only [eq] at h
    exact h

inductive SignedGroups (c : Edge n → ℝ) (least : Fin m → Edge n)
    (budget : ℝ) (u : Grouped) : Prop where
  | ofPhysical {K E : Type} [Fintype K] [Fintype E] {G : Groups n (Fin m) K}
      (A : Physical G E)
      {s : Physical.Sides (I := Fin m) (n := n)}
      (encoded : Encodes G u) (repairs : G.repair = least)
      (hl : G.Loopless) (hs : Spans G Set.univ) (hm : G.Cheapest c)
      (hmin : G.minimum c ≤ mu) (hw : A.basis.WallCertificate (Fin.last n))
      (cut : A.Elementary s) (paid : p*G.physical c + (2-3*p)*G.minimum c ≤ budget)
      (proj : A.SignedOK s)

theorem LinkedCover.signedGroups (h : LinkedCover c least budget o)
    (hmin : ∑ i, c (least i) ≤ mu) {bound : ℝ} (le : budget ≤ bound) :
    SignedGroups c least bound (grouped o) := by
  obtain ⟨D,all,ok,lam,est,size,inj,matching,delivery⟩ := h
  obtain ⟨xs,a,y,hy,hd,take,M,first,mark,perm,hit,hl,ticket,span,paid⟩ := delivery
  have hsz : Fintype.card (Fin m) + 1 = n := by simpa using size
  have full := (all D.top ⟨univ,univ⟩).mpr
    ⟨⟨⟨D.rootChild.some,mem_univ _⟩,Subset.rfl,fun _ _ _ _ => mem_univ _⟩,
      by simp [Test.wallSize]⟩
  obtain ⟨r⟩ := ticket.root_exists D.top D.top_out full hy hd
  let A := ticket.physical r
  obtain ⟨s,cut⟩ := A.exists_cuts span hsz
  have hw := D.walls ticket r ok all hy hd
  have del := A.basis.deletable_of_walls _ hw
  have signed := est M ticket r s ⟨_,all,hy⟩ hd span hsz del cut
  rw [←hl] at matching
  exact .ofPhysical A (encode_slots inj matching first mark perm hit)
    hl M.loopless span M.cheapest (by change ∑ i, c (M.least i) ≤ mu; rw [hl];exact hmin)
    hw cut (paid.trans le) signed

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.LinkedCover.signedGroups
