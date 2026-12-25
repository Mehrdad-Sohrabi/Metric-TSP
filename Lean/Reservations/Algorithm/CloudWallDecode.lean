import CloudWallProgram
import Reservations.ProposalAccounting
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The arguments of every score are read from the same proposal list

In particular, the innermost selected ancestor is computed anew on the
whole list; the choice of a parent in the analysis need not be computable.
-/
noncomputable section
namespace Reservations.Paper.Proposals
open Flex SmallCut TSPGap Finset Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600

abbrev Arguments (n : ℕ) := ℝ × Piece n × Piece n × Piece n × Piece n × Piece n

def unpack (n : ℕ) (z : Scored) : Arguments n :=
  ((z.1:ℝ),members n z.2.1,members n z.2.2.1,members n z.2.2.2.1,
    members n z.2.2.2.2.1,members n z.2.2.2.2.2)

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}

def fields (B : Listing d) (P : d.Region) : Arguments (n+1) :=
  (P.price,P.P,B.inner P,B.parent P,B.first P,B.second P)

def OnListing (B : Listing d) (L : List Scored) : Prop :=
  ∃ S : List d.Region, S.Nodup ∧ S.toFinset = B.regions ∧
    L.map (unpack (n+1)) = S.map (fields B)

theorem OnListing.sum {B : Listing d} {L : List Scored} (rep : OnListing B L)
    (f : Arguments (n+1) → ℝ) :
    (L.map (fun z => f (unpack (n+1) z))).sum = ∑ P ∈ B.regions, f (fields B P) := by
  obtain ⟨S,hS,eq,h⟩ := rep
  rw [← eq,List.sum_toFinset _ hS]
  rw [show (fun z => f (unpack (n+1) z)) = f ∘ unpack (n+1) from rfl,← List.map_map]
  rw [h,List.map_map]
  rfl

structure Names (B : Listing d) (g : d.Region → Offer) : Prop where
  price : ∀ P ∈ B.regions, ((g P).1.1:ℝ) = P.price
  zone : ∀ P ∈ B.regions, members (n+1) (g P).1.2 = P.P
  inner : ∀ P ∈ B.regions, members (n+1) (g P).2.2.1 = B.inner P
  left : ∀ P ∈ B.regions, members (n+1) (g P).2.2.2.1 = B.first P
  right : ∀ P ∈ B.regions, members (n+1) (g P).2.2.2.2 = B.second P

theorem members_all (n : ℕ) : members n (List.range n) = univ := by
  ext i
  simp only [mem_members,List.mem_range,mem_univ,iff_true]
  exact i.isLt

variable {B : Listing d} {g : d.Region → Offer} {S : List d.Region}
    (h : Names B g) (enumerates : S.toFinset = B.regions)

include h enumerates
theorem Names.ancestors (P : d.Region) (hP : P ∈ B.regions) (D : Piece (n+1)) :
    D ∈ candidates B.regions B.inner P ↔
      ∃ Z ∈ Proposals.ancestors (n+1) (S.map g) (g P), members (n+1) Z = D := by
  have mem (Q : d.Region) : Q ∈ S ↔ Q ∈ B.regions := by
    rw [← enumerates,List.mem_toFinset]
  constructor
  · intro hd
    rcases mem_insert.mp hd with e|up
    · exact ⟨_,List.mem_cons_self ..,(members_all _).trans e.symm⟩
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp up
    obtain ⟨hq,lt,met⟩ := mem_filter.mp hQ
    refine ⟨(g Q).1.2,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,?_⟩),h.zone Q hq⟩
    · exact List.mem_map.mpr ⟨g Q,List.mem_map.mpr ⟨Q,(mem Q).mpr hq,rfl⟩,rfl⟩
    rw [above_iff,h.zone P hP,h.zone Q hq,h.inner P hP]
    exact ⟨lt,met⟩
  rintro ⟨Z,hZ,rfl⟩
  rcases List.mem_cons.mp hZ with rfl|hZ
  · rw [members_all]
    exact mem_insert_self ..
  obtain ⟨m,a⟩ := List.mem_filter.mp hZ
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp m
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp ho
  have hq := (mem Q).mp hQ
  rw [above_iff,h.zone P hP,h.zone Q hq,h.inner P hP] at a
  exact mem_insert_of_mem (mem_image.mpr ⟨Q,mem_filter.mpr ⟨hq,a⟩,(h.zone Q hq).symm⟩)

theorem Names.parent (P : d.Region) (hP : P ∈ B.regions) :
    members (n+1) (Proposals.parent (n+1) (S.map g) (g P)) = B.parent P := by
  apply parent_eq
  · exact (h.ancestors enumerates P hP _).mp (cap_mem _ _ _)
  intro Y hY
  exact minimum_cap _ _ _ ((h.ancestors enumerates P hP _).mpr ⟨Y,hY,rfl⟩)

theorem Names.result (nd : S.Nodup) {L : List Row} (eq : collect L = S.map g) :
    OnListing B (listing (n+1) L) := by
  refine ⟨S,nd,enumerates,?_⟩
  simp only [listing,eq,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro P hP
  have hp : P ∈ B.regions := enumerates ▸ List.mem_toFinset.mpr hP
  simp only [render,unpack,fields,h.price P hp,h.zone P hp,h.inner P hp,
    h.parent enumerates P hp,h.left P hp,h.right P hp]

end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.Names.result
#print axioms Reservations.Paper.Proposals.OnListing.sum
