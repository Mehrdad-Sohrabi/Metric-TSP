import CloudWallWeights
import CloudWallScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Computing the running minimum along the actual site walk. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

abbrev Path := Transitions × Cell
def stepAt (n : ℕ) (T : Path) (i : ℕ) := (move n T.1)^[i] T.2

def tolls (G : Graph) (T : Path) (k : ℕ) : List Ticket :=
  (List.range (k+1)).map fun i => (-(154 * terrain G (stepAt G.1 T i)),[],[],[])

def cutoff (G : Graph) (T : Path) (k : ℕ) := -(best (tolls G T k)).1

def depth (n : ℕ) (A : Cell) := ((List.range n).filter fun i => A.contains i).length

def visit (G : Graph) (T : Path) (D : Cell) (z : ℚ) (k : ℕ) :=
  if equalCity G.1 (stepAt G.1 T k) D then z * min 1 (max 0 (cutoff G T k)) else 0

def charge (G : Graph) (T : Path) (D : Cell) (z : ℚ) :=
  ((List.range (depth G.1 T.2)).map (visit G T D z)).sum

theorem cutoff_eq {G : Graph} {T : Path} {a : ℕ → ℝ}
    (h : ∀ j, 154 * (terrain G (stepAt G.1 T j):ℝ) = a j) (k : ℕ) :
    (cutoff G T k:ℝ) = chainMin a k := by
  have hn : tolls G T k ≠ [] := by simp [tolls]
  have h1 := best_spec hn
  have rate (i : ℕ) : (↑(-(154 * terrain G (stepAt G.1 T i))) : ℝ) = -a i := by
    rw [Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,h i]
  have all (i : ℕ) (hi : i ≤ k) : (cutoff G T k:ℝ) ≤ a i := by
    have hm : (-(154 * terrain G (stepAt G.1 T i)),[],[],[]) ∈ tolls G T k :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
    have hx := Rat.cast_le (K:=ℝ) |>.mpr (h1.2 _ hm)
    simp only [rate] at hx
    rw [cutoff,Rat.cast_neg]
    exact neg_le.mp hx
  apply le_antisymm
  · suffices hmin : ∀ m ≤ k, (cutoff G T k:ℝ) ≤ chainMin a m from hmin k le_rfl
    intro m
    induction m with
    | zero => exact fun hz => all 0 hz
    | succ m ih =>
      intro hm
      rw [chainMin]
      exact le_min (ih (Nat.le_of_succ_le hm)) (all _ hm)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h1.1
  rw [cutoff,← he,Rat.cast_neg,rate,neg_neg]
  exact chainMin_le a (Nat.le_of_lt_succ (List.mem_range.mp hi))

theorem depth_eq (n : ℕ) (A : Cell) : depth n A = (members n A).card := by
  let L := (List.range n).filter fun i => A.contains i
  have hs : L.toFinset = (members n A).image Fin.val := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_range,List.contains_iff_mem,
      mem_image,mem_members]
    exact ⟨fun ⟨h,q⟩ => ⟨⟨i,h⟩,q,rfl⟩,fun ⟨j,h,hj⟩ => hj ▸ ⟨j.isLt,h⟩⟩
  have hnd : L.Nodup := List.nodup_range.filter _
  rw [show depth n A = L.length from rfl,← List.toFinset_card_of_nodup hnd,hs,
    card_image_of_injective _ Fin.val_injective]

end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.cutoff_eq
#print axioms Reservations.Paper.Proposals.Site.depth_eq
