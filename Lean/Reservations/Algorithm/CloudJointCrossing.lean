import CloudJointInstructions
import CloudJointProbeSearch
import Reservations.CloudJointReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A finite reachability test for the orientation of each marker

Start at the two endpoints of the proposed reserved label. Every
required edge must join their two components, in either direction.
These two components then witness the crossing predicate. -/
namespace Reservations.Paper.Cable.Crossing
open Flex
set_option maxHeartbeats 1230000
set_option maxRecDepth 9300

def mirrored (g : Rows) : Rows :=
  (g ++ g.map Prod.swap).filter fun e => e.1 != e.2

def ends (n : ℕ) (g : Rows) (e : Index) : City × City :=
  (PathBoard.search n (mirrored g) e.1,PathBoard.search n (mirrored g) e.2)

def crosses (p : City × City) (f : Index) :=
  (p.1.contains f.1 && p.2.contains f.2) || (p.1.contains f.2 && p.2.contains f.1)

def absent (p : City × City) (l : Rows) (u v : ℕ) :=
  (l.contains (u,v) || l.contains (v,u)) && !(crosses p (u,v))

def rejects (n : ℕ) (p : City × City) (l : Rows) (u : ℕ) :=
  !((List.range n).filter (absent p l u)).isEmpty

def check (n : ℕ) (g : Rows) (e f : Index) (l : Rows) :=
  let p := ends n g e
  crosses p f && ((List.range n).filter (rejects n p l)).isEmpty

noncomputable section
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open RecursiveTSP.Pricing Incidence Incidence.Plan Attachments Attachments.Connectors
variable {n M k m : ℕ} {F : Multiset (Label n)} {P : Plan n M} {D : SiteData P m k}
    {X Y : Piece n} {U V : City} {g l : Rows} {e f : Label n} {a b : Index}

theorem occurrence (h : Copies F g) (u v : Fin n) :
    (u.val,v.val) ∈ g ∨ (v.val,u.val) ∈ g ↔ s(u,v) ∈ F := by
  induction h with
  | nil => simp
  | @cons F g x y _ ih =>
    simp only [List.mem_cons,Multiset.mem_cons,Sym2.eq_iff,Fin.ext_iff,Prod.mk.injEq]
    rw [←ih]
    tauto

theorem mirror_spec (h : Copies F g) :
    Records (F.toFinset ∩ TSPGap.edgeFinset n) (mirrored g) := by
  intro u v
  have rev : (u.val,v.val) ∈ g.map Prod.swap ↔ (v.val,u.val) ∈ g := by
    rw [List.mem_map]
    refine ⟨?_,fun p => ⟨_,p,rfl⟩⟩
    rintro ⟨⟨a,b⟩,h,eq⟩
    obtain ⟨e,e'⟩ := Prod.mk.inj eq
    exact (show (v.val,u.val) = (a,b) from Prod.ext e'.symm e.symm) ▸ h
  rw [mirrored,List.mem_filter,List.mem_append,rev,occurrence h]
  simp [TSPGap.edgeFinset,bne_iff_ne,Fin.ext_iff]

theorem search (h : Copies F g) (u : Fin n) :
    Side (univ.filter ((support F).Reachable u)) (PathBoard.search n (mirrored g) u.val) := by
  have same : edgeGraph (F.toFinset ∩ TSPGap.edgeFinset n) = support F := by
    ext i j
    simp [edgeGraph_adj,support,SimpleGraph.fromEdgeSet_adj,TSPGap.edgeFinset]
  intro v
  rw [mem_filter,and_iff_right (mem_univ v),←same,←List.contains_iff_mem]
  exact PathBoard.search_spec inter_subset_right (mirror_spec h) _ _

theorem test (x : Side X U) (y : Side Y V) (nm : Names f b) :
    crosses (U,V) b = true ↔ Links X Y f := by
  obtain ⟨a,b,rfl,rfl⟩ := nm
  simp only [crosses,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,x a,x b,y a,y b]
  constructor
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · exact ⟨a,u,b,v,rfl⟩
    exact ⟨b,u,a,v,Sym2.eq_swap⟩
  rintro ⟨u,hu,v,hv,eq⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hu,hv⟩
  exact Or.inr ⟨hu,hv⟩

theorem test_all {E : Labels n} (x : Side X U) (y : Side Y V) (ok : Marks E l) :
    ((List.range n).filter (rejects n (U,V) l)).isEmpty = true ↔
      ∀ h ∈ E, Links X Y h := by
  have no (a : Bool) : a = true ↔ ¬(!a) = true := by cases a <;> decide
  rw [no,PathBoard.any_vertex]
  simp only [rejects,PathBoard.any_vertex]
  simp only [absent,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,
    fun a b : Fin n => test x y (show Names s(a,b) (a.val,b.val) from ⟨a,b,rfl,rfl⟩)]
  simp only [not_exists,not_and,not_not]
  refine ⟨fun h e he => ?_,fun h u v p => h _ ((ok u v).mp p)⟩
  induction e using Sym2.ind with
  | _ u v => exact h u v ((ok u v).mpr he)

theorem joined (u : Fin n) :
    Joined F (univ.filter ((support F).Reachable u)) :=
  fun _ h _ g => (mem_filter.mp h).2.symm.trans (mem_filter.mp g).2

theorem enlarge {S T : Piece n} (x : Joined F S) (y : Joined F T)
    {u v : Fin n} (first : Links S T s(u,v)) (link : Links S T e) :
    Links (univ.filter ((support F).Reachable u)) (univ.filter ((support F).Reachable v)) e := by
  obtain ⟨a,ha,b,hb,eq⟩ := first
  obtain ⟨p,hp,q,hq,rfl⟩ := link
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p,mem_filter.mpr ⟨mem_univ _,x _ ha _ hp⟩,q,
      mem_filter.mpr ⟨mem_univ _,y _ hb _ hq⟩,rfl⟩
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,y _ hb _ hq⟩,p,
    mem_filter.mpr ⟨mem_univ _,x _ ha _ hp⟩,Sym2.eq_swap⟩

theorem check_spec (lev : Fin M → ℕ) (orig : Fin M → Label n) (i : Fin k)
    (base : Copies (D.lowerFrame lev orig i) g) (reserve : Names (D.reserveOn i) a)
    (gone : Names (D.e i) b) (ok : Marks (D.S i .on) l) :
    check n g a b l = true ↔ D.LowerCrossing lev orig i := by
  obtain ⟨u,v,uv,rfl⟩ := reserve
  let X := univ.filter ((support (D.lowerFrame lev orig i)).Reachable u)
  let Y := univ.filter ((support (D.lowerFrame lev orig i)).Reachable v)
  rw [check,ends,Bool.and_eq_true,test (search base u) (search base v) gone,
    test_all (search base u) (search base v) ok]
  refine ⟨fun h => ⟨X,Y,joined u,joined v,?_,h.1,h.2⟩,?_⟩
  · exact ⟨u,mem_filter.mpr ⟨mem_univ _,.refl _⟩,
      v,mem_filter.mpr ⟨mem_univ _,.refl _⟩,uv⟩
  rintro ⟨S,T,x,y,r,h,all⟩
  rw [uv] at r
  exact ⟨enlarge x y r h,fun e he => enlarge x y r (all e he)⟩

end
end Reservations.Paper.Cable.Crossing
#print axioms Reservations.Paper.Cable.Crossing.check_spec
