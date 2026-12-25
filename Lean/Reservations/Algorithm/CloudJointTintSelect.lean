import CloudJointTint
import CloudJointColorsJoin

/-! # Finding articulation names without an oracle

At each site, try names from older traces. Three fixed candidates cover
the case when the articulation does not occur in any of the traces.
If one such name is absent, any name distinct from both endpoints
also preserves the separation.
-/
namespace Reservations.Paper.Cable.Coloring
open Finset Manuscript.Sparse
set_option maxHeartbeats 1180000
set_option maxRecDepth 7200

abbrev Entry := ℕ × Key × Key × List Key

def omitName (g : Nets) (t : Key) : Nets :=
  g.map fun h => h.filter fun a => a != t

def check (g : Nets) (p q t : Key) : Bool :=
  (p != t) && (q != t) && !((connected p (omitName g t)).contains q)

def candidates (g : Nets) : List Key := (0,0) :: (0,1) :: (0,2) :: g.flatten
def pick (g : Nets) (p q : Key) : Key :=
  ((candidates g).filter (check g p q)).headD default
def prior (l : List Entry) (a : Entry) : Nets :=
  (l.filter fun b => decide (b.1 < a.1)).map fun b => b.2.2.2
def label (l : List Entry) (a : Entry) : Row :=
  let g := prior l a
  let t := pick g a.2.1 a.2.2.1
  (a.1,a.2.1,a.2.2.1,t,connected a.2.1 (omitName g t))
def labels (l : List Entry) : List Row := l.map (label l)

theorem omit_iff (a t : Key) (h : List Key) :
    a ∈ h.filter (fun b => b != t) ↔ a ∈ h ∧ a ≠ t := by simp

theorem found {g : Nets} {p q t : Key} {f : Key → Prop}
    (np : p ≠ t) (nq : q ≠ t) (hp : f p) (hq : ¬f q)
    (mono : ∀ h ∈ g, ∀ a ∈ h, a ≠ t → ∀ b ∈ h, b ≠ t → (f a ↔ f b)) :
    pick g p q ≠ p ∧ pick g p q ≠ q ∧ q ∉ connected p (omitName g (pick g p q)) := by
  have someKey : ∃ u ∈ candidates g, p ≠ u ∧ q ≠ u ∧
      ∀ h ∈ g, ∀ a ∈ h, a ≠ u → a ≠ t := by
    by_cases yes : t ∈ g.flatten
    · exact ⟨t,by simp [candidates,yes],np,nq,fun _ _ _ _ => id⟩
    have spare : ∃ u ∈ candidates g, p ≠ u ∧ q ≠ u := by
      by_cases a : p = (0,0) ∨ q = (0,0)
      · by_cases b : p = (0,1) ∨ q = (0,1)
        · exact ⟨(0,2),by simp [candidates],by grind,by grind⟩
        exact ⟨(0,1),by simp [candidates],by tauto,by tauto⟩
      exact ⟨(0,0),by simp [candidates],by tauto,by tauto⟩
    obtain ⟨u,hu,u1,u2⟩ := spare
    exact ⟨u,hu,u1,u2,fun h hg a ha _ e => yes (List.mem_flatten.mpr ⟨h,hg,e ▸ ha⟩)⟩
  obtain ⟨u,hu,npu,nqu,safe⟩ := someKey
  have apart : q ∉ connected p (omitName g u) := by
    intro hq'
    apply hq
    refine preserve hp ?_ hq'
    intro l hl a ha b hb
    obtain ⟨h,hg,rfl⟩ := List.mem_map.mp hl
    obtain ⟨ma,na⟩ := (omit_iff _ _ _).mp ha
    obtain ⟨mb,nb⟩ := (omit_iff _ _ _).mp hb
    exact (mono h hg a ma (safe h hg a ma na) b mb (safe h hg b mb nb)).mp
  have mem : u ∈ (candidates g).filter (check g p q) := by
    exact List.mem_filter.mpr ⟨hu,by simp [check,npu,nqu,apart]⟩
  have lead : pick g p q ∈ (candidates g).filter (check g p q) := by
    unfold pick
    generalize (candidates g).filter (check g p q) = l at mem ⊢
    cases l <;> simp_all only [List.not_mem_nil,List.headD_cons,List.mem_cons,true_or]
  have test := (List.mem_filter.mp lead).2
  simp [check] at test
  exact ⟨Ne.symm test.1.1,Ne.symm test.1.2,test.2⟩

variable {ι : Type*} [LinearOrder ι] {a : ι → Entry} {l : List ι}

theorem prior_mem (ord : ∀ i ∈ l, ∀ j ∈ l, (a i).1 < (a j).1 ↔ i < j)
    {i : ι} (hi : i ∈ l) (h : List Key) :
    h ∈ prior (l.map a) (a i) ↔ ∃ j ∈ l, j < i ∧ (a j).2.2.2 = h := by
  constructor
  · intro entry
    obtain ⟨b,hb,e⟩ := List.mem_map.mp entry
    obtain ⟨hb,n⟩ := List.mem_filter.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact ⟨j,hj,(ord j hj i hi).mp (of_decide_eq_true n),e⟩
  rintro ⟨j,hj,lt,rfl⟩
  exact List.mem_map.mpr ⟨a j,List.mem_filter.mpr ⟨List.mem_map_of_mem hj,
    decide_eq_true ((ord j hj i hi).mpr lt)⟩,rfl⟩

theorem marked (ord : ∀ i ∈ l, ∀ j ∈ l, (a i).1 < (a j).1 ↔ i < j)
    (M : MarkedCuts l.toFinset (fun i => (a i).2.2.2.toFinset)
      (fun i => (a i).2.1) (fun i => (a i).2.2.1)) :
    Mark l.toFinset (fun i => (a i).2.2.2.toFinset) (label (l.map a) ∘ a) := by
  have safe (i) (hi : i ∈ l.toFinset) :
      let p := (a i).2.1
      let q := (a i).2.2.1
      let g := prior (l.map a) (a i)
      pick g p q ≠ p ∧ pick g p q ≠ q ∧ q ∉ connected p (omitName g (pick g p q)) := by
    obtain ⟨_,_,t,f,np,nq,hp,hq,mono⟩ := M i hi
    apply found np nq hp hq
    intro h hh b hb nb c hc nc
    obtain ⟨j,hj,lt,rfl⟩ := (prior_mem ord (List.mem_toFinset.mp hi) h).mp hh
    exact mono j (List.mem_toFinset.mpr hj) lt b (List.mem_toFinset.mpr hb) nb
      c (List.mem_toFinset.mpr hc) nc
  refine ⟨?_,fun i hi => (M i hi).1,fun i hi => (M i hi).2.1,
    fun i hi => (safe i hi).1.symm,fun i hi => (safe i hi).2.1.symm,
    fun i _ => List.contains_iff_mem.mpr (origin ..),?_,?_⟩
  · intro i hi j hj e
    change (a i).1 = (a j).1 at e
    have mi := List.mem_toFinset.mp hi
    have mj := List.mem_toFinset.mp hj
    exact le_antisymm (le_of_not_gt fun h => e.symm.not_lt ((ord j mj i mi).mpr h))
      (le_of_not_gt fun h => e.not_lt ((ord i mi j mj).mpr h))
  · intro i hi
    exact Bool.eq_false_iff.mpr fun on => (safe i hi).2.2 (List.contains_iff_mem.mp on)
  intro i hi j hj lt b hb nb c hc nc
  let g := prior (l.map a) (a i)
  let t := pick g (a i).2.1 (a i).2.2.1
  have h : (a j).2.2.2 ∈ g := (prior_mem ord (List.mem_toFinset.mp hi) _).mpr
    ⟨j,List.mem_toFinset.mp hj,lt,rfl⟩
  have sub := List.mem_map_of_mem (f:=fun h : List Key => h.filter (fun b => b != t)) h
  have mb := (omit_iff b t _).mpr ⟨List.mem_toFinset.mp hb,nb⟩
  have mc := (omit_iff c t _).mpr ⟨List.mem_toFinset.mp hc,nc⟩
  apply Bool.eq_iff_iff.mpr
  rw [shade,shade,List.contains_iff_mem,List.contains_iff_mem]
  exact ⟨transfer (g:=omitName g t) sub mb mc,transfer (g:=omitName g t) sub mc mb⟩

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.marked
