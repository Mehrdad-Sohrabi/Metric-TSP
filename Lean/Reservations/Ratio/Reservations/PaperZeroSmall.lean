import Reservations.PaperZeroLarge

/-!
# Singleton and pair cuts at marked type-zero vertices

For a disconnected pair only a common eligible neighbor can cause
a loss relative to the separate singleton inequalities. On an edge
the non-tight interval tolerates every cost up to 3/2, falling to
6/5 in the presence of a deficit. Tight endpoints both have scale
three except for the special E row.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

def burden (K : Finset J) := ∑ i,T.net K i

def tightPair (j k : J) := zeroOwner D j ∧ zeroOwner D k ∧ adj D j k ∧ 5/2 < T.burden {j,k}

def specialNode (j : J) := ∃ k,T.tightPair j k

def clash (j k : J) := ∃ i, touched D {j} i ∧ touched D {k} i ∧ 0 < T.room i

def specialEnd (j k : J) := T.scale j = 3 ∨
  (T.scale j = 5/2 ∧ T.room j = 19/10 ∧ 17/8 ≤ T.room k)

structure Small : Prop where
  special : ∀ j,zeroOwner D j → T.room j < 2 → T.burden {j} ≤ 3/2
  shared : ∀ j k,zeroOwner D j → zeroOwner D k → j ≠ k → ¬adj D j k →
    T.room j < 2 → T.clash j k → T.burden {j,k} ≤ 3
  tight : ∀ j k,zeroOwner D j → zeroOwner D k → adj D j k →
    5/2 < T.burden {j,k} → T.specialEnd j k

theorem separate_sum (ne : j ≠ k) (off : ¬ T.clash j k) :
    T.burden {j,k} ≤ T.burden {j} + T.burden {k} := by
  unfold burden
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have both : touched D {j,k} i ↔ touched D {j} i ∨ touched D {k} i := by
    simp only [touched,mem_insert,mem_singleton]
    grind
  have clear {a : J} (nz : ¬zeroOwner D i) (no : ¬touched D {a} i) : T.bill i a = 0 :=
    T.bill_off fun e => no ⟨nz,a,mem_singleton_self _,e⟩
  by_cases left : touched D {j} i
  · by_cases right : touched D {k} i
    · have zero : T.room i = 0 := (le_of_not_gt fun p => off ⟨i,left,right,p⟩).antisymm (T.nn i)
      simp [net,both,left,right,ne,zero]
    simp [net,both,left,right,ne,clear left.1 right]
  by_cases right : touched D {k} i
  · simp [net,both,left,right,ne,clear right.1 left]
  simp [net,both,left,right]

theorem pair_internal (ne : j ≠ k) : T.internal {j,k} = T.bill j k := by
  simp only [internal,sum_insert (notMem_singleton.mpr ne),sum_singleton,T.self_zero,T.bill_symm k j]
  ring

theorem pair_count (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (pv : SparsePivots D) (z : zeroOwner D j) (y : zeroOwner D k)
    (a : atTop D M {j,k}) (ne : j ≠ k) :
    T.burden {j,k} ≤ 4 - ind (adj D j k) := by
  have zz : ∀ i ∈ ({j,k} : Finset J),zeroOwner D i := by simp [z,y]
  have cap := T.count reg hh ex ready pv zz a
  have db : 0 ≤ ∑ i ∈ outer D M {j,k},ind (D.Double i) := sum_nonneg fun _ _ => ind_nonneg _
  have pair : adj D k j ↔ adj D j k := ⟨adj_symm,adj_symm⟩
  simp only [incidences,degree,sum_insert (notMem_singleton.mpr ne),sum_singleton,
    ind_zeroP (not_loop D _),pair,card_insert_of_notMem (notMem_singleton.mpr ne),
    card_singleton,Nat.cast_add,Nat.cast_one] at cap
  unfold burden
  linarith only [db,cap]

theorem min_deficit (H : T.Edges) (z : zeroOwner D j) (deficit : T.room j < 2) :
    5/2 ≤ T.scale j := by
  rcases H.rows _ z with h|h|h|h|h <;> linarith only [h.1,h.2,deficit]

theorem adjacent_easy (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : zeroOwner D j) (y : zeroOwner D k) (e : adj D j k)
    (lt : T.burden {j,k} ≤ 5/2) :
    T.bill j k + T.burden {j,k} ≤ T.room j + T.room k := by
  have small : T.room j < 2 ∨ T.room k < 2 → 5/2 ≤ T.scale j ∧ 5/2 ≤ T.scale k := by
    rintro (d|d)
    · have x := H.low _ _ z y e (.inr d)
      exact ⟨T.min_deficit H z d,by linarith only [x.1]⟩
    have x := H.low _ _ y z (adj_symm e) (.inr d)
    exact ⟨by linarith only [x.1],T.min_deficit H y d⟩
  obtain ⟨r,h⟩ := e
  have cap := cap_three reg hh Z z k r
  by_cases low : T.room j < 2 ∨ T.room k < 2
  · obtain ⟨pj,pk⟩ := small low
    have edge : T.bill j k ≤ 6/5 := by
      rw [T.internal_at hh z y h]
      exact max_le ((div_le_iff₀ (T.pos _)).mpr (by linarith only [pj,cap]))
        ((div_le_iff₀ (T.pos _)).mpr (by linarith only [pk,cap]))
    linarith only [T.cap_min H z,T.cap_min H y,lt,edge]
  have edge : T.bill j k ≤ 3/2 := by
    rw [T.internal_at hh z y h]
    exact max_le ((div_le_iff₀ (T.pos _)).mpr (by linarith only [T.edge_bounds H z,cap]))
      ((div_le_iff₀ (T.pos _)).mpr (by linarith only [T.edge_bounds H y,cap]))
  push Not at low
  linarith only [low.1,low.2,lt,edge]

theorem tight_side (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : zeroOwner D j) (y : zeroOwner D k) (e : siteEdge D j k r)
    (h : T.specialEnd j k) (g : T.specialEnd k j) :
    cost Z j k r / T.scale j + 3 ≤ T.room j + T.room k := by
  have cap := cap_three reg hh Z z k r
  rcases h with sj|⟨sj,rj,rk⟩
  · have p : 47/24 ≤ T.room j := by
      rcases H.rows _ z with u|u|u|u|u <;> linarith only [sj,u.1,u.2]
    rw [sj]
    by_cases d : T.room j < 2
    · have q := (H.low _ _ z y ⟨r,e⟩ (.inr d)).2
      unfold extra at q
      linarith only [cap,p,q]
    by_cases b : T.room k < 2
    · have q := (H.low _ _ y z (adj_symm ⟨r,e⟩) (.inr b)).2
      unfold extra at q
      rcases g with sk|⟨_,_,p⟩
      · have a : 47/24 ≤ T.room k := by
          rcases H.rows _ y with u|u|u|u|u <;> linarith only [sk,u.1,u.2]
        linarith only [cap,q,a]
      linarith only [cap,p,T.cap_min H y]
    linarith only [cap,b,d]
  rw [sj]
  by_cases heavy : 5/2 < cost Z j k r
  · have gain := H.eHigh _ _ _ z y e (.inr rj) heavy
    linarith only [gain,rj,cap]
  linarith only [heavy,rj,rk]

theorem two_cut (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (pv : SparsePivots D) (H : T.Edges) (sm : T.Small)
    (singles : ∀ i,zeroOwner D i → T.burden {i} ≤ 2)
    (z : zeroOwner D j) (y : zeroOwner D k) (a : atTop D M {j,k}) (ne : j ≠ k) :
    T.internal {j,k} + T.burden {j,k} ≤ ∑ i ∈ ({j,k} : Finset J),T.room i := by
  have cnt := T.pair_count reg hh ex ready pv z y a ne
  rw [T.pair_internal ne,sum_insert (notMem_singleton.mpr ne),sum_singleton]
  by_cases e : adj D j k
  · rw [ind_oneP e] at cnt
    by_cases low : T.burden {j,k} ≤ 5/2
    · exact T.adjacent_easy reg hh H z y e low
    have b := sm.tight _ _ z y e (lt_of_not_ge low)
    have pair : ({k,j} : Finset J) = {j,k} := pair_comm k j
    have c := sm.tight _ _ y z (adj_symm e) (by rw [pair]; exact lt_of_not_ge low)
    obtain ⟨r,u⟩ := e
    have v := T.tight_side reg hh H z y u b c
    have w := T.tight_side reg hh H y z ((siteEdge_symm _ _ _ _).mp u) c b
    rw [cost,mass_symm Z k j] at w
    rw [T.internal_at hh z y u,← max_add_add_right]
    unfold cost at *
    exact max_le (by linarith only [v,cnt]) (by linarith only [w,cnt])
  rw [ind_zeroP e] at cnt
  rw [T.bill_off e,zero_add]
  have pay {i t : J} (x : zeroOwner D i) (w : zeroOwner D t) (off : ¬adj D i t)
      (nn : i ≠ t) (d : T.room i < 2) : T.burden {i,t} ≤ T.room i + T.room t := by
    by_cases b : T.clash i t
    · linarith only [sm.shared _ _ x w nn off d b,T.cap_min H x,T.cap_min H w]
    linarith only [T.separate_sum nn b,sm.special _ x d,singles _ w,T.cap_min H x,T.cap_min H w]
  by_cases d : T.room j < 2
  · exact pay z y e ne d
  by_cases h : T.room k < 2
  · rw [pair_comm j k,add_comm]
    exact pay y z (fun a => e (adj_symm a)) ne.symm h
  linarith only [cnt,d,h]

theorem tested (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (H : T.Edges) (small : T.Small)
    (singles : ∀ i,zeroOwner D i → T.burden {i} ≤ 2)
    (sp : SparseMarked D) (pv : SparsePivots D) : T.Test := by
  refine T.by_level (fun K z non same => ?_)
  obtain ⟨M,a⟩ := marked_level reg hh z non same
  have pos := card_pos.mpr non
  by_cases one : K.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have zi := z i (mem_singleton_self _)
    change T.internal {i} + T.burden {i} ≤ _
    rw [internal,sum_singleton,sum_singleton,T.self_zero,zero_div,zero_add,sum_singleton]
    by_cases d : T.room i < 2
    · linarith only [small.special i zi d,T.cap_min H zi]
    exact (singles i zi).trans (le_of_not_gt d)
  by_cases two : K.card = 2
  · obtain ⟨j,k,ne,rfl⟩ := card_eq_two.mp two
    exact T.two_cut reg hh ex ready pv H small singles (z j (by simp)) (z k (by simp)) a ne
  exact T.large reg hh ex ready H sp pv z a (by omega)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.tested
