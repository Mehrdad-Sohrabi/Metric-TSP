import CloudSecondJobsTime
import CloudCoverCompressionSize
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Prefix bounds for the streaming sampler. Splitting increases each
seed length linearly in the encoded job size. Compression bounds the
population and adds only a polynomial number of bits to each mass. -/
namespace Reservations.Paper.Fair.Search.Select
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 1400000
set_option maxRecDepth 10200

theorem overwrite_size {α : Type} [BEq α] (e : α ↪ List Bool) (x : α) (b : Bool) (v : List α) :
    (encList e (overwrite x b v)).length ≤ (encList e v).length + 2*(e x).length + 1 := by
  have h := length_encList_sublist e
    (List.filter_sublist (p:=fun y => !(y == x)) (l:=v))
  cases b <;> simp only [overwrite,Bool.false_eq_true,ite_false,ite_true,
    encList_cons,List.length_append,length_frame] <;> omega

theorem toggle_size (i : ℕ) (b : Bool) (v : Bits) :
    (nodeCode (toggle i b v)).length ≤ (nodeCode v).length + 2*(encNat i).length + 1 := by
  cases b
  · simp [toggle]; omega
  exact overwrite_size encNat _ _ _

theorem operate_size (a : Job) (b : Bool) (s : Seed) :
    (seedEnc (operate a b s)).length ≤ (seedEnc s).length + 8*(jobEnc a).length + 10 := by
  have h := overwrite_size keyEnc (a.2,a.1.2) b s.1
  have bit : (encBool a.1.2).length = 1 := by cases a.1.2 <;> rfl
  have u := toggle_size a.2 b s.2.1
  have v := toggle_size a.2 b s.2.2
  change (flagsEnc (overwrite (a.2,a.1.2) b s.1)).length ≤
    (flagsEnc s.1).length + 2*(keyEnc (a.2,a.1.2)).length+1 at h
  rw [show (keyEnc (a.2,a.1.2)).length = 2*(encNat a.2).length + 1 + 1 by
    simp only [keyEnc,length_encPair,bit]] at h
  unfold operate
  split_ifs <;> simp only [seedEnc,jobEnc,length_encPair] <;> omega

theorem copies_size (a : Job) (b : Bool) {m M : ℕ} (hm : (encNat m).length ≤ M) :
    (encNat (copies a b * m)).length ≤ M+4 := by
  have hz : copies a b < 2^4 := by unfold copies; split_ifs <;> decide
  rw [length_encNat_eq_size] at hm ⊢
  apply Nat.size_le.mpr
  rw [Nat.add_comm,pow_add]
  exact Nat.mul_lt_mul'' hz (Nat.size_le.mp hm)

theorem branch_length (a : Job) (L : Pool) :
    (branch a L).length = 2*L.length := by
  unfold branch
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2+_ = _
    omega

def Small (L : Pool) (M : ℕ) :=
  ∀ s ∈ L, (seedEnc s.1).length ≤ M ∧ (encNat s.2).length ≤ M

theorem branch_small {a : Job} {L : Pool} {A M : ℕ}
    (ha : (jobEnc a).length ≤ A) (h : Small L M) :
    Small (branch a L) (M + (8*A+10)) := by
  intro y hy
  obtain ⟨s,hs,hys⟩ := List.mem_flatMap.mp hy
  have hb (b : Bool) :
      (seedEnc (operate a b s.1)).length ≤ M+(8*A+10) ∧
      (encNat (copies a b*s.2)).length ≤ M+(8*A+10) := by
    have g := operate_size a b s.1
    have u := (h _ hs).1
    have v := copies_size a b (h _ hs).2
    omega
  simp only [duplicate,List.mem_cons,List.not_mem_nil,or_false] at hys
  rcases hys with rfl|rfl
  · exact hb false
  exact hb true

def Limit (f : Compression) (P : ℕ → ℕ) :=
  ∀ n M A (T : List TaggedSeed), n+T.length ≤ A →
    (∀ s ∈ T, (encNat s.1.2).length ≤ M) →
    ∀ y ∈ f n T, (encNat y.2).length ≤ M + P A

theorem limit_of_growth {f : Compression} (hf : CompressionGrowth f) :
    ∃ P : ℕ → ℕ, PolyBounded id P ∧ Limit f P := by
  obtain ⟨Q,hq,g⟩ := hf
  obtain ⟨c,d,ho⟩ := hq.exists_le
  refine ⟨fun a => c*(a+1)^d, (PolyBounded.const c).mul
    ((PolyBounded.self.add (.const 1)).pow d),?_⟩
  intro n M A T ht hm y hy
  exact (g _ _ _ hm _ hy).trans (Nat.add_le_add_left
    ((ho _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) d))) M)

variable {f : Compression} {p : Book} {π : Reduction} {C : Matrix} {P : ℕ → ℕ} {A M : ℕ}

theorem compress_small (hf : CompressionExact f) (hg : Limit f P)
    {L : Pool} (ht : C.length + L.length ≤ A) (hm : Small L M) :
    Small (compress f p π C L) (M + P A) := by
  intro y hy
  let T := L.map (tagSeed p π C)
  have h₁ : C.length + T.length ≤ A := by simpa only [T,List.length_map] using ht
  have h₂ : ∀ s ∈ T, (encNat s.1.2).length ≤ M := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    exact (hm _ hx).2
  obtain ⟨x,hx,eq⟩ := hf.kept C.length T y hy
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  refine ⟨?_, hg _ _ _ _ h₁ h₂ y hy⟩
  rw [eq]
  exact (hm _ hs).1.trans (Nat.le_add_right _ _)

def increase (P : ℕ → ℕ) (A : ℕ) := 8*A+10+P (3*A+2)

theorem process_bound (hf : CompressionExact f) (hg : Limit f P)
    {L : Pool} {a : Job} (hc : C.length ≤ A) (hl : L.length ≤ A+1)
    (ha : (jobEnc a).length ≤ A) (hm : Small L M) :
    (process f p π C L a).length ≤ A+1 ∧
      Small (process f p π C L a) (M + increase P A) := by
  refine ⟨(hf.short C.length _).trans (Nat.succ_le_succ hc),?_⟩
  rw [increase,← Nat.add_assoc]
  exact compress_small hf hg (by rw [branch_length]; omega) (branch_small ha hm)

theorem trace_small (hf : CompressionExact f) (hg : Limit f P)
    {J : List Job} (hc : C.length ≤ A) (hj : (jobsEnc J).length ≤ A)
    (i : ℕ) (hi : i ≤ J.length) :
    let L := (J.take i).foldl (process f p π C) initial
    L.length ≤ A+1 ∧ Small L (2 + i * increase P A) := by
  induction i with
  | zero =>
    simp only [List.take_zero,List.foldl_nil,Nat.zero_mul,Nat.add_zero]
    refine ⟨Nat.succ_le_succ (Nat.zero_le _),?_⟩
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    decide
  | succ i ih =>
    have h := ih (by omega)
    have hj' : (jobEnc J[i]).length ≤ A := (Reduce.member_size jobEnc
      (List.getElem_mem _)).trans hj
    simp only [List.take_succ_eq_append_getElem (show i < J.length from hi),List.foldl_append,
      List.foldl_cons,List.foldl_nil,Nat.succ_mul,← Nat.add_assoc]
    exact process_bound hf hg hc h.1 hj' h.2

def space (P : ℕ → ℕ) (A : ℕ) :=
  (A+1)*(2*(3*(2+A*increase P A)+1)+1)

theorem space_poly (hp : PolyBounded id P) :
    PolyBounded id (space P) := by
  have t : PolyBounded id (increase P) :=
    (((PolyBounded.const 8).mul .self).add (.const 10)).add
      (hp.comp (g:=fun x => 3*x+2) (((PolyBounded.const 3).mul .self).add (.const 2)))
  have b := (PolyBounded.const 2).add (PolyBounded.self.mul t)
  have c := ((PolyBounded.const 3).mul b).add (.const 1)
  exact (PolyBounded.self.add (.const 1)).mul (((PolyBounded.const 2).mul c).add (.const 1))

theorem trace_size (hf : CompressionExact f) (hg : Limit f P)
    {J : List Job} (hc : C.length ≤ A) (hj : (jobsEnc J).length ≤ A)
    (i : ℕ) (hi : i ≤ J.length) :
    (poolEnc ((J.take i).foldl (process f p π C) initial)).length ≤ space P A := by
  obtain ⟨l,h⟩ := trace_small (p:=p) (π:=π) hf hg hc hj i hi
  have hi' := hi.trans ((length_le_length_encList jobEnc J).trans hj)
  have ht := Nat.mul_le_mul_right (increase P A) hi'
  refine (Reduce.list_size _ _ (m:=3*(2+A*increase P A)+1) ?_).trans
    (Nat.mul_le_mul_right _ l)
  intro s hs
  obtain ⟨u,v⟩ := h _ hs
  simp only [seedMassEnc,length_encPair] at u ⊢
  omega

end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.trace_size
#print axioms Reservations.Paper.Fair.Search.Select.space_poly
