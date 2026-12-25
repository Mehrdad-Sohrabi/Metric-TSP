import CloudSecondMoment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All literals needed by the conditional mean calculations. The same
menu serves at every stage, independently of the current sample. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

namespace Select
abbrev Probe := (Bool × Bool) × Bits × ℕ × Bool
abbrev Column := List (Probe × Bool)
abbrev Matrix := List Column

def probes (p : Book) (d : ℕ) : List Probe :=
  (combinations p.1.1 (forms p) d).flatMap (fun v =>
    [((false,false),v,0,false),((false,true),v,0,false)]) ++
  p.2.1.2.flatMap fun o =>
    [((true,false),[],o.1.1,false),((true,true),[],o.1.1,false),((true,true),[],o.1.1,true)]

def observe (p : Book) (π : Reduction) (s : Seed) (z : Probe) :=
  let tag := z.1
  let q := z.2.1
  let j := z.2.2.1
  let b := z.2.2.2
  if tag.1 then
    if tag.2 then s.1.contains (j,b) else s.2.2.contains j
  else if tag.2 then
    divides p.1.1 (lanes p (selectiveRun (assemble p π s.1) p s.2.1 s.2.2 p.1.1)) q
  else eval p.1.1 s.2.1 q

def extendColumn (z : Probe) (q : Column) : Matrix :=
  [(z,false)::q,(z,true)::q]

def columns (L : List Probe) : ℕ → Matrix
  | 0 => [[]]
  | n+1 => [] :: L.flatMap fun z => (columns L n).flatMap (extendColumn z)

def entry (p : Book) (π : Reduction) (s : Seed) (q : Column) :=
  q.all (fun t => observe p π s t.1 == t.2)

def tagSeed (p : Book) (π : Reduction) (M : Matrix) (s : SeedMass) : TaggedSeed :=
  (s,M.map (entry p π s.1))

def compress (f : Compression) (p : Book) (π : Reduction) (M : Matrix) (L : Pool) :=
  f M.length (L.map (tagSeed p π M))

theorem mem_columns {L : List Probe} {n : ℕ} {q : Column}
    (hl : q.length ≤ n) (hq : ∀ t ∈ q, t.1 ∈ L) : q ∈ columns L n := by
  induction n generalizing q with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact List.mem_singleton_self _
  | succ n ih =>
    cases q with
    | nil => rw [columns]; exact List.mem_cons_self
    | cons a q =>
      obtain ⟨z,b⟩ := a
      rw [columns]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨z,hq _ List.mem_cons_self,List.mem_flatMap.mpr ⟨q,ih (by simpa using hl)
          (fun _ h => hq _ (List.mem_cons_of_mem _ h)),?_⟩⟩)
      cases b <;> simp [extendColumn]

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {π : Reduction} {C : Source D}
def unpack (D : System I J A) (own : J → Owner) (s : Seed) : Outcome J A :=
  ⟨Fair.mask D s.2.1,fun j => s.2.2.contains (own j).1.1,
    fun t => Pulse.word (s.1.contains ((own t.1).1.1,t.2))⟩

theorem flashes (s : Seed) :
    Flashes s.1 own (unpack D own s).ω :=
  fun _ _ => (Pulse.word_iff _).symm

def code (D : System I J A) (own : J → Owner) : Test J A → Probe
  | .mask a => ((false,false),queryAt D D.n a,0,false)
  | .span a => ((false,true),queryAt D D.n a,0,false)
  | .bit j => ((true,false),[],(own j).1.1,false)
  | .extra j b => ((true,true),[],(own j).1.1,b)

theorem combinations_include (hb : ∀ i,D.Below D.n (D.raw i))
    {L : Rows} (h : ∀ i, query D i ∈ L) (m d : ℕ) {a : A} (ha : Short D d a) :
    queryAt D D.n a ∈ combinations (D.n+m) L d := by
  obtain ⟨xs,hx,rfl⟩ := ha
  induction d generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
    simp [combinations,queryAt]
  | succ d ih =>
    rw [combinations]
    cases xs with
    | nil =>
      have q := ih [] (by simp)
      simp only [List.map_nil,List.sum_nil] at q ⊢
      have b : D.Below D.n (0 : A) := by simp [Below]
      have h₀ : queryAt D D.n (0 : A) = [] := by simp [queryAt]
      refine List.mem_flatMap.mpr
        ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,q,?_⟩⟩
      simpa only [h₀,add_zero] using query_sum (m:=m) b b
    | cons i xs =>
      have lo : xs.length ≤ d := by simpa using hx
      have q := ih xs lo
      rw [List.map_cons,List.sum_cons]
      refine List.mem_flatMap.mpr
        ⟨_,List.mem_cons_of_mem _ (h i),List.mem_map.mpr ⟨_,q,?_⟩⟩
      exact query_sum (hb _) (Short.below (k:=d) ⟨_,lo,rfl⟩ hb)

variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hπ : Reflects π D own C.δ)
include h hb

theorem code_mem {k : ℕ} {t : Test J A} (ht : Valid D k t) :
    code D own t ∈ probes p widthLimit := by
  rw [probes,h.width]
  cases t with
  | mask a =>
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨_,combinations_include hb h.queries.1 m _ ht,List.mem_cons_self⟩))
  | span a =>
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨_,combinations_include hb h.queries.1 m _ ht.1,List.mem_cons_of_mem _ List.mem_cons_self⟩))
  | bit j =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(h.owner_mem _).mpr ⟨j,rfl⟩,List.mem_cons_self⟩))
  | extra j b =>
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(h.owner_mem _).mpr ⟨j,rfl⟩,?_⟩))
    cases b <;> simp [code]

omit hb in
theorem eval_unpack (s : Seed) (a : A) :
    eval p.1.1 s.2.1 (queryAt D D.n a) = true ↔ (unpack D own s).x a = 1 := by
  have hq : support (D.n+m) (queryAt D D.n a) = queryAt D D.n a := support_prefix D.n m _
  rw [h.width,eval_eq _ _ _ hq]
  change _ ↔ (pivot D (fun i => s.2.1.contains i.val) D.n) a = 1
  rw [pivot_eval D _ _ _ le_rfl]
  cases hit s.2.1 (queryAt D D.n a) <;> simp

omit hb in
theorem eval_rows (s : Seed) (i : I) :
    eval p.1.1 s.2.1 (row i).2.1 = true ↔ (unpack D own s).x (D.raw i) = 1 := by
  rw [h.form]; exact eval_unpack h _ _

include hc hπ

theorem observe_code {k : ℕ} {t : Test J A} (ht : Valid D k t) (s : Seed) :
    observe p π s (code D own t) = C.read (unpack D own s) t := by
  cases t with
  | mask a =>
    apply Bool.eq_iff_iff.mpr
    simp only [observe,code,Bool.false_eq_true,ite_false,Source.read,decide_eq_true_eq,eval_unpack h]
  | span a =>
    have hd (j) : s.2.2.contains (own j).1.1 = (unpack D own s).s j := rfl
    have eq := h.selectiveRun_spec hc hb (eval_rows h s) hd
      (h.assemble_spec hc hb C.hh hπ (flashes (D:=D) (own:=own) s)) p.1.1
    simp only [runR_full D _ _ _ p.1.1 (show D.n ≤ p.1.1 by rw [h.width];omega)] at eq
    apply Bool.eq_iff_iff.mpr
    simp only [observe,code,Bool.false_eq_true,ite_false,ite_true,Source.read,decide_eq_true_eq]
    exact h.divides_iff hc hb eq (separated_runR D _ _ _ _) (Short.below ht.1 hb)
  | bit j => rfl
  | extra j b =>
    apply Bool.eq_iff_iff.mpr
    simp only [observe,code,ite_true,Source.read,decide_eq_true_eq]
    exact flashes (D:=D) (own:=own) s j b

end
end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.observe_code
