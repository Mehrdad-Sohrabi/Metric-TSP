import Reservations.Panel
import Reservations.Traffic

/-!
# Realizing a support of exchanges

A substitution contributes a fresh multiset even when it has the same
label as an original. An unreserved original is kept in at most one
position inside a support. The parity pattern is deduced from these
operations on the actual graph.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ : ℝ} {k : ℕ}

inductive Play (n : ℕ) where
  | idle
  | hold (e : Label n)
  | keep (e : Label n)
  | swap (e : Label n)

namespace Play

def active : Play n → Bool
  | .idle => false
  | _ => true

def old : Play n → Edges n
  | .keep e => {e}
  | _ => 0

def fresh : Play n → Edges n
  | .swap e => {e}
  | _ => 0

def Good (L : Finset (Label n)) (P U : Shore n) : Play n → Prop
  | .idle => True
  | .hold e | .keep e => e ∈ L
  | .swap e => e ∈ inner P U

end Play
namespace Panel
variable (t : Panel G W P U c s ρ k)

def move : Play n → Move n
  | .idle => ⟨0,0,t.positive.choose,false⟩
  | .hold e => ⟨t.L.val,t.A,e,true⟩
  | .keep e | .swap e => ⟨t.L.val,t.A + {e},e,false⟩

theorem valid {a : Play n} (good : Play.Good t.L P U a) : (t.move a).Sound G P U := by
  cases a with
  | idle =>
    refine ⟨by simp [move],by simp [move],by simp [move],by simp [move],
      by simp [move],by simp [move],?_⟩
    simpa [move,Move.held] using t.base
  | hold e =>
    refine ⟨t.sub,fun f hf => t.rem f (mem_val.mp hf),fun f hf => (t.repair f hf).1,
      fun _ => t.free,fun _ f hf => (t.repair f hf).2, fun _ => t.rem e good,?_⟩
    simpa [move,Move.held] using t.connect e (t.rem e good)
  | keep e | swap e =>
    have he : e ∈ inner P U := by first | exact t.rem e good | exact good
    refine ⟨t.sub,fun f hf => t.rem f (mem_val.mp hf),?_,
      by simp [move],by simp [move],by simp [move],?_⟩
    · intro f hf
      rcases Multiset.mem_add.mp hf with hf|hf
      · exact (t.repair f hf).1
      · obtain rfl := Multiset.mem_singleton.mp hf; exact (mem_inter.mp he).2
    · simpa [move,Move.held,add_assoc] using t.connect e he

theorem protected_move {a : Play n} (good : Play.Good t.L P U a)
    {Q : Shore n} (hq : Q ⊆ P) (side : Q ⊆ U ∨ Disjoint Q U) (ht : InducesTreeOn Q W) :
    ∀ f ∈ (t.move a).add, f ∉ internalEdges Q := by
  cases a with
  | idle => simp [move]
  | hold e => exact t.guard _ hq side ht
  | keep e | swap e =>
    have he : e ∈ inner P U := by first | exact t.rem e good | exact good
    intro f hf
    rcases Multiset.mem_add.mp hf with hf|hf
    · exact t.guard _ hq side ht _ hf
    · obtain rfl := Multiset.mem_singleton.mp hf
      exact fun hi => side_no_cross side hi (mem_inter.mp he).1

theorem raw_count (a : Play n) (E : Finset (Label n)) :
    bit (count (t.move a).del E + count (t.move a).add E) =
      (((a.active && bit (count t.A E)) ^^
        ((a.active && bit (count t.L.val E)) ^^ bit (count a.old E))) ^^
        bit (count a.fresh E)) := by
  have z : count (0 : Edges n) E = 0 := rfl
  cases a <;> simp [move,Play.active,Play.fresh,Play.old,z,bit_zero,count_add,
    bit_add,Bool.xor_comm,Bool.xor_left_comm]

theorem keep_mem {a : Play n} (good : Play.Good t.L P U a) {E : Finset (Label n)}
    (h : bit (count a.old E) = true) : ∃ e ∈ t.L, e ∈ E ∧ a = .keep e := by
  cases a with
  | keep e =>
    refine ⟨e,good,?_,rfl⟩
    by_contra hn
    simp [Play.old,count,Multiset.filter_singleton,hn,bit] at h
  | _ => simp [Play.old,count,bit] at h

def Unique (a : Position → Play n) : Prop :=
  ∀ p q e, a p = .keep e → a q = .keep e → p = q

def Shape (A : Edges n) (a : Position → Play n) : Prop :=
  (∃ r, ∀ p, (a p).active = Exterior.support r p) ∨
  (A = 0 ∧ ∃ q, ∀ p, (a p).active = decide (p = q))

variable {a : Position → Play n}

theorem loss_pattern (good : ∀ p, Play.Good t.L P U (a p))
    (shape : Shape t.A a) (unique : Unique a)
    {E : Finset (Label n)} (one : count G E = 1) :
    ∃ l : Loss, (¬Touch G P U E → l = .none) ∧
      ∀ p, (((a p).active && bit (count t.L.val E)) ^^ bit (count (a p).old E)) =
        l.lost p := by
  have sub : count t.L.val E ≤ count G E := by
    have hh := congrArg (fun F => count F E) (Multiset.sub_add_cancel t.sub)
    simp only [count_add] at hh
    omega
  by_cases touched : ∃ e ∈ t.L, e ∈ E
  · obtain ⟨e,he,he'⟩ := touched
    have hm : e ∈ G := Multiset.mem_of_le t.sub (mem_val.mpr he)
    have touch : Touch G P U E := ⟨e,hm,t.rem e he,he'⟩
    have eq : count t.L.val E = 1 := by
      have hpos : 0 < count t.L.val E := by
        have hf : e ∈ t.L.val.filter (fun f => f ∈ E) := Multiset.mem_filter.mpr ⟨mem_val.mpr he,he'⟩
        exact Multiset.card_pos.mpr (fun h => by rw [h] at hf; simp at hf)
      omega
    have hs (p : Position) : bit (count (a p).old E) = decide (a p = .keep e) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · intro hp
        obtain ⟨f,hf,hf',hpf⟩ := t.keep_mem (good p) hp
        obtain ⟨w,hw⟩ := singleton_label one
        have hfe := (hw f (Multiset.mem_of_le t.sub (mem_val.mpr hf)) hf').trans (hw e hm he').symm
        rwa [hfe] at hpf
      · intro hp
        simp [hp,Play.old,count,Multiset.filter_singleton,he',bit]
    simp only [eq,bit_one,Bool.and_true,hs]
    by_cases hex : ∃ q, a q = .keep e
    · obtain ⟨q,hq⟩ := hex
      have hactive : (a q).active = true := by rw [hq]; rfl
      have ee (p : Position) : (a p = .keep e) ↔ p = q :=
        ⟨fun hp => unique p q e hp hq,fun h => h.symm ▸ hq⟩
      rcases shape with ⟨r,h⟩ | ⟨_,w,h⟩
      · have hr := (h q).symm.trans hactive
        refine ⟨.punctured r q hr,fun hn => (hn touch).elim,fun p => ?_⟩
        by_cases hp : p = q
        · subst p; simp [h,ee,Loss.lost,hr]
        · simp [h,ee,Loss.lost,hp]
      · have hw := of_decide_eq_true ((h q).symm.trans hactive)
        subst w
        exact ⟨.none,fun _ => rfl,by simp [h,ee,Loss.lost]⟩
    · push Not at hex
      rcases shape with ⟨r,h⟩ | ⟨_,q,h⟩
      · exact ⟨.full r,fun hn => (hn touch).elim,by simp [h,hex,Loss.lost]⟩
      · exact ⟨.point q,fun hn => (hn touch).elim,by simp [h,hex,Loss.lost]⟩
  · have hz : count t.L.val E = 0 := count_zero fun e he he' => touched ⟨e,mem_val.mp he,he'⟩
    have z (p : Position) : bit (count (a p).old E) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨e,he,he',_⟩ := t.keep_mem (good p) h
      exact touched ⟨e,he,he'⟩
    exact ⟨.none,fun _ => rfl,by simp [z,hz,bit_zero,Loss.lost]⟩

theorem traffic (good : ∀ p, Play.Good t.L P U (a p))
    (shape : Shape t.A a) (unique : Unique a) :
    Traffic G P U (fun p => t.move (a p)) (fun p => (a p).fresh) := by
  refine ⟨fun p => t.valid (good p),fun E one => ?_⟩
  obtain ⟨l,ht,h⟩ := t.loss_pattern good shape unique one
  have reps : ∃ rs : List Position, ∀ p,
      ((a p).active && bit (count t.A E)) = repairParity rs p := by
    rcases shape with ⟨r,hr⟩ | ⟨hz,_⟩
    · by_cases h : bit (count t.A E)
      · exact ⟨[r],by simp [repairParity,hr,h]⟩
      · exact ⟨[],by simp [repairParity,h]⟩
    · exact ⟨[],by simp [hz,count,bit,repairParity]⟩
  obtain ⟨rs,hrs⟩ := reps
  refine ⟨rs,l,ht,fun p => ?_⟩
  rw [t.raw_count,hrs,h]
end Panel
end Reservations.Exterior.Exchange
