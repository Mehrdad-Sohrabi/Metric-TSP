import Reservations.PathRankGreedy
import Reservations.PathSearch

/-! # Deterministic forest selection by predecessor connectivity

Fix a strict ordering by breaking ties among labels. For each candidate,
query connectivity in its full predecessor graph. Those queries are
independent. The proof compares their replies to a chain basis. The
basis itself is never used to compute an answer. -/
namespace Reservations.Paths.Graphic.Scan
open TSPGap Finset RecursiveTSP RecursiveTSP.Price SimpleGraph Search
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {m : ℕ} {β : Type*} [LinearOrder β] {F A : Labels m}
  {C : Finset (Labels m)} (key : Label m → β)

def prior (F : Labels m) (e : Label m) := F.filter fun f => key f < key e

def queries (F : Labels m) := F.image fun e => (prior key F e, e)

def select (ask : Labels m → Label m → Bool) (F : Labels m) :=
  F.filter fun e => ask (prior key F e) e = false

theorem query_count (F : Labels m) : (queries key F).card = F.card := by
  exact card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)

def Down (F A : Labels m) :=
  A ⊆ F ∧ ∀ e ∈ A, ∀ f ∈ F, key f ≤ key e → f ∈ A

/-- Every set closed under earlier priorities is spanned by the
selected labels inside it. -/
theorem selection (hf : F ⊆ TSPGap.edgeFinset m) (inj : Set.InjOn key F)
    (ask : Labels m → Label m → Bool)
    (ok : ∀ A e, ask A e = true ↔ joined A e) :
    Forest (select key ask F) F ∧ ∀ A, Down key F A → spans (select key ask F) A := by
  classical
  let D := F.powerset.filter (Down key F)
  have mem (A) : A ∈ D ↔ Down key F A := by
    rw [show D = _ from rfl,mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have top : F ∈ D := (mem F).mpr ⟨Subset.rfl,fun _ _ _ hf _ => hf⟩
  have co : comparable D := by
    intro A hA B hB
    obtain ⟨asub,ah⟩ := (mem A).mp hA
    obtain ⟨bsub,bh⟩ := (mem B).mp hB
    by_cases incl : A ⊆ B
    · exact .inl incl
    obtain ⟨e,he,ne⟩ := Set.not_subset.mp incl
    exact .inr fun f h => ah _ he _ (bsub h)
      (le_of_not_ge fun le => ne (bh _ h _ (asub he) le))
  obtain ⟨T,tree,span⟩ := chain hf top (fun _ h => ((mem _).mp h).1) co
  have eq : select key ask F = T := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      let e := s(u,v)
      by_cases he : e ∈ F
      · have ne : u ≠ v := by simpa [TSPGap.edgeFinset,e] using hf he
        have before : prior key F e ∈ D := by
          apply (mem _).mpr
          exact ⟨filter_subset _ _,fun _ h _ hf le =>
            mem_filter.mpr ⟨hf,lt_of_le_of_lt le (mem_filter.mp h).2⟩⟩
        have now : insert e (prior key F e) ∈ D := by
          apply (mem _).mpr
          refine ⟨insert_subset he (filter_subset _ _),?_⟩
          intro a ha b hb le
          by_cases bb : b = e
          · exact mem_insert.mpr (.inl bb)
          refine mem_insert_of_mem (mem_filter.mpr ⟨hb,?_⟩)
          rcases mem_insert.mp ha with rfl|h
          · exact le.lt_of_ne (fun eq => bb (inj hb he eq))
          exact le.trans_lt (mem_filter.mp h).2
        change e ∈ F.filter (fun f => ask (prior key F f) f = false) ↔ e ∈ T
        rw [mem_filter, and_iff_right he,← Bool.not_eq_true,ok]
        change ¬(edgeGraph (prior key F e)).Reachable u v ↔ e ∈ T
        constructor
        · intro no
          by_contra absent
          have hit : (edgeGraph (insert e (prior key F e))).Reachable u v :=
            (edgeGraph_adj.mpr ⟨mem_insert_self ..,ne⟩).reachable
          rw [← span _ now] at hit
          apply no
          refine hit.mono (edgeGraph_mono ?_)
          exact fun _ h => (mem_insert.mp (mem_inter.mp h).2).resolve_left
            (fun eq => absent (eq ▸ (mem_inter.mp h).1))
        intro hit path
        have cut := isAcyclic_iff_forall_adj_isBridge.mp tree.acyclic
          (edgeGraph_adj.mpr ⟨hit,ne⟩)
        apply isBridge_iff.mp cut
        rw [← span _ before] at path
        refine path.mono ?_
        intro a b h
        obtain ⟨p,q⟩ := edgeGraph_adj.mp h
        obtain ⟨t,lo⟩ := mem_inter.mp p
        exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨t,q⟩,
          fun eq => (mem_filter.mp lo).2.ne (congrArg key (Set.mem_singleton_iff.mp eq))⟩
      exact iff_of_false (fun h => he (filter_subset _ _ h)) (fun h => he (tree.sub h))
  rw [eq]
  exact ⟨tree,fun A h => span A ((mem _).mpr h)⟩


def chainKey (C : Finset (Labels m)) (tie : Label m → ℕ) (e : Label m) : ℕ ×ₗ ℕ :=
  toLex ((C.filter (fun A => e ∉ A)).card,tie e)

variable (tie : Label m → ℕ)

theorem chain_inj (it : Set.InjOn tie F) :
    Set.InjOn (chainKey C tie) F := by
  intro a ha b hb eq
  exact it ha hb (congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) eq)

theorem chain_down (co : comparable C) (sub : A ⊆ F)
    (member : A ∈ C) : Down (chainKey C tie) F A := by
  refine ⟨sub,?_⟩
  intro e he f _ hle
  by_contra miss
  have smaller : C.filter (fun D => e ∉ D) ⊂ C.filter (fun D => f ∉ D) := by
    constructor
    · intro D hd
      obtain ⟨inC,no⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨inC,fun hf => ?_⟩
      rcases co A member D inC with incl|incl
      · exact no (incl he)
      exact miss (incl hf)
    · exact fun h => (mem_filter.mp (h (mem_filter.mpr ⟨member,miss⟩))).2 he
  exact (not_lt.mpr hle) (Prod.Lex.lt_iff.mpr (.inl (card_lt_card smaller)))

/-- Rank edges by the number of stages which do not yet contain them,
breaking ties by any fixed distinct label numbers. -/
theorem chain_select (hf : F ⊆ TSPGap.edgeFinset m) (it : Set.InjOn tie F)
    (sub : ∀ A ∈ C, A ⊆ F) (co : comparable C)
    (ask : Labels m → Label m → Bool) (ok : ∀ A e, ask A e = true ↔ joined A e) :
    Forest (select (chainKey C tie) ask F) F ∧
      ∀ A ∈ C, spans (select (chainKey C tie) ask F) A := by
  obtain ⟨tree,span⟩ := selection (chainKey C tie) hf (chain_inj tie it) ask ok
  exact ⟨tree,fun A h => span _ (chain_down tie co (sub _ h) h)⟩

end Reservations.Paths.Graphic.Scan
#print axioms Reservations.Paths.Graphic.Scan.selection
#print axioms Reservations.Paths.Graphic.Scan.chain_select
