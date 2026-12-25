import Reservations.SpokeChoice

/-!
# Why an exchange always exists (Draft lines 4301–4316)

Three ingredients of the paper's argument, each in the form the procedure uses.

* **Counting** (`two_contacts_exist`): group the available spokes at a scheduled piece by
  their far branch. If no branch offers two different contacts, one good, then a branch
  with a good contact carries at most the per-contact cap (`0.367`), and the remaining
  spokes have no good contact, so by (eq:piece) they weigh at most `k + L_K`, using one
  degree unit if nonempty. With `cap ≤ k` the total is at most `k·d + L_K`, contradicting
  the schedule `m_K(s_K) > k·d_K(s_K) + L_K`.
* **The invariant** (`exchange_through`): an exchange whose cycle uses only labels through
  the price `s₀` keeps the components of the current labels through every price `s ≥ s₀`
  (together with any fixed labels). So "the current spoke forest through `s` spans the
  same components as all spokes through `s`" holds at every later scheduled price.
* **The degree** (`through_cut_exchange`): an exchange whose labels do not cross a piece
  leaves the labels crossing it, at every price, unchanged ("each earlier exchange changed
  spokes only at its own piece endpoint").

Assembled at one turn: by the invariant every available spoke at `K` ends in a branch
(`last_exit`, `in_branch_of_invariant`), and `exists_valid_of_forest` (through
`BranchView.exists_valid`) gives a good contact `v` with a valid exchange at `v`.
`invariant_kept` carries the invariant to later prices.

**The contact depends on the turn.** The good contact found is chosen at the piece's turn,
and it can depend on an earlier parity choice (`scratchF/contact_order.py`: at a later piece
`K` the only witness uses contact `w` after the near candidate at an earlier `K'`, and `v`
after the far one). `ForestData` fixes `E.U i = {contact i}` in advance, so
`ForestData.alwaysExists_of_views` needs (eq:piece) with only the designated contact
counted as good, which is stronger than the paper's.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
variable {n : ℕ}

/-- **Two choices exist.** Spokes `spokes` at a piece, each in a branch `br s` among
`branches` (the degree `d = |branches|`), at a contact `contact s` with weight `w s`. If every
contact carries at most `cap ≤ k`, every set of spokes without a good contact weighs at most
`k + L` (eq:piece), and the total exceeds `k·d + L` (the schedule), then some branch offers
two different contacts, one of them good. -/
theorem two_contacts_exist {σ β V : Type*} [DecidableEq β] [DecidableEq V]
    (spokes : Finset σ) (branches : Finset β) (br : σ → β) (contact : σ → V) (w : σ → ℝ)
    (good : V → Prop) {k L cap : ℝ}
    (hbr : ∀ s ∈ spokes, br s ∈ branches) (hw : ∀ s ∈ spokes, 0 ≤ w s)
    (hcap : ∀ v, ∑ s ∈ spokes.filter (fun s => contact s = v), w s ≤ cap)
    (hpiece : ∀ T ⊆ spokes, (∀ s ∈ T, ¬ good (contact s)) → ∑ s ∈ T, w s ≤ k + L)
    (hck : cap ≤ k) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hsched : k * branches.card + L < ∑ s ∈ spokes, w s) :
    ∃ s₁ ∈ spokes, ∃ s₂ ∈ spokes, br s₁ = br s₂ ∧ contact s₁ ≠ contact s₂ ∧
      good (contact s₁) := by
  classical
  by_contra hno
  have hno' : ∀ s₁ ∈ spokes, ∀ s₂ ∈ spokes, br s₁ = br s₂ → contact s₁ ≠ contact s₂ →
      ¬ good (contact s₁) := fun s₁ h₁ s₂ h₂ hb hc hg => hno ⟨s₁, h₁, s₂, h₂, hb, hc, hg⟩
  set G := branches.filter (fun b => ∃ s ∈ spokes, br s = b ∧ good (contact s)) with hGdef
  have hGsub : G ⊆ branches := filter_subset _ _
  have hgood : ∀ b ∈ G, ∑ s ∈ spokes.filter (fun s => br s = b), w s ≤ cap := by
    intro b hb
    obtain ⟨s₀, hs₀, hbs₀, hg₀⟩ := (mem_filter.mp hb).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hcap (contact s₀))
    · intro s hs
      obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hs1, ?_⟩
      by_contra hne
      exact hno' s₀ hs₀ s hs1 (hbs₀.trans hs2.symm) (fun h => hne h.symm) hg₀
    · intro s hs _
      exact hw s (mem_filter.mp hs).1
  have hsplit := sum_filter_add_sum_filter_not spokes (fun s => br s ∈ G) w
  have hfib : ∑ s ∈ spokes.filter (fun s => br s ∈ G), w s ≤ G.card * cap := by
    rw [← sum_fiberwise_of_maps_to (fun s hs => (mem_filter.mp hs).2) w]
    calc ∑ b ∈ G, ∑ s ∈ (spokes.filter (fun s => br s ∈ G)).filter (fun s => br s = b), w s
        ≤ ∑ b ∈ G, cap := sum_le_sum fun b hb => le_trans (sum_le_sum_of_subset_of_nonneg
            (fun s hs => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,
              (mem_filter.mp hs).2⟩)
            (fun s hs _ => hw s (mem_filter.mp hs).1)) (hgood b hb)
      _ = G.card * cap := by rw [sum_const, nsmul_eq_mul]
  set R := spokes.filter (fun s => ¬ br s ∈ G) with hRdef
  have hRng : ∀ s ∈ R, ¬ good (contact s) := by
    intro s hs hg
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact hs2 (mem_filter.mpr ⟨hbr s hs1, s, hs1, rfl, hg⟩)
  have hRle := hpiece R (filter_subset _ _) hRng
  have hGk : (G.card : ℝ) * cap ≤ G.card * k := mul_le_mul_of_nonneg_left hck (Nat.cast_nonneg _)
  rcases R.eq_empty_or_nonempty with hRe | ⟨s, hs⟩
  · have h0 : ∑ s ∈ R, w s = 0 := by rw [hRe, sum_empty]
    have hcard : (G.card : ℝ) ≤ branches.card := by exact_mod_cast card_le_card hGsub
    have := mul_le_mul_of_nonneg_left hcard hk
    linarith
  · obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    have hlt : G.card < branches.card := card_lt_card ⟨hGsub, fun h => hs2 (h (hbr s hs1))⟩
    have hcard : (G.card : ℝ) + 1 ≤ branches.card := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left hcard hk
    linarith

/-- The labels of `M` through the price `s`, for the premium `π`. -/
def through (π : Label n → ℝ) (s : ℝ) (M : Edges n) : Edges n := M.filter (fun e => π e ≤ s)

theorem supp_le {M M' : Edges n} (h : ∀ e ∈ M, e ∈ M') : support M ≤ support M' := by
  intro u v huv
  unfold support at huv ⊢
  rw [SimpleGraph.fromEdgeSet_adj] at huv ⊢
  exact ⟨h _ huv.1, huv.2⟩

theorem reach_of_adj {G H : SimpleGraph (Fin n)} (h : ∀ u v, G.Adj u v → H.Reachable u v)
    {u v : Fin n} (huv : G.Reachable u v) : H.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hadj q ih => exact (h _ _ hadj).trans ih

/-- A label of a multiset joins its ends. -/
theorem reach_of_mem {M : Edges n} {a b : Fin n} (h : s(a,b) ∈ M) : (support M).Reachable a b := by
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (by
      unfold support
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨h, hab⟩)

theorem through_mono {π : Label n → ℝ} {s₀ s : ℝ} (hs : s₀ ≤ s) (M : Edges n) :
    ∀ e ∈ through π s₀ M, e ∈ through π s M := by
  intro e he
  unfold through at he ⊢
  rw [Multiset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans hs⟩

/-- **The invariant is kept.** If the replaced label `o` and the candidate `e` are through
the price `s₀`, and `e` reconnects the ends of `o` using the other current labels through
`s₀` (and fixed labels `N`), then at every price `s ≥ s₀` the exchanged labels through `s`
have the same components as the old ones. -/
theorem exchange_through {N M : Edges n} {o e : Label n} {π : Label n → ℝ} {s₀ s : ℝ}
    (ho : o ∈ M) (hπo : π o ≤ s₀) (hπe : π e ≤ s₀) (hs : s₀ ≤ s)
    (hr : ∀ u v, o = s(u,v) → ∃ a b, e = s(a,b) ∧
      (support (N + through π s₀ (M.erase o))).Reachable u a ∧
      (support (N + through π s₀ (M.erase o))).Reachable v b) :
    (support (N + through π s (e ::ₘ M.erase o))).Reachable =
      (support (N + through π s M)).Reachable := by
  set T := through π s (M.erase o) with hT
  have hM : through π s M = o ::ₘ T := by
    conv_lhs => rw [← Multiset.cons_erase ho]
    unfold through
    rw [Multiset.filter_cons_of_pos (p := fun e => π e ≤ s) _ (hπo.trans hs), hT]
    rfl
  have hE : through π s (e ::ₘ M.erase o) = e ::ₘ T := by
    unfold through
    rw [Multiset.filter_cons_of_pos (p := fun e => π e ≤ s) _ (hπe.trans hs), hT]
    rfl
  rw [hM, hE]
  -- the common part
  have base : ∀ f ∈ N + through π s₀ (M.erase o), f ∈ N + T := by
    intro f hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact Multiset.mem_add.mpr (.inl h)
    · exact Multiset.mem_add.mpr (.inr (through_mono hs _ f h))
  have toE : ∀ f ∈ N + T, f ∈ N + e ::ₘ T := by
    intro f hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact Multiset.mem_add.mpr (.inl h)
    · exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
  have toO : ∀ f ∈ N + T, f ∈ N + o ::ₘ T := by
    intro f hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact Multiset.mem_add.mpr (.inl h)
    · exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
  have eE : e ∈ N + e ::ₘ T := Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))
  have oO : o ∈ N + o ::ₘ T := Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))
  -- the ends of `o` and `e`
  induction o using Sym2.ind with
  | h u v =>
  obtain ⟨a, b, rfl, hua, hvb⟩ := hr u v rfl
  have hua' : (support (N + T)).Reachable u a := hua.mono (supp_le base)
  have hvb' : (support (N + T)).Reachable v b := hvb.mono (supp_le base)
  funext x y
  apply propext
  constructor
  · intro hxy
    refine reach_of_adj (fun p q hpq => ?_) hxy
    unfold support at hpq
    rw [SimpleGraph.fromEdgeSet_adj] at hpq
    obtain ⟨hm, hne⟩ := hpq
    rcases Multiset.mem_add.mp hm with h|h
    · exact reach_of_mem (Multiset.mem_add.mpr (.inl h))
    · rcases Multiset.mem_cons.mp h with h'|h'
      · -- the candidate: `a ~ u ~ v ~ b` through `o`
        have hab : (support (N + s(u,v) ::ₘ T)).Reachable a b :=
          ((hua'.mono (supp_le toO)).symm.trans (reach_of_mem oO)).trans
            (hvb'.mono (supp_le toO))
        rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      · exact reach_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h')))
  · intro hxy
    refine reach_of_adj (fun p q hpq => ?_) hxy
    unfold support at hpq
    rw [SimpleGraph.fromEdgeSet_adj] at hpq
    obtain ⟨hm, hne⟩ := hpq
    rcases Multiset.mem_add.mp hm with h|h
    · exact reach_of_mem (Multiset.mem_add.mpr (.inl h))
    · rcases Multiset.mem_cons.mp h with h'|h'
      · -- the replaced label: `u ~ a ~ b ~ v` through `e`
        have huv : (support (N + s(a,b) ::ₘ T)).Reachable u v :=
          ((hua'.mono (supp_le toE)).trans (reach_of_mem eE)).trans
            (hvb'.mono (supp_le toE)).symm
        rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact huv
        · exact huv.symm
      · exact reach_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h')))

/-- **The paper's invariant is kept by each exchange** (Draft lines 4302–4306): if the current
labels through every price `s ≥ s₀` have the components of all available labels through
`s`, and the exchange at price `s₀` replaces `o` by `e` along a cycle through `s₀`, the new
labels keep this at every `s ≥ s₀`. -/
theorem invariant_kept {N M A : Edges n} {o e : Label n} {π : Label n → ℝ} {s₀ : ℝ}
    (hinv : ∀ s, s₀ ≤ s →
      (support (N + through π s M)).Reachable = (support (N + through π s A)).Reachable)
    (ho : o ∈ M) (hπo : π o ≤ s₀) (hπe : π e ≤ s₀)
    (hr : ∀ u v, o = s(u,v) → ∃ a b, e = s(a,b) ∧
      (support (N + through π s₀ (M.erase o))).Reachable u a ∧
      (support (N + through π s₀ (M.erase o))).Reachable v b) :
    ∀ s, s₀ ≤ s → (support (N + through π s (e ::ₘ M.erase o))).Reachable =
      (support (N + through π s A)).Reachable :=
  fun s hs => (exchange_through ho hπo hπe hs hr).trans (hinv s hs)

/-- **The degree is kept.** An exchange whose labels do not cross `K` leaves the labels of
the core crossing `K`, through any price, unchanged. -/
theorem through_cut_exchange {M : Edges n} {o e : Label n} {π : Label n → ℝ} {s : ℝ}
    {K : Finset (Fin n)} (ho : o ∈ M) (hoK : o ∉ cutEdges K) (heK : e ∉ cutEdges K) :
    (through π s (e ::ₘ M.erase o)).filter (· ∈ cutEdges K) =
      (through π s M).filter (· ∈ cutEdges K) := by
  conv_rhs => rw [← Multiset.cons_erase ho]
  unfold through
  rw [Multiset.filter_filter, Multiset.filter_filter,
    Multiset.filter_cons_of_neg _ (fun h => heK h.1),
    Multiset.filter_cons_of_neg _ (fun h => hoK h.1)]

/-- The labels of `L` avoiding `K` (no end in `K`): the graph with `K` deleted. -/
def avoiding (K : Finset (Fin n)) (L : Edges n) : Edges n := L.filter (fun e => ∀ z ∈ e, z ∉ K)

/-- **The last exit.** A walk from a vertex of `K` to a vertex outside `K` leaves `K` along a
label `s(p,q)` of the graph, `p ∈ K`, `q ∉ K`, and then reaches its end avoiding `K`. -/
theorem last_exit {L : Edges n} {K : Finset (Fin n)} {x y : Fin n}
    (hxy : (support L).Reachable x y) (hx : x ∈ K) (hy : y ∉ K) :
    ∃ p ∈ K, ∃ q, q ∉ K ∧ s(p,q) ∈ L ∧ (support (avoiding K L)).Reachable q y := by
  obtain ⟨w⟩ := hxy
  suffices key : ∀ {a b : Fin n} (w : (support L).Walk a b), b ∉ K →
      (∃ p ∈ K, ∃ q, q ∉ K ∧ s(p,q) ∈ L ∧ (support (avoiding K L)).Reachable q b) ∨
      (a ∉ K ∧ (support (avoiding K L)).Reachable a b) by
    rcases key w hy with h | ⟨h, -⟩
    · exact h
    · exact absurd hx h
  intro a b w
  induction w with
  | nil => exact fun hb => .inr ⟨hb, SimpleGraph.Reachable.refl _⟩
  | @cons a a' b hadj rest ih =>
    intro hb
    rcases ih hb with h | ⟨ha', hr⟩
    · exact .inl h
    · have hm : s(a,a') ∈ L := by
        unfold support at hadj
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        exact hadj.1
      by_cases ha : a ∈ K
      · exact .inl ⟨a, ha, a', ha', hm, hr⟩
      · refine .inr ⟨ha, ?_⟩
        have hav : s(a,a') ∈ avoiding K L := by
          refine Multiset.mem_filter.mpr ⟨hm, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl|rfl
          · exact ha
          · exact ha'
        exact (reach_of_mem hav).trans hr

/-- **Every available spoke ends in a branch** (the use of the invariant, Draft lines
4302–4304). If the current labels `Φ` through the price have the same components as all
available labels `A` through it, then the far end `y ∉ K` of an available spoke `s(c,y)` at
`c ∈ K` is reached, avoiding `K`, from the far end `q` of some current label `s(p,q)`
leaving `K`: the root of its branch. -/
theorem in_branch_of_invariant {Φ A : Edges n} {K : Finset (Fin n)} {c y : Fin n}
    (hinv : (support Φ).Reachable = (support A).Reachable)
    (hσ : s(c,y) ∈ A) (hc : c ∈ K) (hy : y ∉ K) :
    ∃ p ∈ K, ∃ q, q ∉ K ∧ s(p,q) ∈ Φ ∧ (support (avoiding K Φ)).Reachable q y := by
  have h : (support Φ).Reachable c y := by
    rw [hinv]
    exact reach_of_mem hσ
  exact last_exit h hc hy

variable {m k : ℕ} {P : Plan n m}

/-- **What a scheduled piece sees at its turn** (Draft lines 4308–4316). In the current core
`M`, the piece `K` has `d` branches, its degree through its scheduled price. Branch `b` hangs
on the tree spoke `tree b = s(foot b, root b)` from `K` to its root in the far part, and `K`
stays joined without that spoke. Every available spoke at `K` through the price runs from a
contact in `K` to a far end in some branch `br σ`, reached from that branch's root without
its tree spoke: this is where the invariant (`exchange_through`) enters, since the far end is
joined to `K` by spokes through the price. The weights satisfy the per-contact cap, (eq:piece)
for the predicate `good`, and the schedule `m_K > k·d + L_K`. -/
structure BranchView (E : Interleaved P k) (K far : Finset (Fin n)) (M : Edges n)
    (good : Fin n → Prop) (kk L cap : ℝ) where
  d : ℕ
  tree : Fin d → Label n
  foot : Fin d → Fin n
  root : Fin d → Fin n
  tree_mem : ∀ b, tree b ∈ M
  tree_eq : ∀ b, tree b = s(foot b, root b)
  foot_mem : ∀ b, foot b ∈ K
  root_mem : ∀ b, root b ∈ far
  joined : ∀ b, Joined (M.erase (tree b) + fixedLinks E) K
  spokes : Finset (Label n)
  contact : Label n → Fin n
  farEnd : Label n → Fin n
  spoke_eq : ∀ σ ∈ spokes, σ = s(contact σ, farEnd σ)
  contact_mem : ∀ σ ∈ spokes, contact σ ∈ K
  farEnd_mem : ∀ σ ∈ spokes, farEnd σ ∈ far
  br : Label n → Fin d
  in_branch : ∀ σ ∈ spokes,
    (support (M.erase (tree (br σ)) + fixedLinks E)).Reachable (root (br σ)) (farEnd σ)
  w : Label n → ℝ
  w_nonneg : ∀ σ ∈ spokes, 0 ≤ w σ
  cap_ok : ∀ v, ∑ σ ∈ spokes.filter (fun σ => contact σ = v), w σ ≤ cap
  piece_ok : ∀ T ⊆ spokes, (∀ σ ∈ T, ¬ good (contact σ)) → ∑ σ ∈ T, w σ ≤ kk + L
  schedule : kk * d + L < ∑ σ ∈ spokes, w σ

/-- **An exchange exists at the turn** (Draft line 4315: "Hence two such choices exist.
Either can replace the same unique tree spoke from `K` to that branch."): some good contact
`v` and a valid exchange at `v`, replacing the tree spoke of the branch that offers two
contacts. -/
theorem BranchView.exists_valid {E : Interleaved P k} {K far : Finset (Fin n)} {M : Edges n}
    {good : Fin n → Prop} {kk L cap : ℝ} (V : BranchView E K far M good kk L cap)
    (hck : cap ≤ kk) (hk : 0 ≤ kk) (hL : 0 ≤ L) (i : Fin k) :
    ∃ v, good v ∧ ∃ t, ValidAt E (fun _ => K) (fun _ => far) (fun _ => v) M i t := by
  classical
  obtain ⟨σ₁, h₁, σ₂, h₂, hb, hne, hg⟩ := two_contacts_exist V.spokes (univ : Finset (Fin V.d))
    V.br V.contact V.w good (fun _ _ => mem_univ _) V.w_nonneg V.cap_ok V.piece_ok hck hk hL
    (by rw [card_univ, Fintype.card_fin]; exact V.schedule)
  have r₂ := V.in_branch σ₂ h₂
  rw [← hb] at r₂
  exact ⟨V.contact σ₁, hg, (V.tree (V.br σ₁), σ₁, σ₂), V.tree_mem _, V.joined _,
    V.foot (V.br σ₁), V.foot_mem _, V.root (V.br σ₁), V.root_mem _, V.tree_eq _,
    ⟨V.farEnd σ₁, V.farEnd_mem σ₁ h₁, V.spoke_eq σ₁ h₁, V.in_branch σ₁ h₁⟩,
    ⟨V.contact σ₂, V.contact_mem σ₂ h₂, fun h => hne h.symm, V.farEnd σ₂, V.farEnd_mem σ₂ h₂,
      V.spoke_eq σ₂ h₂, r₂⟩⟩

/-- **An exchange exists at the turn, from the forest and the invariant** (Draft lines
4301–4316). At the scheduled price, let `Φ` be the current labels through it and `A` all
available labels through it, with the same components (the invariant). Suppose the labels of
`Φ` leaving `K` are its `d` tree spokes `tree b = s(foot b, root b)` (roots in the far part,
disjoint from `K`), `K` stays joined without each, and the labels of `Φ` avoiding `K` are
current labels other than the tree spokes. Then every available spoke at `K` ends in a branch
(`in_branch_of_invariant`), and with the cap, (eq:piece) and the schedule some good contact
has a valid exchange (`BranchView.exists_valid`). -/
theorem exists_valid_of_forest {E : Interleaved P k} {K far : Finset (Fin n)} {M : Edges n}
    {good : Fin n → Prop} {kk L cap : ℝ} (hck : cap ≤ kk) (hk : 0 ≤ kk) (hL : 0 ≤ L)
    (hdisj : Disjoint K far) {Φ A : Edges n}
    (hinv : (support Φ).Reachable = (support A).Reachable)
    {d : ℕ} (tree : Fin d → Label n) (foot root : Fin d → Fin n)
    (tree_mem : ∀ b, tree b ∈ M) (tree_eq : ∀ b, tree b = s(foot b, root b))
    (foot_mem : ∀ b, foot b ∈ K) (root_mem : ∀ b, root b ∈ far)
    (joined : ∀ b, Joined (M.erase (tree b) + fixedLinks E) K)
    (hcross : ∀ p ∈ K, ∀ q, q ∉ K → s(p,q) ∈ Φ → ∃ b, s(p,q) = tree b)
    (havoid : ∀ b, ∀ f ∈ avoiding K Φ, f ∈ M.erase (tree b) + fixedLinks E)
    (spokes : Finset (Label n)) (contact farEnd : Label n → Fin n)
    (hA : ∀ σ ∈ spokes, σ ∈ A) (spoke_eq : ∀ σ ∈ spokes, σ = s(contact σ, farEnd σ))
    (contact_mem : ∀ σ ∈ spokes, contact σ ∈ K) (farEnd_mem : ∀ σ ∈ spokes, farEnd σ ∈ far)
    (w : Label n → ℝ) (w_nonneg : ∀ σ ∈ spokes, 0 ≤ w σ)
    (cap_ok : ∀ v, ∑ σ ∈ spokes.filter (fun σ => contact σ = v), w σ ≤ cap)
    (piece_ok : ∀ T ⊆ spokes, (∀ σ ∈ T, ¬ good (contact σ)) → ∑ σ ∈ T, w σ ≤ kk + L)
    (schedule : kk * d + L < ∑ σ ∈ spokes, w σ) (i : Fin k) :
    ∃ v, good v ∧ ∃ t, ValidAt E (fun _ => K) (fun _ => far) (fun _ => v) M i t := by
  classical
  -- every available spoke ends in a branch
  have ex : ∀ σ ∈ spokes, ∃ b, (support (M.erase (tree b) + fixedLinks E)).Reachable
      (root b) (farEnd σ) := by
    intro σ hσ
    have hy : farEnd σ ∉ K := fun h => disjoint_left.mp hdisj h (farEnd_mem σ hσ)
    have hσA : s(contact σ, farEnd σ) ∈ A := spoke_eq σ hσ ▸ hA σ hσ
    obtain ⟨p, hp, q, hq, hpq, hr⟩ := in_branch_of_invariant hinv hσA (contact_mem σ hσ) hy
    obtain ⟨b, hb⟩ := hcross p hp q hq hpq
    have hqr : q = root b := by
      rw [tree_eq b] at hb
      rcases Sym2.eq_iff.mp hb with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (h ▸ hp) (fun h' => disjoint_left.mp hdisj h' (root_mem b))
    subst hqr
    exact ⟨b, hr.mono (supp_le (havoid b))⟩
  -- the spokes are nonempty, so there is a branch
  have hpos : 0 < ∑ σ ∈ spokes, w σ := lt_of_le_of_lt
    (add_nonneg (mul_nonneg hk (Nat.cast_nonneg _)) hL) schedule
  obtain ⟨σ₀, hσ₀⟩ : spokes.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hpos
    exact lt_irrefl _ hpos
  let b₀ : Fin d := (ex σ₀ hσ₀).choose
  let br : Label n → Fin d := fun σ => if h : σ ∈ spokes then (ex σ h).choose else b₀
  have hbr : ∀ σ ∈ spokes, (support (M.erase (tree (br σ)) + fixedLinks E)).Reachable
      (root (br σ)) (farEnd σ) := by
    intro σ hσ
    simp only [br, dite_eq_left hσ]
    exact (ex σ hσ).choose_spec
  let V : BranchView E K far M good kk L cap :=
    { d := d, tree := tree, foot := foot, root := root, tree_mem := tree_mem,
      tree_eq := tree_eq, foot_mem := foot_mem, root_mem := root_mem, joined := joined,
      spokes := spokes, contact := contact, farEnd := farEnd, spoke_eq := spoke_eq,
      contact_mem := contact_mem, farEnd_mem := farEnd_mem, br := br, in_branch := hbr,
      w := w, w_nonneg := w_nonneg, cap_ok := cap_ok, piece_ok := piece_ok,
      schedule := schedule }
  exact V.exists_valid hck hk hL i

/-- **`AlwaysExists` from branch views with the designated contact.** If at every turn of the
procedure the piece has a branch view in which the only contact counted as good is its
designated contact (the fixed test `E.U i = {contact i}`), an exchange always exists.

The paper's (eq:piece) is for the actual good contacts, of which a piece may have several,
and the branch offering two contacts can change with the earlier choices; so with fixed
tests this hypothesis is stronger than the paper's. With the contact chosen at the turn,
`BranchView.exists_valid` is exactly the paper's step. -/
theorem ForestData.alwaysExists_of_views {E : Interleaved P k} (D : ForestData E)
    {kk L cap : ℝ} (hck : cap ≤ kk) (hk : 0 ≤ kk) (hL : 0 ≤ L)
    (views : ∀ F, seqLegal E D.step F → ∀ i : Fin k,
      BranchView E (D.piece i) (D.far i) (seqCur E D.step F i.val) (· = D.contact i) kk L cap) :
    D.AlwaysExists := by
  intro F hF i
  obtain ⟨v, hv, t, ht⟩ := (views F hF i).exists_valid hck hk hL i
  subst hv
  exact ⟨t, ht⟩

end Reservations.Incidence.Plan.Interleaved
