import Reservations.PathSkippedExact
import Reservations.PathNullity

/-!
# §6.7. The two boundary links of a string

Each boundary link joins an ordinary vertex of the string to a terminal.
Deleting both makes the ordinary vertices a closed set for reachability,
which will justify exchanging either end at a skipped string.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

def rimLinks (J A : Finset (Piece n)) := q.stringEdges J A \ q.insideLinks J

theorem rim_two (hj : q.relevant J) : 2 ≤ (q.terminals J).card := by
  have h := hj.2.2
  unfold complex at h
  omega

theorem rim_orientation (hj : J ∈ q.cyclic) (ha : A ∈ q.strings J)
    (he : e ∈ q.rimLinks J A) :
    ∃ i j, e = s(i,j) ∧ (q.U i,q.U j) ∈ q.ends J A := by
  obtain ⟨he,hi⟩ := mem_sdiff.mp he
  obtain ⟨hp,i,hi',ha'⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi'
  have hv := q.pool_ends hp
  refine ⟨i,j,rfl,directed_mem.mpr ⟨ha',mem_sdiff.mpr ⟨hv.2.2,?_⟩,
    (q.pool_core hj hp hv.1).1⟩⟩
  intro ho
  apply hi
  refine mem_filter.mpr ⟨hp,fun k hk => ?_⟩
  rcases Sym2.mem_iff.mp hk with rfl|rfl
  · exact (mem_inter.mp (component_sub ha ha')).2
  exact ho

theorem rim_count (hj : q.relevant J) (ha : A ∈ q.strings J) :
    (q.rimLinks J A).card ≤ 2 := by
  let : Nonempty (Fin q.final.card) := ⟨⟨0,card_pos.mpr q.final_nonempty⟩⟩
  choose! i j hb he using fun e (h : e ∈ q.rimLinks J A) => q.rim_orientation hj.1 ha h
  have hbound : (q.rimLinks J A).card ≤ (q.ends J A).card := by
    refine card_le_card_of_injOn (fun e => (q.U (i e),q.U (j e))) (fun e h => he e h) ?_
    intro e he' p hp' eq
    have hi : i e = i p := q.U_inj (congrArg Prod.fst eq)
    have hj' : j e = j p := q.U_inj (congrArg Prod.snd eq)
    exact (hb e he').trans (by rw [hi,hj']; exact (hb p hp').symm)
  obtain ⟨u,v,hn,eq⟩ := q.string_ends hj.1 (q.rim_two hj) ha
  rwa [eq,card_pair (fun h => hn (congrArg Prod.snd h))] at hbound

theorem rim_exhaust (hj : q.relevant J) (ha : A ∈ q.strings J)
    (he : e ∈ q.rimLinks J A) (hp : p ∈ q.rimLinks J A) (ne : e ≠ p) :
    q.rimLinks J A = {e,p} := by
  refine (eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hp)) ?_).symm
  rw [card_pair ne]
  exact q.rim_count hj ha

theorem rim_separates (hj : q.relevant J) (ha : A ∈ q.strings J)
    (he : e ∈ q.rimLinks J A) (hp : p ∈ q.rimLinks J A)
    (hf : F ⊆ q.heavyPool J) (hm : e ∈ F) (ho : p ∉ F) :
    ¬ Paths.Search.joined (F.erase e) p := by
  have eq := q.rim_exhaust hj ha he hp (fun h => ho (h ▸ hm))
  obtain ⟨i,j,rfl,hij⟩ := q.rim_orientation hj.1 ha hp
  obtain ⟨hi,hj',_⟩ := directed_mem.mp hij
  intro hit
  change (edgeGraph (F.erase e)).Reachable i j at hit
  apply (mem_sdiff.mp hj').2
  apply fun h : q.U j ∈ A => (mem_inter.mp (component_sub ha h)).2
  refine propagate_reachable hit (fun k => q.U k ∈ A) hi ?_
  intro u v hu huv
  obtain ⟨hm',hn⟩ := edgeGraph_adj.mp huv
  obtain ⟨hne,hm''⟩ := mem_erase.mp hm'
  have hv := hf hm''
  have hv' : q.U v ∈ q.ordinary := by
    by_contra h
    have hs : s(u,v) ∈ q.rimLinks J A := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hv,u,Sym2.mem_mk_left _ _,hu⟩,fun m =>
        h ((mem_filter.mp m).2 _ (Sym2.mem_mk_right _ _))⟩
    rw [eq,mem_insert,mem_singleton] at hs
    exact ho ((hs.resolve_left hne) ▸ hm'')
  exact component_adj ha hu (mem_inter.mpr ⟨(q.pool_ends hv).2.2,hv'⟩)
    (q.pool_core hj.1 hv hn).1

def unbroken (H : Labels q.final.card) (J : Finset (Piece n)) :=
  q.strings J \ q.skippedStrings H J

theorem unbroken_mem : A ∈ q.unbroken H J ↔ A ∈ q.strings J ∧ q.StringIntact H J A := by
  simp only [unbroken,skippedStrings,mem_sdiff,mem_filter]
  tauto

theorem unbroken_count (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.unbroken H J).card =
      (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card+
        (q.heavyClasses H J).card := by
  have h₁ := q.skipped_eq_omitted hj.1 h
  rw [poolOmitted,card_sdiff_of_subset h.sub] at h₁
  have h₂ := q.cycles_eq hj h
  have h₃ := q.completion_count hj.1 h t hk
  have h₄ := q.rank_excess hj h t hk
  have h₅ := q.classes_bound hj.1 h (q.rim_two hj)
  rw [unbroken,card_sdiff_of_subset (show q.skippedStrings H J ⊆ q.strings J from filter_subset _ _)]
  omega

theorem unbroken_eq (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (f : Forest F (q.heavyPool J)) (sub : q.unbroken H J ⊆ q.unbroken F J) :
    q.unbroken H J = q.unbroken F J := by
  refine eq_of_subset_of_card_le sub ?_
  have h₀ (K) (hk : Forest K (q.heavyPool J)) :
      (q.unbroken K J).card = (q.strings J).card - q.cycles J := by
    rw [unbroken,card_sdiff_of_subset (show q.skippedStrings K J ⊆ q.strings J from
      filter_subset _ _),q.skipped_eq_omitted hj.1 hk,poolOmitted,card_sdiff_of_subset hk.sub]
    have := q.cycles_eq hj hk
    omega
  rw [h₀ _ h,h₀ _ f]

def retainedRims (H : Labels q.final.card) (J : Finset (Piece n)) :=
  (q.unbroken H J).biUnion (q.rimLinks J)

theorem retainedRims_bound (hj : q.relevant J) (H : Labels q.final.card) :
    (q.retainedRims H J).card ≤ 2*(q.unbroken H J).card := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s:=q.unbroken H J) fun A ha =>
    q.rim_count hj (q.unbroken_mem.mp ha).1
  simpa only [sum_const,smul_eq_mul,mul_comm] using h

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.rim_separates
#print axioms Reservations.Bands.Region.Schedule.unbroken_count
