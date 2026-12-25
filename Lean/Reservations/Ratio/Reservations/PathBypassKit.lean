import Reservations.PathBypass

/-! # A valid reservation at an obstructed ordinary child -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

namespace Bypass
variable {q} (z : q.Bypass H J U) (l : Label q.final.card → Label n) (e : Label q.final.card)

def rule (q : Schedule R R.children) (U : Piece n) (b : Label n) : Rule n :=
  ⟨U,offers U (q.neighbors U),b⟩

def kit : Kit n := (copies (q.restEdges H U) l + {z.link},{rule q U (l e)})

variable {l e} (tree : q.OnTree H J l)
include tree

theorem isolated (hu : U ∈ J) : z.link ∉ cutEdges U := by
  obtain ⟨V,hv,W,hw,_,hl⟩ := z.place
  have hp {D} (h : D ∈ J.erase U) := q.final_sub (q.blocks.sub _ tree.member (mem_erase.mp h).2)
  have ht := q.final_sub (q.blocks.sub _ tree.member hu)
  exact absent (R.children_disjoint ht (hp hv) (mem_erase.mp hv).1.symm)
    (R.children_disjoint ht (hp hw) (mem_erase.mp hw).1.symm) hl

theorem valid {p t} (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (par : Odd (crossings U G))
    (he : e ∈ H) (hm : Sym2.map q.U e = s(U,p)) :
    q.BlockKit J G (z.kit l e) := by
  have ends : Internal J z.link ∧ ¬z.link.IsDiag := by
    obtain ⟨V,hv,W,hw,ne,hl⟩ := z.place
    have hp {D} (h : D ∈ J.erase U) := q.final_sub (q.blocks.sub _ tree.member (mem_erase.mp h).2)
    exact ⟨⟨V,(mem_erase.mp hv).2,W,(mem_erase.mp hw).2,ne,hl⟩,
      apart_edge (R.children_disjoint (hp hv) (hp hw) ne) hl⟩
  have left {i} (hi : i ∈ (z.kit l e).1) : (∃ e' ∈ H, l e' = i) ∨ i = z.link := by
    rcases Multiset.mem_add.mp hi with h|h
    · obtain ⟨e',he',rfl⟩ := mem_copies.mp h
      exact .inl ⟨e',(q.rest_mem.mp he').1,rfl⟩
    exact .inr (Multiset.mem_singleton.mp h)
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rcases left hi with ⟨e',he',rfl⟩|rfl
    · exact tree.safe he'
    exact ends.2
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    exact tree.safe he
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    change Odd (crossings U (G + (copies (q.restEdges H U) l + {z.link})))
    rw [crossed,crossed,q.rest_quiet tree a.inside,quiet (G:={z.link})
      (by simpa using z.isolated tree a.inside),zero_add,add_zero]
    exact par
  · intro i hi
    rcases left hi with ⟨e',he',rfl⟩|rfl
    · exact tree.internal he'
    exact ends.1
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    exact ⟨a.inside,ho⟩
  intro A hp ha
  have han : l e ∈ offers U (q.neighbors U) := by
    have h' : p ∈ J := (mem_erase.mp a.flip.right.1).2
    exact mem_offers.mpr ⟨p,mem_filter.mpr ⟨q.blocks.sub _ tree.member h',a.flip.right.2⟩,
      tree.label_pair he hm⟩
  obtain ⟨i,hi,hn⟩ := (rule q U (l e)).obtains
    (hp.2 _ (Multiset.mem_singleton_self _)) han
  obtain ⟨V,_,hv,adj,eq⟩ := q.see_offer tree.member a.inside ho ha (q.neighbors U) Subset.rfl hi hn
  have hh := z.crosses A l tree ha
    (fun e' he' => hp.1 _ (Multiset.mem_add.mpr <| .inl <| mem_copies.mpr ⟨_,he',rfl⟩))
    (hp.1 _ (Multiset.mem_add.mpr <| .inr <| Multiset.mem_singleton_self _))
  have same (u) (hu : u ∈ J) : See A u = See A V := by
    by_cases h : u = U
    · exact h ▸ eq
    exact hh _ (mem_erase.mpr ⟨h,hu⟩) _ (mem_erase.mpr ⟨adj.ne.symm,hv⟩)
  exact fun u hu v hv => (same _ hu).trans (same _ hv).symm

end Bypass

end Reservations.Bands.Region.Schedule
