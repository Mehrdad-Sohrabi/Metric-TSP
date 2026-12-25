import Reservations.CloudAcyclicStrings

/-! # Chords across strings at a marked pole

Delete a pole of degree three. Its incident strings have become pendant,
so deleting the first vertex of one string leaves a connected graph.
Suppressing the entire second string preserves connectivity among the
vertices outside it. The third neighbor now provides a bypass of any
proposed chord between the first string vertex and the second string. -/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3500000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D B : Finset V} {w : V}

theorem remove_branch (conn : connectedOn G D)
    (only : ∀ p ∈ B, ∀ y ∈ D \ B, G.Adj p y → y = w) :
    connectedOn G (D \ B) := by
  intro x hx y hy
  let F := remaining G (D \ B)
  let f (z : V) := if z ∈ B then w else z
  have step (a b) (h : (remaining G D).Adj a b) : F.Reachable (f a) (f b) := by
    unfold f
    by_cases ha : a ∈ B
    · rw [ite_eq_left ha]
      by_cases hb : b ∈ B
      · rw [ite_eq_left hb]
      rw [ite_eq_right hb,only _ ha _ (mem_sdiff.mpr ⟨h.2.2,hb⟩) h.1]
    rw [ite_eq_right ha]
    by_cases hb : b ∈ B
    · rw [ite_eq_left hb,only _ hb _ (mem_sdiff.mpr ⟨h.2.1,ha⟩) h.1.symm]
    rw [ite_eq_right hb]
    exact Adj.reachable (show F.Adj a b from ⟨h.1,mem_sdiff.mpr ⟨h.2.1,ha⟩,
      mem_sdiff.mpr ⟨h.2.2,hb⟩⟩)
  have h := propagate_reachable (conn _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1)
    (fun z => F.Reachable (f x) (f z)) (.refl _) fun a b r h => r.trans (step a b h)
  simpa only [f,ite_eq_right (mem_sdiff.mp hx).2,ite_eq_right (mem_sdiff.mp hy).2] using h

end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A B : Finset (Piece n)}
  {U V W X Y P S : Piece n}

theorem string_pole_unique (hj : q.relevant J) (ha : A ∈ q.strings J)
    (hy : (Y,V) ∈ q.ends J A) (hz : (W,V) ∈ q.ends J A) : Y = W := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends hj.1 (q.rim_two hj) ha
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show p.2 = V from (congrArg Prod.snd hy).symm).trans (congrArg Prod.snd hz))).elim
  · exact (ne ((show p.2 = V from (congrArg Prod.snd hz).symm).trans (congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem marked_no_cross {G : SimpleGraph (Piece n)}
    (hj : q.relevant J) (ha : A ∈ q.strings J) (hb : B ∈ q.strings J) (ne : A ≠ B)
    (uv : (U,V) ∈ q.ends J A) (pv : (P,V) ∈ q.ends J B)
    (a : Interior R.graph G J U V S) (vm : V ∈ q.marked J)
    (xb : X ∈ B) (adj : R.graph.Adj U X) (miss : X ∉ usable R.graph J U) : False := by
  obtain ⟨ua,vt,ue⟩ := directed_mem.mp uv
  obtain ⟨pb,_,pe⟩ := directed_mem.mp pv
  have uj := a.inside
  have vj := q.terminal_sub J vt
  have pj := (mem_inter.mp (component_sub hb pb)).1
  have xj := (mem_inter.mp (component_sub hb xb)).1
  have sj := a.right.1
  have vn := (mem_sdiff.mp vt).2
  have notB : U ∉ B := fun ub => ne ((component_eq ha ua).trans (component_eq hb ub).symm)
  have SnotB : S ∉ B := by
    intro sb
    have su := mem_usable.mp (show S ∈ usable R.graph J U by rw [a.full];simp)
    exact notB (component_adj hb sb (component_sub ha ua) (show (core R.graph J).Adj U S from su.2).symm)
  let D := (J.erase V).erase U
  have sd : S ∈ D := mem_erase.mpr ⟨(mem_erase.mp sj).1,
    mem_erase.mpr ⟨a.different.symm,(mem_erase.mp sj).2⟩⟩
  have conn : connectedOn (core R.graph J) D := by
    refine suppress le_rfl ((mem_filter.mp hj.1).2.core_biconnected.erase V vj) sd ?_
    intro Y hy e
    have y := mem_erase.mp (mem_erase.mp hy).2
    have hm : Y ∈ usable R.graph J U := mem_usable.mpr ⟨y.2,e⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    rw [hm.resolve_left y.1]
  let L := (q.ends J B).image Prod.snd
  have card : L.card ≤ 2 := by
    obtain ⟨p,r,diff,eq⟩ := q.string_ends hj.1 (q.rim_two hj) hb
    exact card_image_le.trans (by rw [eq,card_pair (fun e => diff (congrArg Prod.snd e))])
  have vl : V ∈ L := mem_image.mpr ⟨(P,V),pv,rfl⟩
  have only : ∃ Z, ∀ Y ∈ B, ∀ W ∈ D \ B, (core R.graph J).Adj Y W → W = Z := by
    have low : (L.erase V).card ≤ 1 := by rw [card_erase_of_mem vl];omega
    have has : ∃ Z, ∀ Y ∈ L.erase V, Y = Z := by
      rcases (L.erase V).eq_empty_or_nonempty with zero|some
      · exact ⟨V,by simp [zero]⟩
      obtain ⟨Z,hz⟩ := some
      exact ⟨Z,fun Y hy => card_le_one.mp low _ hy _ hz⟩
    obtain ⟨Z,hz⟩ := has
    refine ⟨Z,?_⟩
    intro Y yb W hw e
    obtain ⟨wd,wb⟩ := mem_sdiff.mp hw
    obtain ⟨wv,wj⟩ := mem_erase.mp (mem_erase.mp wd).2
    have wt : W ∈ q.terminals J := mem_sdiff.mpr ⟨wj,fun wo =>
      wb (component_adj hb yb (mem_inter.mpr ⟨wj,wo⟩) e)⟩
    have wl : W ∈ L.erase V := mem_erase.mpr ⟨wv,
      mem_image.mpr ⟨(Y,W),directed_mem.mpr ⟨yb,wt,e⟩,rfl⟩⟩
    exact hz _ wl
  obtain ⟨Z,only⟩ := only
  obtain ⟨W,hw⟩ : (usable R.graph J V \ {U,P}).Nonempty := by
    by_contra h
    have sub : usable R.graph J V ⊆ {U,P} := fun _ he =>
      by_contra fun no => h ⟨_,mem_sdiff.mpr ⟨he,no⟩⟩
    have le := (card_le_card sub).trans (card_insert_le U {P})
    rw [card_singleton,(mem_filter.mp vm).2.2.2.1] at le
    omega
  obtain ⟨wh,wn⟩ := mem_sdiff.mp hw
  obtain ⟨wj,we⟩ : W ∈ J ∧ (core R.graph J).Adj V W := mem_usable.mp wh
  have wb : W ∉ B := fun h => wn (mem_insert_of_mem (mem_singleton.mpr
    (q.string_pole_unique hj hb (directed_mem.mpr ⟨h,vt,we.symm⟩) pv)))
  have wd : W ∈ D \ B := mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨fun h => wn (mem_insert.mpr (.inl h)),mem_erase.mpr ⟨we.ne.symm,wj⟩⟩,wb⟩
  have path := remove_branch conn only W wd S (mem_sdiff.mpr ⟨sd,SnotB⟩)
  have sub : D \ B ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨yd,yb⟩ := mem_sdiff.mp hy
    obtain ⟨yu,y'⟩ := mem_erase.mp yd
    exact mem_erase.mpr ⟨fun e => yb (e.symm ▸ xb),mem_erase.mpr ⟨yu,(mem_erase.mp y').2⟩⟩
  have good : V ∈ (J.erase U).erase X := mem_erase.mpr
    ⟨fun e => vn (e.symm ▸ (mem_inter.mp (component_sub hb xb)).2),a.flip.right.1⟩
  have vw : (remaining R.graph ((J.erase U).erase X)).Adj V W := ⟨we.1,good,sub wd⟩
  exact (chord_separates (mem_filter.mp hj.1).2 uj a.full xj adj miss)
    (vw.reachable.trans (path.mono ((remaining_le core_le _).trans (remaining_mono _ sub))))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.marked_no_cross
