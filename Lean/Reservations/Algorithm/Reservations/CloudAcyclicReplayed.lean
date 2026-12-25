import Reservations.CloudAcyclicProgressive

/-! Realization of the variable schedule.  Return the ordinary classes
and the original secondary attachments in increasing order. Each active
connector can use the lower bands, but none of its own band's ordinary
attachments. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData.Variation.Progressive
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Attachments Attachments.Connectors Ranked
open Bands.Schedules Bands.Schedules.Realized
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T Q : Labels n} {A : Finset (Fin L.m)}
  {ext : Fin L.m → Label n} {i j : Fin L.m} {e : Label n}
  {P : Plan n L.m} {D : SiteData P m k} {S : D.Variation}
  {W : Realized L T} {lev : Fin L.m → ℕ} {a : Fin k → Action}
  {G : Edges n} {b : ℕ} (V : S.Progressive W lev a A ext Q)
include V

theorem connector_parts (l : Fin k) (past : EndsJoined (T ∩ L.pre (D.site l)).val G) :
    Joined G (P.U (D.site l)) ∧ Joined G (P.W (D.site l)) ∧ Joined G (P.C (D.site l)) := by
  obtain ⟨u,v,c⟩ := primary_parts V.greedy past
  rcases V.orbit l with h|h <;> rw [h.1,h.2,V.area]
  · exact ⟨u,v,c⟩
  exact ⟨v,u,c⟩

theorem connector_stage (enter : S.Entered lev a G b) (l : Fin k) (lt : rowSlot lev (D.site l) < b)
    (pr : EndsJoined (T ∩ L.pre (D.site l)).val G) :
    EndsJoined (entireStage L T (D.site l)).val G := by
  obtain ⟨u,v,cl⟩ := V.connector_parts l pr
  have link : Links (P.U (D.site l)) (P.C (D.site l)) (D.fixedOf l (a l)) ∨
      Links (P.W (D.site l)) (P.C (D.site l)) (D.fixedOf l (a l)) := by
    cases a l
    · exact .inr (D.keepOn_link _)
    · exact .inr (P.second _)
    exact .inl (P.allowed _ _ (P.cheap _))
  have join := join_trial u v cl (enter.pair_done lt) (enter.fixed _) (P.pair _) link
  rw [V.area] at join
  apply primary_whole V.greedy (V.primary l)
  rcases V.orbit l with h|h <;> rw [h.1,h.2] at join
  · exact join
  rwa [union_comm (L.V _) (L.U _)] at join

theorem ordinary_stage (enter : S.Entered lev a G b) (j : Fin m)
    (lt : rowSlot lev (D.ord j) < b) (pr : EndsJoined (T ∩ L.pre (D.ord j)).val G) :
    EndsJoined (entireStage L T (D.ord j)).val G := by
  obtain ⟨ha,hb⟩ := enter.ordinary j lt
  by_cases hp : L.Principal (D.ord j)
  · obtain ⟨aa,bb,_⟩ := V.original j hp
    rw [aa] at ha
    rw [bb] at hb
    obtain ⟨u,v,cl⟩ := primary_parts V.greedy pr
    have first := W.plan.pair (D.ord j)
    have last := W.plan.second (D.ord j)
    rw [W.left,W.right] at first
    rw [W.right,W.principal] at last
    exact primary_whole V.greedy hp (join_trial u v cl ha hb first (.inr last))
  obtain ⟨aa,bb,_⟩ := V.slots j hp
  rw [aa] at ha
  rw [bb] at hb
  exact W.order_scope V.greedy pr (V.in_use enter lt.le pr)
    (fun _ he => enter.start (V.extra j hp _ he))
    ⟨fun _ _ eq => reach_of_mem ha eq,fun _ _ eq => reach_of_mem hb eq⟩

theorem returns (enter : S.Entered lev a G b) (lt : rowSlot lev i < b) :
    Restored L T G i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have pr := V.frame.previous (V.kept enter) (i:=i)
      (fun j hj => ih j hj ((row_strict lev V.mon hj).trans lt)) (V.called enter lt.le)
    refine ⟨pr,?_⟩
    rcases V.cover i with ⟨j,rfl⟩|⟨l,rfl⟩
    · exact V.ordinary_stage enter j lt pr
    exact V.connector_stage enter l lt pr

theorem current (enter : S.Entered lev a G (rowSlot lev i)) :
    EndsJoined (T ∩ L.pre i).val G :=
  V.frame.previous (V.kept enter) (fun _ h => V.returns enter (row_strict lev V.mon h))
    (V.called enter le_rfl)

theorem before_active (enter : S.Entered lev a G (firstSlot lev i)) :
    EndsJoined (L.priorFrame T Q A ext i).val G := by
  have lo := V.frame.earlier_lower (V.kept enter) (i:=i)
    (fun _ lt => V.returns enter (row_before lev (V.level_lt lt)))
  apply (V.kept enter).frame lo
  intro j hj _
  exact V.cable enter (mem_filter.mp hj).1 (first_strict lev V.mon (mem_filter.mp hj).2)

theorem ordinary (j : Fin m) :
    Joined (S.atRow lev a j) (S.left j) ∧ Joined (S.atRow lev a j) (S.right j) ∧
    Joined (S.atRow lev a j) (S.principal j) := by
  have enter := S.entered_row lev a V.mon j
  have pr := V.current enter
  by_cases hp : L.Principal (D.ord j)
  · obtain ⟨_,_,hu,hv,he⟩ := V.original j hp
    rw [hu,hv,he,W.left,W.right,W.principal]
    exact primary_parts V.greedy pr
  obtain ⟨_,_,hu,hv,he⟩ := V.slots j hp
  rw [hu,hv,he]
  have q := W.order_parts V.greedy pr (V.in_use enter le_rfl pr)
  rw [W.left,W.right] at q
  rcases (W.order A ext (D.ord j)).ends with h|h <;> rw [h.1,h.2]
  · exact q
  exact ⟨q.2.1,q.1,q.2.2⟩

theorem connected : (support (S.product a)).Connected := by
  have all := S.entered_full lev a
  have pre (i) := V.returns (all (rowSlot lev i+1)) (Nat.lt_succ_self _)
  apply (preserves_of_endsJoined (M:=T.val) ?_).connected V.greedy.tree.2.2
  intro e he
  have tree : e ∈ T := he
  rcases L.stage_cases e with zero|⟨j,st⟩
  · by_cases out : e ∈ Q
    · obtain ⟨_,j,eq,_⟩ := V.frame.omitted e out
      have edge := subset_edgeFinset_of_isSpanningTree V.greedy.tree tree
      exact (pre j).1 _ (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨edge,.inr ⟨eq,by omega⟩⟩⟩)
    exact fun _ _ eq => reach_of_mem ((V.kept (all 0)).zero tree zero out) eq
  exact (pre j).2 _ (mem_filter.mpr ⟨tree,st⟩)

theorem allowed (l : Fin k) :
    ∃ X Y, Joined (S.atSite lev a l) X ∧ Joined (S.atSite lev a l) Y ∧
      Links X Y (D.reserved l (a l)) ∧ ∀ f ∈ D.S l (a l), Links X Y f := by
  have enter := S.entered_site lev a V.mon l
  by_cases on : a l = .on
  · rw [ticket,ite_eq_left on] at enter
    have pass : EndsJoined ((L.priorFrame T Q A ext (D.site l)).val +
        {D.pair l} + {D.keepOn l}) (S.atSite lev a l) := by
      intro f hf u v eq
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hf
      rcases hf with (h|rfl)|rfl
      · exact V.before_active enter _ h u v eq
      · exact reach_of_mem (enter.pair_on on) eq
      exact reach_of_mem (enter.kept_on on) eq
    obtain ⟨X,Y,hx,hy,r,h⟩ := V.cross l on
    rw [on]
    exact ⟨X,Y,joined_of_endsJoined hx pass,joined_of_endsJoined hy pass,r,h⟩
  rw [ticket,ite_eq_right on] at enter
  obtain ⟨u,v,cl⟩ := V.connector_parts l (V.current enter)
  have f := enter.fixed l
  obtain ⟨p,hp,q,hq,eq⟩ := P.pair (D.site l)
  cases h : a l
  · exact (on h).elim
  · rw [h] at f
    refine ⟨_,_,u,joined_union_link v cl f (P.second _),?_,?_⟩
    · exact ⟨p,hp,q,mem_union_left _ hq,eq⟩
    rw [← h]
    exact V.left l h
  rw [h] at f
  refine ⟨_,_,v,joined_union_link u cl f (P.allowed _ _ (P.cheap _)),?_,?_⟩
  · exact ⟨q,hq,p,mem_union_left _ hp,eq.trans Sym2.eq_swap⟩
  rw [← h]
  exact V.right l h

theorem replayed : S.Replayed lev a := ⟨V.ordinary,V.connected,V.allowed⟩

end Reservations.Incidence.Plan.SiteData.Variation.Progressive
#print axioms Reservations.Incidence.Plan.SiteData.Variation.Progressive.replayed
