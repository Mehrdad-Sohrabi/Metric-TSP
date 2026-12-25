import Reservations.CloudAcyclicCable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Connectivity for either orientation of an active pair. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Incidence.Plan.SiteData
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T Q : Labels (n+1)} {W : Realized L T}
  {i : Fin L.m} {U V X Y Z : Piece (n+1)} {e p h r : Label (n+1)} {G : Edges (n+1)}

theorem flip_links (a : Links X Y e) : Links Y X e := by
  obtain ⟨u,hu,v,hv,h⟩ := a
  exact ⟨v,hv,u,hu,h.trans Sym2.eq_swap⟩

theorem anchor_link (X : L.Anchor i U (anchorMass L i)) :
    Links U X.A (L.anchorLink (L.final_sub _ _ X.final)) := by
  have h := (L.anchorLink_spec (L.final_sub _ _ X.final)).1
  exact (mem_filter.mp (mem_inter.mp h).1).2

private theorem lift_link (a : Links U X r) (sub : X ⊆ Z) :
    Links ((U ∪ V) ∪ Y) Z r := by
  obtain ⟨u,hu,v,hv,b⟩ := a
  exact ⟨u,mem_union_left _ (mem_union_left _ hu),v,sub hv,b⟩

private theorem tube
    (u : Joined G U) (v : Joined G V) (y : Joined G Y)
    (a : Links U V p) (b : Links V Y h) :
    Joined (G + {p} + {h}) ((U ∪ V) ∪ Y) := by
  have sub : ∀ f ∈ G, f ∈ G + {p} + {h} :=
    fun _ hf => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf)))
  exact Variation.join_trial (joined_mono u sub) (joined_mono v sub) (joined_mono y sub)
    (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl)))))
    (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))) a (.inr b)

theorem cable_path (hT : Bands.Greedy L.priorityKey T)
    (uv : L.Ends i U V) (x : X ∈ L.finalContactsAt i U) (y : Y ∈ L.finalContactsAt i V)
    (pair : Links U V p) (kept : Links V Y h) (reserved : Links U X r)
    (edge : Links X Y e) : ConnectedEnds
      ((T ∩ d.F (L.site i).level).val + {p} + {h} + {r}) e := by
  have u := lower_joined hT (L.end_cell uv.mem.1).1
  have v := lower_joined hT (L.end_cell uv.mem.2).1
  have tube' := tube u v (contact_joined hT y) pair kept
  let G := (T ∩ d.F (L.site i).level).val + {p} + {h} + {r}
  have tg : Joined G ((U ∪ V) ∪ Y) := joined_mono tube'
    (fun _ hf => Multiset.mem_add.mpr (.inl hf))
  have xg : Joined G X := joined_mono (contact_joined hT x)
    (fun _ hf => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf))))))
  have join := joined_union_link tg xg
    (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))) (lift_link reserved Subset.rfl)
  obtain ⟨a,ha,b,hb,rfl⟩ := edge
  have path := join a (mem_union_right _ ha) b (mem_union_left _ (mem_union_right _ hb))
  intro c d h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact path
  exact path.symm

theorem span_contacts (hT : Bands.Greedy L.priorityKey T)
    (sub : ∀ f ∈ (T ∩ d.F (L.site i).level).val, f ∈ G)
    (uv : L.Ends i U V) (x : X ∈ L.finalContactsAt i U) (y : Y ∈ L.finalContactsAt i V)
    (pair : Links U V p) (kept : Links V Y h) (reserved : Links U X r)
    (contacts : ∃ Z, Joined G Z ∧ ∀ A ∈ L.finalContactsAt i U, A ⊆ Z) :
    ∃ K M, Joined (G + {p} + {h}) K ∧ Joined (G + {p} + {h}) M ∧
      Links K M r ∧ ∀ f ∈ L.finalLabels i U, Links K M f := by
  obtain ⟨Z,join,all⟩ := contacts
  have u := joined_mono (lower_joined hT (L.end_cell uv.mem.1).1) sub
  have v := joined_mono (lower_joined hT (L.end_cell uv.mem.2).1) sub
  have y' := joined_mono (contact_joined hT y) sub
  refine ⟨_,Z,tube u v y' pair kept,joined_mono join ?_,lift_link reserved (all _ x),?_⟩
  · intro f hf
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf)))
  intro f hf
  obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
  exact lift_link (mem_filter.mp (mem_inter.mp hf).1).2 (all A hA)

end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.span_contacts
