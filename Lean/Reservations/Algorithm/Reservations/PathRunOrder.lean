import Reservations.PathJointInputs

/-!
# Section 6.3, constructing the earlier edges from higher regions

For any local reservation rule that works at every input parity,
the retained edges can be propagated down the hierarchy. Earlier
reservations stay odd. This lemma does not need a uniform bound on
the price of the local choices.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Route
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) (F : d.Region → Edges n → Dispatch n)

theorem propagate (proper : ∀ R G, (L.localPlan R).Routed G (F R G).opening (F R G).forest)
    (input : ∀ R G, (F R G).prior = G) (Y : Finset d.Region) :
    ∃ H : d.Region → Edges n, let f := fun R => F R (H R)
      (∀ R ∈ Y, Dispatch.trace Y f R) ∧ OddAfter 0 (packets Y f) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with eq|ne
    · subst Y
      exact ⟨fun _ => 0,by simp [packets,OddAfter]⟩
    obtain ⟨R,hr,hmin⟩ := Y.exists_min_image Region.level ne
    obtain ⟨H,ht,ho⟩ := ih _ (erase_ssubset hr)
    let Z := Y.erase R
    let f := fun T => F T (H T)
    let G := (packets Z f).1
    let H' := Function.update H R G
    let f' := fun T => F T (H' T)
    have atR : f' R = F R G := by simp [f',H']
    have atY (S) (hs : S ∈ Z) : f' S = f S := by
      simp [f',H',f,Function.update_of_ne (mem_erase.mp hs).1]
    have heq : packets Y f' = packets Z f + (F R G).packet := by
      have hi : insert R Z = Y := insert_erase hr
      rw [← hi,packets,sum_insert (notMem_erase _ _),atR,add_comm,packets]
      exact congrArg (· + (F R G).packet) (sum_congr rfl (fun T hT => by rw [atY _ hT]))
    refine ⟨H',?_⟩
    change (∀ S ∈ Y, Dispatch.trace Y f' S) ∧ OddAfter 0 (packets Y f')
    constructor
    · intro S hs e he
      by_cases eq : S = R
      · subst S
        rw [atR,input] at he
        change e ∈ (packets Z f).1 at he
        rw [packets,Prod.fst_sum,Multiset.mem_sum] at he
        obtain ⟨T,hT,he⟩ := he
        exact ⟨T,(mem_erase.mp hT).2,hmin _ (mem_erase.mp hT).2,(mem_erase.mp hT).1.symm,
          by rwa [atY _ hT]⟩
      have hz : S ∈ Z := mem_erase.mpr ⟨eq,hs⟩
      rw [atY _ hz] at he
      obtain ⟨T,hT,h1,h2,h3⟩ := ht _ hz _ he
      exact ⟨T,(mem_erase.mp hT).2,h1,h2,by rw [atY _ hT]; exact h3⟩
    rw [heq]
    refine ho.seq ?_ ?_
    · rw [zero_add]
      exact (proper R G).odd
    intro r hr e he
    rw [packets,Prod.snd_sum,Multiset.mem_sum] at hr
    obtain ⟨S,hs,hr⟩ := hr
    exact (smaller_flat ((proper S (H S)).witness hr)
      (mem_erase.mp hs).1 (hmin _ (mem_erase.mp hs).2)).no_cross ((proper R G).contained he)

end Reservations.Bands.Schedules
