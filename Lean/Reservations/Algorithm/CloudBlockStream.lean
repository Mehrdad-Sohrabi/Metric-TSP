import CloudBlockWire
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Build packets in decreasing level order. The state supplied to each
regional program is the list of all previously purchased copies. -/
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Paper.Cable
open Reservations.Route Bands Region.Schedule
set_option maxHeartbeats 2700000
set_option maxRecDepth 8500

variable {α : Type} (step : α → Rows → Slip)

def stream (jobs : List α) : Slip :=
  jobs.foldl (fun u a => u.join (step a u.1)) ([],[])

theorem stream_last (jobs : List α) (a : α) :
    stream step (jobs ++ [a]) = (stream step jobs).join (step a (stream step jobs).1) := by
  simp [stream]

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (L : d.Schedules hx) (task : d.Region → α)
    (F : d.Region → Edges n → Rows → Dispatch n)

theorem stream_sound
    (proper : ∀ R G es, (L.localPlan R).Routed G (F R G es).opening (F R G es).forest)
    (input : ∀ R G es, (F R G es).prior = G)
    (output : ∀ R G es, Copies G es → Codes (F R G es).packet (step (task R) es))
    (rs : List d.Region) (nd : rs.Nodup)
    (sorted : rs.Pairwise (fun R S => R.level ≤ S.level)) :
    ∃ (H : d.Region → Edges n) (E : d.Region → Rows),
      let f := fun R => F R (H R) (E R)
      (∀ R ∈ rs.toFinset, Dispatch.trace rs.toFinset f R) ∧
      OddAfter 0 (packets rs.toFinset f) ∧
      Codes (packets rs.toFinset f) (stream step (rs.reverse.map task)) := by
  induction rs with
  | nil =>
    refine ⟨fun _ => 0,fun _ => [],?_⟩
    simp [packets,OddAfter,stream,Codes.empty]
  | cons R rs ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨lo,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨H,E,ht,ho,hw⟩ := ih nd sorted
    let Z := rs.toFinset
    let f := fun T => F T (H T) (E T)
    let G := (packets Z f).1
    let u := stream step (rs.reverse.map task)
    let H' := Function.update H R G
    let E' := Function.update E R u.1
    let f' := fun T => F T (H' T) (E' T)
    have hr : R ∉ Z := by simpa [Z]
    have hmin (T) (h : T ∈ Z) := lo T (List.mem_toFinset.mp h)
    have ne (T) (h : T ∈ Z) : T ≠ R := fun e => hr (e ▸ h)
    have atR : f' R = F R G u.1 := by simp [f',H',E']
    have atY (S) (hs : S ∈ Z) : f' S = f S := by
      simp [f',H',E',f,Function.update_of_ne (ne _ hs)]
    have heq : packets (insert R Z) f' = packets Z f + (F R G u.1).packet := by
      rw [packets,sum_insert hr,atR,add_comm,packets]
      exact congrArg (· + (F R G u.1).packet) (sum_congr rfl (fun T hT => by rw [atY _ hT]))
    refine ⟨H',E',?_⟩
    rw [List.toFinset_cons,List.reverse_cons,List.map_append,List.map_singleton,stream_last]
    change (∀ S ∈ insert R Z, Dispatch.trace (insert R Z) f' S) ∧
      OddAfter 0 (packets (insert R Z) f') ∧
      Codes (packets (insert R Z) f') (u.join (step (task R) u.1))
    rw [heq]
    refine ⟨?_,?_,hw.join (output R G u.1 hw.edges)⟩
    · intro S hs e he
      rcases mem_insert.mp hs with eq|hz
      · subst S
        rw [atR,input] at he
        change e ∈ (packets Z f).1 at he
        rw [packets,Prod.fst_sum,Multiset.mem_sum] at he
        obtain ⟨T,hT,he⟩ := he
        exact ⟨T,mem_insert_of_mem hT,hmin _ hT,(ne _ hT).symm,by rwa [atY _ hT]⟩
      rw [atY _ hz] at he
      obtain ⟨T,hT,h1,h2,h3⟩ := ht _ hz _ he
      exact ⟨T,mem_insert_of_mem hT,h1,h2,by rw [atY _ hT]; exact h3⟩
    refine ho.seq ?_ ?_
    · rw [zero_add]
      exact (proper R G u.1).odd
    intro r hr e he
    rw [packets,Prod.snd_sum,Multiset.mem_sum] at hr
    obtain ⟨S,hs,hr⟩ := hr
    exact (smaller_flat ((proper S (H S) (E S)).witness hr)
      (ne _ hs) (hmin _ hs)).no_cross ((proper R G u.1).contained he)

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.stream_sound
