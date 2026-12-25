import Reservations.CloudJointReplay
import Reservations.CloudJointVariation

/-! The available labels before each time of the schedule, allowing the
ordinary links and the initial forest to depend on the action vector. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData.Variation
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1400000
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  (S : D.Variation) (lev : Fin M → ℕ) (a : Fin k → Action)

structure Entered (G : Edges n) (b : ℕ) : Prop where
  core : ∀ {f}, f ∈ S.core a → f ∈ G
  link : ∀ l, D.ticket lev a l < b → D.reserved l (a l) ∈ G
  ordinary : ∀ j, rowSlot lev (D.ord j) < b → S.first j ∈ G ∧ S.second j ∈ G

theorem entered_row (mon : Monotone lev) (j : Fin m) :
    S.Entered lev a (S.atRow lev a j) (rowSlot lev (D.ord j)) where
  core hf := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))
  link l h := by
    have p := le_of_not_gt (mt (D.place_iff lev a mon j l).mp h.not_gt)
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l, mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩))))))
  ordinary i h := by
    have lt := ((row_strict lev mon).comp D.mono).lt_iff_lt.mp h
    exact ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨i,mem_Iio.mpr lt,rfl⟩)))),
      Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_Iio.mpr lt,rfl⟩))⟩

theorem entered_site (mon : Monotone lev) (l : Fin k) :
    S.Entered lev a (S.atSite lev a l) (D.ticket lev a l) where
  core hf := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))
  link j h := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,D.ranked lev a h,rfl⟩))))))
  ordinary i h := by
    have lt := (D.place_iff lev a mon i l).mpr h
    exact ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩)))),
      Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩))⟩


theorem entered_full (b : ℕ) : S.Entered lev a (S.product a) b where
  core hf := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))
  link j _ := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩))))))
  ordinary i _ := ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨i,mem_univ _,rfl⟩)))),
      Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩))⟩

variable {S lev a} {G : Edges n} {b t : ℕ}
namespace Entered
theorem earlier (h : S.Entered lev a G b) (le : t ≤ b) : S.Entered lev a G t :=
  ⟨h.core,fun _ p => h.link _ (p.trans_le le),fun _ p => h.ordinary _ (p.trans_le le)⟩

theorem start (h : S.Entered lev a G b) {f : Label n} (hf : f ∈ S.start) : f ∈ G :=
  h.core (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf))))

theorem fixed (h : S.Entered lev a G b) (l : Fin k) : D.fixedOf l (a l) ∈ G :=
  h.core (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (mem_copies.mpr ⟨l,mem_univ _,rfl⟩)))))

theorem pair_on (h : S.Entered lev a G b) {l : Fin k} (on : a l = .on) : D.pair l ∈ G :=
  h.core (Multiset.mem_add.mpr (.inr
    (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,on⟩,rfl⟩)))

theorem kept_on (h : S.Entered lev a G b) {l : Fin k} (on : a l = .on) : D.keepOn l ∈ G := by
  have u := h.fixed l
  rw [on] at u
  exact u

theorem reserve_on (h : S.Entered lev a G b) {l : Fin k} (on : a l = .on)
    (lt : firstSlot lev (D.site l) < b) : D.reserveOn l ∈ G := by
  have u := h.link l (by simpa [ticket,on] using lt)
  rw [on] at u
  exact u

theorem pair_done (h : S.Entered lev a G b) {l : Fin k} (past : rowSlot lev (D.site l) < b) :
    P.a (D.site l) ∈ G := by
  by_cases on : a l = .on
  · exact h.pair_on on
  have r := h.link l (by simpa [ticket,on] using past)
  cases z : a l <;> rw [z] at r
  · exact (on z).elim
  · exact r
  exact r

end Entered
end Reservations.Incidence.Plan.SiteData.Variation
#print axioms Reservations.Incidence.Plan.SiteData.Variation.entered_site
