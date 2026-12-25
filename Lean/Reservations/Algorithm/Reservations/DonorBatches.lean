import Reservations.DonorTickets
/-! Splitting the certificate into small independent kernel reductions. -/
namespace Reservations.DonorTickets

def diverse (r : Row) :=
  r.ports.all fun p => r.ports.all fun q =>
    p.group == q.group || p.port.role != .P || q.port.role != .P

structure Passed (ps : List Port) (r : List RawRow) : Prop where
  range : (r.all (RawRow.inRange ps)) = true
  localOK : ((expand ps r).all Row.valid) = true
  unique : ((expand ps r).all diverse) = true

theorem Passed.append {ps : List Port} {a b : List RawRow}
    (x : Passed ps a) (y : Passed ps b) : Passed ps (a ++ b) := by
  constructor
  · simp only [List.all_append,x.range,y.range,Bool.and_self]
  · rw [expand,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨x.localOK,y.localOK⟩
  · rw [expand,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨x.unique,y.unique⟩

def ValidProfiles (ps : List Port) := (ps.all fun p => p.profile.valid) = true

theorem prof_nil : ValidProfiles [] := rfl
theorem prof_next (p : Port) {ps : List Port} (a : p.profile.valid = true) (u : ValidProfiles ps) :
    ValidProfiles (p :: ps) := by
  unfold ValidProfiles at *
  simp only [List.all_cons,a,u,Bool.and_self]
theorem prof_join {a b : List Port} (x : ValidProfiles a) (y : ValidProfiles b) :
    ValidProfiles (a ++ b) := by
  unfold ValidProfiles at *
  simp only [List.all_append,x,y,Bool.and_self]

end Reservations.DonorTickets
