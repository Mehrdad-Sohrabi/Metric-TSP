import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem inner0 : Interior sides ((raw.drop 0).take 8) := by unfold Interior; decide +kernel
theorem inner8 : Interior sides ((raw.drop 8).take 8) := by unfold Interior; decide +kernel
theorem inner16 : Interior sides ((raw.drop 16).take 8) := by unfold Interior; decide +kernel
theorem inner24 : Interior sides ((raw.drop 24).take 8) := by unfold Interior; decide +kernel
theorem inner32 : Interior sides ((raw.drop 32).take 8) := by unfold Interior; decide +kernel
theorem inner40 : Interior sides ((raw.drop 40).take 8) := by unfold Interior; decide +kernel
theorem inner48 : Interior sides ((raw.drop 48).take 8) := by unfold Interior; decide +kernel
theorem inner56 : Interior sides ((raw.drop 56).take 8) := by unfold Interior; decide +kernel
theorem inner64 : Interior sides ((raw.drop 64).take 8) := by unfold Interior; decide +kernel
theorem inner72 : Interior sides ((raw.drop 72).take 8) := by unfold Interior; decide +kernel
theorem inner80 : Interior sides ((raw.drop 80).take 8) := by unfold Interior; decide +kernel
theorem inner88 : Interior sides ((raw.drop 88).take 8) := by unfold Interior; decide +kernel
theorem inner96 : Interior sides ((raw.drop 96).take 8) := by unfold Interior; decide +kernel
theorem inner104 : Interior sides ((raw.drop 104).take 8) := by unfold Interior; decide +kernel
theorem inner112 : Interior sides ((raw.drop 112).take 8) := by unfold Interior; decide +kernel
theorem inner120 : Interior sides ((raw.drop 120).take 8) := by unfold Interior; decide +kernel
theorem inner128 : Interior sides ((raw.drop 128).take 8) := by unfold Interior; decide +kernel
theorem inner136 : Interior sides ((raw.drop 136).take 8) := by unfold Interior; decide +kernel
theorem inner144 : Interior sides ((raw.drop 144).take 8) := by unfold Interior; decide +kernel
theorem inner152 : Interior sides ((raw.drop 152).take 8) := by unfold Interior; decide +kernel
theorem inner160 : Interior sides ((raw.drop 160).take 8) := by unfold Interior; decide +kernel
theorem inner168 : Interior sides ((raw.drop 168).take 8) := by unfold Interior; decide +kernel
theorem inner176 : Interior sides ((raw.drop 176).take 8) := by unfold Interior; decide +kernel
theorem inside : Interior sides raw :=
  (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat (Score.concat inner0 inner8) inner16) inner24) inner32) inner40) inner48) inner56) inner64) inner72) inner80) inner88) inner96) inner104) inner112) inner120) inner128) inner136) inner144) inner152) inner160) inner168) inner176)
end Reservations.DonorTickets.Present
