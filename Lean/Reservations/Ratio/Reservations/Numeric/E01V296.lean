import Reservations.UltraFixed
import Reservations.UltraInput01

namespace Reservations.Exterior.CertKernel.Ultra.Numeric
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem ok_01_296_a4 : pointCheck data01 dataPacked01 296 ⟨6304472,18661237,27618630,27250381,20165282,6304471,18661236,27618629,27250380,20165281⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_296_a3 : pointCheck data01 dataPacked01 296 ⟨300734,890173,1317455,97491640,0,300733,890172,1317454,97491639,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_296_b4 : pointCheck data01 dataPacked01 296 ⟨0,22518141,33326849,25376444,18778569,0,22518140,33326848,25376443,18778568⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_296_b3 : pointCheck data01 dataPacked01 296 ⟨0,1149426,1701150,97149426,0,0,1149425,1701149,97149425,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_297_a4 : pointCheck data01 dataPacked01 297 ⟨6254376,18575495,27584610,27308764,20276757,6254375,18575494,27584609,27308763,20276756⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_297_a3 : pointCheck data01 dataPacked01 297 ⟨224712,667394,991079,98116817,0,224711,667393,991078,98116816,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_297_b4 : pointCheck data01 dataPacked01 297 ⟨0,22391888,33251954,25455472,18900688,0,22391887,33251953,25455471,18900687⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_297_b3 : pointCheck data01 dataPacked01 297 ⟨0,860833,1278336,97860833,0,0,860832,1278335,97860832,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_298_a4 : pointCheck data01 dataPacked01 298 ⟨6204747,18490144,27550315,27366646,20388151,6204746,18490143,27550314,27366645,20388150⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_298_a3 : pointCheck data01 dataPacked01 298 ⟨149252,444770,662707,98743273,0,149251,444769,662706,98743272,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_298_b4 : pointCheck data01 dataPacked01 298 ⟨0,22266510,33177100,25533749,19022643,0,22266509,33177099,25533748,19022642⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_298_b3 : pointCheck data01 dataPacked01 298 ⟨0,573066,853869,98573066,0,0,573065,853868,98573065,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_299_a4 : pointCheck data01 dataPacked01 299 ⟨6155580,18405183,27515748,27424029,20499462,6155579,18405182,27515747,27424028,20499461⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_299_a3 : pointCheck data01 dataPacked01 299 ⟨74350,222305,332345,99371003,0,74349,222304,332344,99371002,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_299_b4 : pointCheck data01 dataPacked01 299 ⟨0,22141999,33102289,25611281,19144433,0,22141998,33102288,25611280,19144432⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_299_b3 : pointCheck data01 dataPacked01 299 ⟨0,286124,427754,99286124,0,0,286123,427753,99286123,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_300_a4 : pointCheck data01 dataPacked01 300 ⟨6106871,18320611,27480917,27480917,20610688,6106870,18320610,27480916,27480916,20610687⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_300_b4 : pointCheck data01 dataPacked01 300 ⟨0,22018349,33027523,25688074,19266056,0,22018348,33027522,25688073,19266055⟩ = true := Quick.yes (by decide +kernel)

end Reservations.Exterior.CertKernel.Ultra.Numeric
