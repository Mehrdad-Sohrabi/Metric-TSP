import Reservations.UltraFixed
import Reservations.MixInput01

namespace Reservations.Exterior.CertKernel.Mixed.Numeric
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem ok_01_008_a4 : pointCheck data01 dataPacked01 8 ⟨92311637,7384931,295398,7878,158,92311636,7384930,295397,7877,157⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_008_a3 : pointCheck data01 dataPacked01 8 ⟨92311584,7384927,295398,8094,0,92311583,7384926,295397,8093,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_008_a2 : pointCheck data01 dataPacked01 8 ⟨92307693,7384616,307693,0,0,92307692,7384615,307692,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_008_a1 : pointCheck data01 dataPacked01 8 ⟨92000000,8000000,0,0,0,92000000,8000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_009_a4 : pointCheck data01 dataPacked01 9 ⟨91393123,8225382,370143,11105,250,91393122,8225381,370142,11104,249⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_009_a3 : pointCheck data01 dataPacked01 9 ⟨91393038,8225374,370142,11448,0,91393037,8225373,370141,11447,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_009_a2 : pointCheck data01 dataPacked01 9 ⟨91387560,8224881,387560,0,0,91387559,8224880,387559,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_009_a1 : pointCheck data01 dataPacked01 9 ⟨91000000,9000000,0,0,0,91000000,9000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_010_a4 : pointCheck data01 dataPacked01 10 ⟨90483749,9048375,452419,15081,378,90483748,9048374,452418,15080,377⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_010_a3 : pointCheck data01 dataPacked01 10 ⟨90483620,9048362,452419,15601,0,90483619,9048361,452418,15600,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_010_a2 : pointCheck data01 dataPacked01 10 ⟨90476191,9047620,476191,0,0,90476190,9047619,476190,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_010_a1 : pointCheck data01 dataPacked01 10 ⟨90000000,10000000,0,0,0,90000000,10000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_011_a4 : pointCheck data01 dataPacked01 11 ⟨89583425,9854177,541980,19873,547,89583424,9854176,541979,19872,546⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_011_a3 : pointCheck data01 dataPacked01 11 ⟨89583237,9854157,541979,20629,0,89583236,9854156,541978,20628,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_011_a2 : pointCheck data01 dataPacked01 11 ⟨89573460,9853081,573460,0,0,89573459,9853080,573459,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_011_a1 : pointCheck data01 dataPacked01 11 ⟨89000000,11000000,0,0,0,89000000,11000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_012_a4 : pointCheck data01 dataPacked01 12 ⟨88692061,10643048,638583,25544,767,88692060,10643047,638582,25543,766⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_012_a3 : pointCheck data01 dataPacked01 12 ⟨88691797,10643016,638581,26608,0,88691796,10643015,638580,26607,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_012_a2 : pointCheck data01 dataPacked01 12 ⟨88679246,10641510,679246,0,0,88679245,10641509,679245,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_012_a1 : pointCheck data01 dataPacked01 12 ⟨88000000,12000000,0,0,0,88000000,12000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_013_a4 : pointCheck data01 dataPacked01 13 ⟨87809568,11415244,741991,32153,1045,87809567,11415243,741990,32152,1044⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_013_a3 : pointCheck data01 dataPacked01 13 ⟨87809207,11415197,741988,33610,0,87809206,11415196,741987,33609,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_013_a2 : pointCheck data01 dataPacked01 13 ⟨87793428,11413146,793428,0,0,87793427,11413145,793427,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_013_a1 : pointCheck data01 dataPacked01 13 ⟨87000000,13000000,0,0,0,87000000,13000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_014_a4 : pointCheck data01 dataPacked01 14 ⟨86935859,12171021,851972,39759,1392,86935858,12171020,851971,39758,1391⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_014_a3 : pointCheck data01 dataPacked01 14 ⟨86935377,12170953,851967,41705,0,86935376,12170952,851966,41704,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_014_a2 : pointCheck data01 dataPacked01 14 ⟨86915888,12168225,915888,0,0,86915887,12168224,915887,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_014_a1 : pointCheck data01 dataPacked01 14 ⟨86000000,14000000,0,0,0,86000000,14000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_015_a4 : pointCheck data01 dataPacked01 15 ⟨86070846,12910627,968298,48415,1816,86070845,12910626,968297,48414,1815⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_015_a3 : pointCheck data01 dataPacked01 15 ⟨86070216,12910533,968290,50963,0,86070215,12910532,968289,50962,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_015_a2 : pointCheck data01 dataPacked01 15 ⟨86046512,12906977,1046512,0,0,86046511,12906976,1046511,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_01_015_a1 : pointCheck data01 dataPacked01 15 ⟨85000000,15000000,0,0,0,85000000,15000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)

end Reservations.Exterior.CertKernel.Mixed.Numeric
