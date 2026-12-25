import Reservations.UltraFixed
import Reservations.MixInput04

namespace Reservations.Exterior.CertKernel.Mixed.Numeric
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem ok_04_000_a4 : pointCheck data04 dataPacked04 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_000_a3 : pointCheck data04 dataPacked04 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_000_a2 : pointCheck data04 dataPacked04 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_000_a1 : pointCheck data04 dataPacked04 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_001_a4 : pointCheck data04 dataPacked04 1 ⟨99004984,990050,4951,17,1,99004983,990049,4950,16,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_001_a3 : pointCheck data04 dataPacked04 1 ⟨99004984,990050,4951,17,0,99004983,990049,4950,16,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_001_a2 : pointCheck data04 dataPacked04 1 ⟨99004976,990050,4976,0,0,99004975,990049,4975,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_001_a1 : pointCheck data04 dataPacked04 1 ⟨99000000,1000000,0,0,0,99000000,1000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_002_a4 : pointCheck data04 dataPacked04 2 ⟨98019868,1960398,19604,131,1,98019867,1960397,19603,130,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_002_a3 : pointCheck data04 dataPacked04 2 ⟨98019868,1960398,19604,132,0,98019867,1960397,19603,131,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_002_a2 : pointCheck data04 dataPacked04 2 ⟨98019802,1960397,19802,0,0,98019801,1960396,19801,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_002_a1 : pointCheck data04 dataPacked04 2 ⟨98000000,2000000,0,0,0,98000000,2000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_003_a4 : pointCheck data04 dataPacked04 3 ⟨97044554,2911337,43671,437,4,97044553,2911336,43670,436,3⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_003_a3 : pointCheck data04 dataPacked04 3 ⟨97044553,2911337,43671,442,0,97044552,2911336,43670,441,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_003_a2 : pointCheck data04 dataPacked04 3 ⟨97044335,2911331,44335,0,0,97044334,2911330,44334,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_003_a1 : pointCheck data04 dataPacked04 3 ⟨97000000,3000000,0,0,0,97000000,3000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_004_a4 : pointCheck data04 dataPacked04 4 ⟨96078944,3843158,76864,1025,11,96078943,3843157,76863,1024,10⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_004_a3 : pointCheck data04 dataPacked04 4 ⟨96078941,3843158,76864,1039,0,96078940,3843157,76863,1038,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_004_a2 : pointCheck data04 dataPacked04 4 ⟨96078432,3843138,78432,0,0,96078431,3843137,78431,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_004_a1 : pointCheck data04 dataPacked04 4 ⟨96000000,4000000,0,0,0,96000000,4000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_005_a4 : pointCheck data04 dataPacked04 5 ⟨95122943,4756148,118904,1982,25,95122942,4756147,118903,1981,24⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_005_a3 : pointCheck data04 dataPacked04 5 ⟨95122935,4756147,118904,2016,0,95122934,4756146,118903,2015,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_005_a2 : pointCheck data04 dataPacked04 5 ⟨95121952,4756098,121952,0,0,95121951,4756097,121951,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_005_a1 : pointCheck data04 dataPacked04 5 ⟨95000000,5000000,0,0,0,95000000,5000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_006_a4 : pointCheck data04 dataPacked04 6 ⟨94176454,5650588,169518,3391,51,94176453,5650587,169517,3390,50⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_006_a3 : pointCheck data04 dataPacked04 6 ⟨94176437,5650587,169518,3460,0,94176436,5650586,169517,3459,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_006_a2 : pointCheck data04 dataPacked04 6 ⟨94174758,5650486,174758,0,0,94174757,5650485,174757,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_006_a1 : pointCheck data04 dataPacked04 6 ⟨94000000,6000000,0,0,0,94000000,6000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_007_a4 : pointCheck data04 dataPacked04 7 ⟨93239384,6526757,228437,5331,94,93239383,6526756,228436,5330,93⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_007_a3 : pointCheck data04 dataPacked04 7 ⟨93239352,6526755,228437,5458,0,93239351,6526754,228436,5457,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_007_a2 : pointCheck data04 dataPacked04 7 ⟨93236715,6526571,236715,0,0,93236714,6526570,236714,0,0⟩ = true := Quick.yes (by decide +kernel)
theorem ok_04_007_a1 : pointCheck data04 dataPacked04 7 ⟨93000000,7000000,0,0,0,93000000,7000000,0,0,0⟩ = true := Quick.yes (by decide +kernel)

end Reservations.Exterior.CertKernel.Mixed.Numeric
