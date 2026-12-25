import Reservations.MixVerify19
import Reservations.TestM000
import Reservations.NumericMix.M19V016
import Reservations.NumericMix.M19V024
import Reservations.NumericMix.M19V064
import Reservations.NumericMix.M19V072

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean19_016 : tested data19 dataPacked19 false 16 = true :=
  numericM016 Numeric.ok_19_016_a4 Numeric.ok_19_016_a3 Numeric.ok_19_016_a2 Numeric.ok_19_016_a1
private theorem mean19_017 : tested data19 dataPacked19 false 17 = true :=
  numericM017 Numeric.ok_19_017_a4 Numeric.ok_19_017_a3 Numeric.ok_19_017_a2 Numeric.ok_19_017_a1
private theorem mean19_018 : tested data19 dataPacked19 false 18 = true :=
  numericM018 Numeric.ok_19_018_a4 Numeric.ok_19_018_a3 Numeric.ok_19_018_a2 Numeric.ok_19_018_a1
private theorem mean19_019 : tested data19 dataPacked19 false 19 = true :=
  numericM019 Numeric.ok_19_019_a4 Numeric.ok_19_019_a3 Numeric.ok_19_019_a2 Numeric.ok_19_019_a1
private theorem mean19_020 : tested data19 dataPacked19 false 20 = true :=
  numericM020 Numeric.ok_19_020_a4 Numeric.ok_19_020_a3 Numeric.ok_19_020_a2 Numeric.ok_19_020_a1
private theorem mean19_021 : tested data19 dataPacked19 false 21 = true :=
  numericM021 Numeric.ok_19_021_a4 Numeric.ok_19_021_a3 Numeric.ok_19_021_a2 Numeric.ok_19_021_a1
private theorem mean19_022 : tested data19 dataPacked19 false 22 = true :=
  numericM022 Numeric.ok_19_022_a4 Numeric.ok_19_022_a3 Numeric.ok_19_022_a2 Numeric.ok_19_022_a1
private theorem mean19_023 : tested data19 dataPacked19 false 23 = true :=
  numericM023 Numeric.ok_19_023_a4 Numeric.ok_19_023_a3 Numeric.ok_19_023_a2 Numeric.ok_19_023_a1

theorem spanM19V016 : Segment data19 dataPacked19 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean19_016)
  (single mean19_017))
  (join 18 1 1
  (single mean19_018)
  (single mean19_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean19_020)
  (single mean19_021))
  (join 22 1 1
  (single mean19_022)
  (single mean19_023))))

private theorem mean19_024 : tested data19 dataPacked19 false 24 = true :=
  numericM024 Numeric.ok_19_024_a4 Numeric.ok_19_024_a3 Numeric.ok_19_024_a2 Numeric.ok_19_024_a1
private theorem mean19_025 : tested data19 dataPacked19 false 25 = true :=
  numericM025 Numeric.ok_19_025_a4 Numeric.ok_19_025_a3 Numeric.ok_19_025_a2 Numeric.ok_19_025_a1
private theorem mean19_026 : tested data19 dataPacked19 false 26 = true :=
  numericM026 Numeric.ok_19_026_a4 Numeric.ok_19_026_a3 Numeric.ok_19_026_a2 Numeric.ok_19_026_a1
private theorem mean19_027 : tested data19 dataPacked19 false 27 = true :=
  numericM027 Numeric.ok_19_027_a4 Numeric.ok_19_027_a3 Numeric.ok_19_027_a2 Numeric.ok_19_027_a1
private theorem mean19_028 : tested data19 dataPacked19 false 28 = true :=
  numericM028 Numeric.ok_19_028_a4 Numeric.ok_19_028_a3 Numeric.ok_19_028_a2 Numeric.ok_19_028_a1
private theorem mean19_029 : tested data19 dataPacked19 false 29 = true :=
  numericM029 Numeric.ok_19_029_a4 Numeric.ok_19_029_a3 Numeric.ok_19_029_a2 Numeric.ok_19_029_a1
private theorem mean19_030 : tested data19 dataPacked19 false 30 = true :=
  numericM030 Numeric.ok_19_030_a4 Numeric.ok_19_030_a3 Numeric.ok_19_030_a2 Numeric.ok_19_030_a1
private theorem mean19_031 : tested data19 dataPacked19 false 31 = true :=
  numericM031 Numeric.ok_19_031_a4 Numeric.ok_19_031_a3 Numeric.ok_19_031_a2 Numeric.ok_19_031_a1

theorem spanM19V024 : Segment data19 dataPacked19 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean19_024)
  (single mean19_025))
  (join 26 1 1
  (single mean19_026)
  (single mean19_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean19_028)
  (single mean19_029))
  (join 30 1 1
  (single mean19_030)
  (single mean19_031))))

private theorem mean19_064 : tested data19 dataPacked19 false 64 = true :=
  numericM064 Numeric.ok_19_064_a4 Numeric.ok_19_064_a3 Numeric.ok_19_064_a2 Numeric.ok_19_064_a1
private theorem mean19_065 : tested data19 dataPacked19 false 65 = true :=
  numericM065 Numeric.ok_19_065_a4 Numeric.ok_19_065_a3 Numeric.ok_19_065_a2 Numeric.ok_19_065_a1
private theorem mean19_066 : tested data19 dataPacked19 false 66 = true :=
  numericM066 Numeric.ok_19_066_a4 Numeric.ok_19_066_a3 Numeric.ok_19_066_a2 Numeric.ok_19_066_a1
private theorem mean19_067 : tested data19 dataPacked19 false 67 = true :=
  numericM067 Numeric.ok_19_067_a4 Numeric.ok_19_067_a3 Numeric.ok_19_067_a2 Numeric.ok_19_067_a1
private theorem mean19_068 : tested data19 dataPacked19 false 68 = true :=
  numericM068 Numeric.ok_19_068_a4 Numeric.ok_19_068_a3 Numeric.ok_19_068_a2 Numeric.ok_19_068_a1
private theorem mean19_069 : tested data19 dataPacked19 false 69 = true :=
  numericM069 Numeric.ok_19_069_a4 Numeric.ok_19_069_a3 Numeric.ok_19_069_a2 Numeric.ok_19_069_a1
private theorem mean19_070 : tested data19 dataPacked19 false 70 = true :=
  numericM070 Numeric.ok_19_070_a4 Numeric.ok_19_070_a3 Numeric.ok_19_070_a2 Numeric.ok_19_070_a1
private theorem mean19_071 : tested data19 dataPacked19 false 71 = true :=
  numericM071 Numeric.ok_19_071_a4 Numeric.ok_19_071_a3 Numeric.ok_19_071_a2 Numeric.ok_19_071_a1

theorem spanM19V064 : Segment data19 dataPacked19 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean19_064)
  (single mean19_065))
  (join 66 1 1
  (single mean19_066)
  (single mean19_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean19_068)
  (single mean19_069))
  (join 70 1 1
  (single mean19_070)
  (single mean19_071))))

private theorem mean19_072 : tested data19 dataPacked19 false 72 = true :=
  numericM072 Numeric.ok_19_072_a4 Numeric.ok_19_072_a3 Numeric.ok_19_072_a2 Numeric.ok_19_072_a1
private theorem mean19_073 : tested data19 dataPacked19 false 73 = true :=
  numericM073 Numeric.ok_19_073_a4 Numeric.ok_19_073_a3 Numeric.ok_19_073_a2 Numeric.ok_19_073_a1
private theorem mean19_074 : tested data19 dataPacked19 false 74 = true :=
  numericM074 Numeric.ok_19_074_a4 Numeric.ok_19_074_a3 Numeric.ok_19_074_a2 Numeric.ok_19_074_a1
private theorem mean19_075 : tested data19 dataPacked19 false 75 = true :=
  numericM075 Numeric.ok_19_075_a4 Numeric.ok_19_075_a3 Numeric.ok_19_075_a2 Numeric.ok_19_075_a1
private theorem mean19_076 : tested data19 dataPacked19 false 76 = true :=
  numericM076 Numeric.ok_19_076_a4 Numeric.ok_19_076_a3 Numeric.ok_19_076_a2 Numeric.ok_19_076_a1
private theorem mean19_077 : tested data19 dataPacked19 false 77 = true :=
  numericM077 Numeric.ok_19_077_a4 Numeric.ok_19_077_a3 Numeric.ok_19_077_a2 Numeric.ok_19_077_a1
private theorem mean19_078 : tested data19 dataPacked19 false 78 = true :=
  numericM078 Numeric.ok_19_078_a4 Numeric.ok_19_078_a3 Numeric.ok_19_078_a2 Numeric.ok_19_078_a1
private theorem mean19_079 : tested data19 dataPacked19 false 79 = true :=
  numericM079 Numeric.ok_19_079_a4 Numeric.ok_19_079_a3 Numeric.ok_19_079_a2 Numeric.ok_19_079_a1

theorem spanM19V072 : Segment data19 dataPacked19 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean19_072)
  (single mean19_073))
  (join 74 1 1
  (single mean19_074)
  (single mean19_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean19_076)
  (single mean19_077))
  (join 78 1 1
  (single mean19_078)
  (single mean19_079))))


end Reservations.Exterior.CertKernel.Mixed
