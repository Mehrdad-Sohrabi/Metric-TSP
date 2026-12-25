import Reservations.MixVerify14
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M14V000
import Reservations.NumericMix.M14V008
import Reservations.NumericMix.M14V016
import Reservations.NumericMix.M14V024
import Reservations.NumericMix.M14V064
import Reservations.NumericMix.M14V072
import Reservations.NumericMix.M14V088
import Reservations.NumericMix.M14V096
import Reservations.NumericMix.M14V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean14_000 : tested data14 dataPacked14 false 0 = true :=
  numericM000 Numeric.ok_14_000_a4 Numeric.ok_14_000_a3 Numeric.ok_14_000_a2 Numeric.ok_14_000_a1
private theorem mean14_001 : tested data14 dataPacked14 false 1 = true :=
  numericM001 Numeric.ok_14_001_a4 Numeric.ok_14_001_a3 Numeric.ok_14_001_a2 Numeric.ok_14_001_a1
private theorem mean14_002 : tested data14 dataPacked14 false 2 = true :=
  numericM002 Numeric.ok_14_002_a4 Numeric.ok_14_002_a3 Numeric.ok_14_002_a2 Numeric.ok_14_002_a1
private theorem mean14_003 : tested data14 dataPacked14 false 3 = true :=
  numericM003 Numeric.ok_14_003_a4 Numeric.ok_14_003_a3 Numeric.ok_14_003_a2 Numeric.ok_14_003_a1
private theorem mean14_004 : tested data14 dataPacked14 false 4 = true :=
  numericM004 Numeric.ok_14_004_a4 Numeric.ok_14_004_a3 Numeric.ok_14_004_a2 Numeric.ok_14_004_a1
private theorem mean14_005 : tested data14 dataPacked14 false 5 = true :=
  numericM005 Numeric.ok_14_005_a4 Numeric.ok_14_005_a3 Numeric.ok_14_005_a2 Numeric.ok_14_005_a1
private theorem mean14_006 : tested data14 dataPacked14 false 6 = true :=
  numericM006 Numeric.ok_14_006_a4 Numeric.ok_14_006_a3 Numeric.ok_14_006_a2 Numeric.ok_14_006_a1
private theorem mean14_007 : tested data14 dataPacked14 false 7 = true :=
  numericM007 Numeric.ok_14_007_a4 Numeric.ok_14_007_a3 Numeric.ok_14_007_a2 Numeric.ok_14_007_a1

theorem spanM14V000 : Segment data14 dataPacked14 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean14_000)
  (single mean14_001))
  (join 2 1 1
  (single mean14_002)
  (single mean14_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean14_004)
  (single mean14_005))
  (join 6 1 1
  (single mean14_006)
  (single mean14_007))))

private theorem mean14_008 : tested data14 dataPacked14 false 8 = true :=
  numericM008 Numeric.ok_14_008_a4 Numeric.ok_14_008_a3 Numeric.ok_14_008_a2 Numeric.ok_14_008_a1
private theorem mean14_009 : tested data14 dataPacked14 false 9 = true :=
  numericM009 Numeric.ok_14_009_a4 Numeric.ok_14_009_a3 Numeric.ok_14_009_a2 Numeric.ok_14_009_a1
private theorem mean14_010 : tested data14 dataPacked14 false 10 = true :=
  numericM010 Numeric.ok_14_010_a4 Numeric.ok_14_010_a3 Numeric.ok_14_010_a2 Numeric.ok_14_010_a1
private theorem mean14_011 : tested data14 dataPacked14 false 11 = true :=
  numericM011 Numeric.ok_14_011_a4 Numeric.ok_14_011_a3 Numeric.ok_14_011_a2 Numeric.ok_14_011_a1
private theorem mean14_012 : tested data14 dataPacked14 false 12 = true :=
  numericM012 Numeric.ok_14_012_a4 Numeric.ok_14_012_a3 Numeric.ok_14_012_a2 Numeric.ok_14_012_a1
private theorem mean14_013 : tested data14 dataPacked14 false 13 = true :=
  numericM013 Numeric.ok_14_013_a4 Numeric.ok_14_013_a3 Numeric.ok_14_013_a2 Numeric.ok_14_013_a1
private theorem mean14_014 : tested data14 dataPacked14 false 14 = true :=
  numericM014 Numeric.ok_14_014_a4 Numeric.ok_14_014_a3 Numeric.ok_14_014_a2 Numeric.ok_14_014_a1
private theorem mean14_015 : tested data14 dataPacked14 false 15 = true :=
  numericM015 Numeric.ok_14_015_a4 Numeric.ok_14_015_a3 Numeric.ok_14_015_a2 Numeric.ok_14_015_a1

theorem spanM14V008 : Segment data14 dataPacked14 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean14_008)
  (single mean14_009))
  (join 10 1 1
  (single mean14_010)
  (single mean14_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean14_012)
  (single mean14_013))
  (join 14 1 1
  (single mean14_014)
  (single mean14_015))))

private theorem mean14_016 : tested data14 dataPacked14 false 16 = true :=
  numericM016 Numeric.ok_14_016_a4 Numeric.ok_14_016_a3 Numeric.ok_14_016_a2 Numeric.ok_14_016_a1
private theorem mean14_017 : tested data14 dataPacked14 false 17 = true :=
  numericM017 Numeric.ok_14_017_a4 Numeric.ok_14_017_a3 Numeric.ok_14_017_a2 Numeric.ok_14_017_a1
private theorem mean14_018 : tested data14 dataPacked14 false 18 = true :=
  numericM018 Numeric.ok_14_018_a4 Numeric.ok_14_018_a3 Numeric.ok_14_018_a2 Numeric.ok_14_018_a1
private theorem mean14_019 : tested data14 dataPacked14 false 19 = true :=
  numericM019 Numeric.ok_14_019_a4 Numeric.ok_14_019_a3 Numeric.ok_14_019_a2 Numeric.ok_14_019_a1
private theorem mean14_020 : tested data14 dataPacked14 false 20 = true :=
  numericM020 Numeric.ok_14_020_a4 Numeric.ok_14_020_a3 Numeric.ok_14_020_a2 Numeric.ok_14_020_a1
private theorem mean14_021 : tested data14 dataPacked14 false 21 = true :=
  numericM021 Numeric.ok_14_021_a4 Numeric.ok_14_021_a3 Numeric.ok_14_021_a2 Numeric.ok_14_021_a1
private theorem mean14_022 : tested data14 dataPacked14 false 22 = true :=
  numericM022 Numeric.ok_14_022_a4 Numeric.ok_14_022_a3 Numeric.ok_14_022_a2 Numeric.ok_14_022_a1
private theorem mean14_023 : tested data14 dataPacked14 false 23 = true :=
  numericM023 Numeric.ok_14_023_a4 Numeric.ok_14_023_a3 Numeric.ok_14_023_a2 Numeric.ok_14_023_a1

theorem spanM14V016 : Segment data14 dataPacked14 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean14_016)
  (single mean14_017))
  (join 18 1 1
  (single mean14_018)
  (single mean14_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean14_020)
  (single mean14_021))
  (join 22 1 1
  (single mean14_022)
  (single mean14_023))))

private theorem mean14_024 : tested data14 dataPacked14 false 24 = true :=
  numericM024 Numeric.ok_14_024_a4 Numeric.ok_14_024_a3 Numeric.ok_14_024_a2 Numeric.ok_14_024_a1
private theorem mean14_025 : tested data14 dataPacked14 false 25 = true :=
  numericM025 Numeric.ok_14_025_a4 Numeric.ok_14_025_a3 Numeric.ok_14_025_a2 Numeric.ok_14_025_a1
private theorem mean14_026 : tested data14 dataPacked14 false 26 = true :=
  numericM026 Numeric.ok_14_026_a4 Numeric.ok_14_026_a3 Numeric.ok_14_026_a2 Numeric.ok_14_026_a1
private theorem mean14_027 : tested data14 dataPacked14 false 27 = true :=
  numericM027 Numeric.ok_14_027_a4 Numeric.ok_14_027_a3 Numeric.ok_14_027_a2 Numeric.ok_14_027_a1
private theorem mean14_028 : tested data14 dataPacked14 false 28 = true :=
  numericM028 Numeric.ok_14_028_a4 Numeric.ok_14_028_a3 Numeric.ok_14_028_a2 Numeric.ok_14_028_a1
private theorem mean14_029 : tested data14 dataPacked14 false 29 = true :=
  numericM029 Numeric.ok_14_029_a4 Numeric.ok_14_029_a3 Numeric.ok_14_029_a2 Numeric.ok_14_029_a1
private theorem mean14_030 : tested data14 dataPacked14 false 30 = true :=
  numericM030 Numeric.ok_14_030_a4 Numeric.ok_14_030_a3 Numeric.ok_14_030_a2 Numeric.ok_14_030_a1
private theorem mean14_031 : tested data14 dataPacked14 false 31 = true :=
  numericM031 Numeric.ok_14_031_a4 Numeric.ok_14_031_a3 Numeric.ok_14_031_a2 Numeric.ok_14_031_a1

theorem spanM14V024 : Segment data14 dataPacked14 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean14_024)
  (single mean14_025))
  (join 26 1 1
  (single mean14_026)
  (single mean14_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean14_028)
  (single mean14_029))
  (join 30 1 1
  (single mean14_030)
  (single mean14_031))))

private theorem mean14_064 : tested data14 dataPacked14 false 64 = true :=
  numericM064 Numeric.ok_14_064_a4 Numeric.ok_14_064_a3 Numeric.ok_14_064_a2 Numeric.ok_14_064_a1
private theorem mean14_065 : tested data14 dataPacked14 false 65 = true :=
  numericM065 Numeric.ok_14_065_a4 Numeric.ok_14_065_a3 Numeric.ok_14_065_a2 Numeric.ok_14_065_a1
private theorem mean14_066 : tested data14 dataPacked14 false 66 = true :=
  numericM066 Numeric.ok_14_066_a4 Numeric.ok_14_066_a3 Numeric.ok_14_066_a2 Numeric.ok_14_066_a1
private theorem mean14_067 : tested data14 dataPacked14 false 67 = true :=
  numericM067 Numeric.ok_14_067_a4 Numeric.ok_14_067_a3 Numeric.ok_14_067_a2 Numeric.ok_14_067_a1
private theorem mean14_068 : tested data14 dataPacked14 false 68 = true :=
  numericM068 Numeric.ok_14_068_a4 Numeric.ok_14_068_a3 Numeric.ok_14_068_a2 Numeric.ok_14_068_a1
private theorem mean14_069 : tested data14 dataPacked14 false 69 = true :=
  numericM069 Numeric.ok_14_069_a4 Numeric.ok_14_069_a3 Numeric.ok_14_069_a2 Numeric.ok_14_069_a1
private theorem mean14_070 : tested data14 dataPacked14 false 70 = true :=
  numericM070 Numeric.ok_14_070_a4 Numeric.ok_14_070_a3 Numeric.ok_14_070_a2 Numeric.ok_14_070_a1
private theorem mean14_071 : tested data14 dataPacked14 false 71 = true :=
  numericM071 Numeric.ok_14_071_a4 Numeric.ok_14_071_a3 Numeric.ok_14_071_a2 Numeric.ok_14_071_a1

theorem spanM14V064 : Segment data14 dataPacked14 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean14_064)
  (single mean14_065))
  (join 66 1 1
  (single mean14_066)
  (single mean14_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean14_068)
  (single mean14_069))
  (join 70 1 1
  (single mean14_070)
  (single mean14_071))))

private theorem mean14_072 : tested data14 dataPacked14 false 72 = true :=
  numericM072 Numeric.ok_14_072_a4 Numeric.ok_14_072_a3 Numeric.ok_14_072_a2 Numeric.ok_14_072_a1
private theorem mean14_073 : tested data14 dataPacked14 false 73 = true :=
  numericM073 Numeric.ok_14_073_a4 Numeric.ok_14_073_a3 Numeric.ok_14_073_a2 Numeric.ok_14_073_a1
private theorem mean14_074 : tested data14 dataPacked14 false 74 = true :=
  numericM074 Numeric.ok_14_074_a4 Numeric.ok_14_074_a3 Numeric.ok_14_074_a2 Numeric.ok_14_074_a1
private theorem mean14_075 : tested data14 dataPacked14 false 75 = true :=
  numericM075 Numeric.ok_14_075_a4 Numeric.ok_14_075_a3 Numeric.ok_14_075_a2 Numeric.ok_14_075_a1
private theorem mean14_076 : tested data14 dataPacked14 false 76 = true :=
  numericM076 Numeric.ok_14_076_a4 Numeric.ok_14_076_a3 Numeric.ok_14_076_a2 Numeric.ok_14_076_a1
private theorem mean14_077 : tested data14 dataPacked14 false 77 = true :=
  numericM077 Numeric.ok_14_077_a4 Numeric.ok_14_077_a3 Numeric.ok_14_077_a2 Numeric.ok_14_077_a1
private theorem mean14_078 : tested data14 dataPacked14 false 78 = true :=
  numericM078 Numeric.ok_14_078_a4 Numeric.ok_14_078_a3 Numeric.ok_14_078_a2 Numeric.ok_14_078_a1
private theorem mean14_079 : tested data14 dataPacked14 false 79 = true :=
  numericM079 Numeric.ok_14_079_a4 Numeric.ok_14_079_a3 Numeric.ok_14_079_a2 Numeric.ok_14_079_a1

theorem spanM14V072 : Segment data14 dataPacked14 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean14_072)
  (single mean14_073))
  (join 74 1 1
  (single mean14_074)
  (single mean14_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean14_076)
  (single mean14_077))
  (join 78 1 1
  (single mean14_078)
  (single mean14_079))))

private theorem mean14_088 : tested data14 dataPacked14 false 88 = true :=
  numericM088 Numeric.ok_14_088_a4 Numeric.ok_14_088_a3 Numeric.ok_14_088_a2 Numeric.ok_14_088_a1
private theorem mean14_089 : tested data14 dataPacked14 false 89 = true :=
  numericM089 Numeric.ok_14_089_a4 Numeric.ok_14_089_a3 Numeric.ok_14_089_a2 Numeric.ok_14_089_a1
private theorem mean14_090 : tested data14 dataPacked14 false 90 = true :=
  numericM090 Numeric.ok_14_090_a4 Numeric.ok_14_090_a3 Numeric.ok_14_090_a2 Numeric.ok_14_090_a1
private theorem mean14_091 : tested data14 dataPacked14 false 91 = true :=
  numericM091 Numeric.ok_14_091_a4 Numeric.ok_14_091_a3 Numeric.ok_14_091_a2 Numeric.ok_14_091_a1
private theorem mean14_092 : tested data14 dataPacked14 false 92 = true :=
  numericM092 Numeric.ok_14_092_a4 Numeric.ok_14_092_a3 Numeric.ok_14_092_a2 Numeric.ok_14_092_a1
private theorem mean14_093 : tested data14 dataPacked14 false 93 = true :=
  numericM093 Numeric.ok_14_093_a4 Numeric.ok_14_093_a3 Numeric.ok_14_093_a2 Numeric.ok_14_093_a1
private theorem mean14_094 : tested data14 dataPacked14 false 94 = true :=
  numericM094 Numeric.ok_14_094_a4 Numeric.ok_14_094_a3 Numeric.ok_14_094_a2 Numeric.ok_14_094_a1
private theorem mean14_095 : tested data14 dataPacked14 false 95 = true :=
  numericM095 Numeric.ok_14_095_a4 Numeric.ok_14_095_a3 Numeric.ok_14_095_a2 Numeric.ok_14_095_a1

theorem spanM14V088 : Segment data14 dataPacked14 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean14_088)
  (single mean14_089))
  (join 90 1 1
  (single mean14_090)
  (single mean14_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean14_092)
  (single mean14_093))
  (join 94 1 1
  (single mean14_094)
  (single mean14_095))))

private theorem mean14_096 : tested data14 dataPacked14 true 96 = true :=
  numericS096 Numeric.ok_14_096_a4 Numeric.ok_14_096_a5 Numeric.ok_14_096_a3 Numeric.ok_14_096_a2 Numeric.ok_14_096_a1
private theorem mean14_097 : tested data14 dataPacked14 true 97 = true :=
  numericS097 Numeric.ok_14_097_a4 Numeric.ok_14_097_a5 Numeric.ok_14_097_a3 Numeric.ok_14_097_a2 Numeric.ok_14_097_a1
private theorem mean14_098 : tested data14 dataPacked14 true 98 = true :=
  numericS098 Numeric.ok_14_098_a4 Numeric.ok_14_098_a5 Numeric.ok_14_098_a3 Numeric.ok_14_098_a2 Numeric.ok_14_098_a1
private theorem mean14_099 : tested data14 dataPacked14 true 99 = true :=
  numericS099 Numeric.ok_14_099_a4 Numeric.ok_14_099_a5 Numeric.ok_14_099_a3 Numeric.ok_14_099_a2 Numeric.ok_14_099_a1
private theorem mean14_100 : tested data14 dataPacked14 true 100 = true :=
  numericS100 Numeric.ok_14_100_a4 Numeric.ok_14_100_a5 Numeric.ok_14_100_a3 Numeric.ok_14_100_a2 Numeric.ok_14_100_b4 Numeric.ok_14_100_b3 Numeric.ok_14_100_b2
private theorem mean14_101 : tested data14 dataPacked14 true 101 = true :=
  numericS101 Numeric.ok_14_101_a4 Numeric.ok_14_101_a5 Numeric.ok_14_101_a3 Numeric.ok_14_101_a2 Numeric.ok_14_101_b4 Numeric.ok_14_101_b5 Numeric.ok_14_101_b3 Numeric.ok_14_101_b2
private theorem mean14_102 : tested data14 dataPacked14 true 102 = true :=
  numericS102 Numeric.ok_14_102_a4 Numeric.ok_14_102_a5 Numeric.ok_14_102_a3 Numeric.ok_14_102_a2 Numeric.ok_14_102_b4 Numeric.ok_14_102_b5 Numeric.ok_14_102_b3 Numeric.ok_14_102_b2
private theorem mean14_103 : tested data14 dataPacked14 true 103 = true :=
  numericS103 Numeric.ok_14_103_a4 Numeric.ok_14_103_a5 Numeric.ok_14_103_a3 Numeric.ok_14_103_a2 Numeric.ok_14_103_b4 Numeric.ok_14_103_b5 Numeric.ok_14_103_b3 Numeric.ok_14_103_b2

theorem spanM14V096 : Segment data14 dataPacked14 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean14_096)
  (single mean14_097))
  (join 98 1 1
  (single mean14_098)
  (single mean14_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean14_100)
  (single mean14_101))
  (join 102 1 1
  (single mean14_102)
  (single mean14_103))))

private theorem mean14_136 : tested data14 dataPacked14 false 136 = true :=
  numericM136 Numeric.ok_14_136_a4 Numeric.ok_14_136_a3 Numeric.ok_14_136_a2 Numeric.ok_14_136_b4 Numeric.ok_14_136_b3 Numeric.ok_14_136_b2
private theorem mean14_137 : tested data14 dataPacked14 false 137 = true :=
  numericM137 Numeric.ok_14_137_a4 Numeric.ok_14_137_a3 Numeric.ok_14_137_a2 Numeric.ok_14_137_b4 Numeric.ok_14_137_b3 Numeric.ok_14_137_b2
private theorem mean14_138 : tested data14 dataPacked14 false 138 = true :=
  numericM138 Numeric.ok_14_138_a4 Numeric.ok_14_138_a3 Numeric.ok_14_138_a2 Numeric.ok_14_138_b4 Numeric.ok_14_138_b3 Numeric.ok_14_138_b2
private theorem mean14_139 : tested data14 dataPacked14 false 139 = true :=
  numericM139 Numeric.ok_14_139_a4 Numeric.ok_14_139_a3 Numeric.ok_14_139_a2 Numeric.ok_14_139_b4 Numeric.ok_14_139_b3 Numeric.ok_14_139_b2
private theorem mean14_140 : tested data14 dataPacked14 false 140 = true :=
  numericM140 Numeric.ok_14_140_a4 Numeric.ok_14_140_a3 Numeric.ok_14_140_a2 Numeric.ok_14_140_b4 Numeric.ok_14_140_b3 Numeric.ok_14_140_b2

theorem spanM14V136 : Segment data14 dataPacked14 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean14_136)
  (single mean14_137))
  (join 138 1 2
  (single mean14_138)
  (join 139 1 1
  (single mean14_139)
  (single mean14_140))))


end Reservations.Exterior.CertKernel.Mixed
