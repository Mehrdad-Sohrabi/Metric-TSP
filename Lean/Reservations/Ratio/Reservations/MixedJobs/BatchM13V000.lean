import Reservations.MixVerify13
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M13V000
import Reservations.NumericMix.M13V008
import Reservations.NumericMix.M13V016
import Reservations.NumericMix.M13V024
import Reservations.NumericMix.M13V032
import Reservations.NumericMix.M13V040
import Reservations.NumericMix.M13V064
import Reservations.NumericMix.M13V088
import Reservations.NumericMix.M13V096
import Reservations.NumericMix.M13V112
import Reservations.NumericMix.M13V120
import Reservations.NumericMix.M13V128
import Reservations.NumericMix.M13V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean13_000 : tested data13 dataPacked13 false 0 = true :=
  numericM000 Numeric.ok_13_000_a4 Numeric.ok_13_000_a3 Numeric.ok_13_000_a2 Numeric.ok_13_000_a1
private theorem mean13_001 : tested data13 dataPacked13 false 1 = true :=
  numericM001 Numeric.ok_13_001_a4 Numeric.ok_13_001_a3 Numeric.ok_13_001_a2 Numeric.ok_13_001_a1
private theorem mean13_002 : tested data13 dataPacked13 false 2 = true :=
  numericM002 Numeric.ok_13_002_a4 Numeric.ok_13_002_a3 Numeric.ok_13_002_a2 Numeric.ok_13_002_a1
private theorem mean13_003 : tested data13 dataPacked13 false 3 = true :=
  numericM003 Numeric.ok_13_003_a4 Numeric.ok_13_003_a3 Numeric.ok_13_003_a2 Numeric.ok_13_003_a1
private theorem mean13_004 : tested data13 dataPacked13 false 4 = true :=
  numericM004 Numeric.ok_13_004_a4 Numeric.ok_13_004_a3 Numeric.ok_13_004_a2 Numeric.ok_13_004_a1
private theorem mean13_005 : tested data13 dataPacked13 false 5 = true :=
  numericM005 Numeric.ok_13_005_a4 Numeric.ok_13_005_a3 Numeric.ok_13_005_a2 Numeric.ok_13_005_a1
private theorem mean13_006 : tested data13 dataPacked13 false 6 = true :=
  numericM006 Numeric.ok_13_006_a4 Numeric.ok_13_006_a3 Numeric.ok_13_006_a2 Numeric.ok_13_006_a1
private theorem mean13_007 : tested data13 dataPacked13 false 7 = true :=
  numericM007 Numeric.ok_13_007_a4 Numeric.ok_13_007_a3 Numeric.ok_13_007_a2 Numeric.ok_13_007_a1

theorem spanM13V000 : Segment data13 dataPacked13 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean13_000)
  (single mean13_001))
  (join 2 1 1
  (single mean13_002)
  (single mean13_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean13_004)
  (single mean13_005))
  (join 6 1 1
  (single mean13_006)
  (single mean13_007))))

private theorem mean13_008 : tested data13 dataPacked13 false 8 = true :=
  numericM008 Numeric.ok_13_008_a4 Numeric.ok_13_008_a3 Numeric.ok_13_008_a2 Numeric.ok_13_008_a1
private theorem mean13_009 : tested data13 dataPacked13 false 9 = true :=
  numericM009 Numeric.ok_13_009_a4 Numeric.ok_13_009_a3 Numeric.ok_13_009_a2 Numeric.ok_13_009_a1
private theorem mean13_010 : tested data13 dataPacked13 false 10 = true :=
  numericM010 Numeric.ok_13_010_a4 Numeric.ok_13_010_a3 Numeric.ok_13_010_a2 Numeric.ok_13_010_a1
private theorem mean13_011 : tested data13 dataPacked13 false 11 = true :=
  numericM011 Numeric.ok_13_011_a4 Numeric.ok_13_011_a3 Numeric.ok_13_011_a2 Numeric.ok_13_011_a1
private theorem mean13_012 : tested data13 dataPacked13 false 12 = true :=
  numericM012 Numeric.ok_13_012_a4 Numeric.ok_13_012_a3 Numeric.ok_13_012_a2 Numeric.ok_13_012_a1
private theorem mean13_013 : tested data13 dataPacked13 false 13 = true :=
  numericM013 Numeric.ok_13_013_a4 Numeric.ok_13_013_a3 Numeric.ok_13_013_a2 Numeric.ok_13_013_a1
private theorem mean13_014 : tested data13 dataPacked13 false 14 = true :=
  numericM014 Numeric.ok_13_014_a4 Numeric.ok_13_014_a3 Numeric.ok_13_014_a2 Numeric.ok_13_014_a1
private theorem mean13_015 : tested data13 dataPacked13 false 15 = true :=
  numericM015 Numeric.ok_13_015_a4 Numeric.ok_13_015_a3 Numeric.ok_13_015_a2 Numeric.ok_13_015_a1

theorem spanM13V008 : Segment data13 dataPacked13 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean13_008)
  (single mean13_009))
  (join 10 1 1
  (single mean13_010)
  (single mean13_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean13_012)
  (single mean13_013))
  (join 14 1 1
  (single mean13_014)
  (single mean13_015))))

private theorem mean13_016 : tested data13 dataPacked13 false 16 = true :=
  numericM016 Numeric.ok_13_016_a4 Numeric.ok_13_016_a3 Numeric.ok_13_016_a2 Numeric.ok_13_016_a1
private theorem mean13_017 : tested data13 dataPacked13 false 17 = true :=
  numericM017 Numeric.ok_13_017_a4 Numeric.ok_13_017_a3 Numeric.ok_13_017_a2 Numeric.ok_13_017_a1
private theorem mean13_018 : tested data13 dataPacked13 false 18 = true :=
  numericM018 Numeric.ok_13_018_a4 Numeric.ok_13_018_a3 Numeric.ok_13_018_a2 Numeric.ok_13_018_a1
private theorem mean13_019 : tested data13 dataPacked13 false 19 = true :=
  numericM019 Numeric.ok_13_019_a4 Numeric.ok_13_019_a3 Numeric.ok_13_019_a2 Numeric.ok_13_019_a1
private theorem mean13_020 : tested data13 dataPacked13 false 20 = true :=
  numericM020 Numeric.ok_13_020_a4 Numeric.ok_13_020_a3 Numeric.ok_13_020_a2 Numeric.ok_13_020_a1
private theorem mean13_021 : tested data13 dataPacked13 false 21 = true :=
  numericM021 Numeric.ok_13_021_a4 Numeric.ok_13_021_a3 Numeric.ok_13_021_a2 Numeric.ok_13_021_a1
private theorem mean13_022 : tested data13 dataPacked13 false 22 = true :=
  numericM022 Numeric.ok_13_022_a4 Numeric.ok_13_022_a3 Numeric.ok_13_022_a2 Numeric.ok_13_022_a1
private theorem mean13_023 : tested data13 dataPacked13 false 23 = true :=
  numericM023 Numeric.ok_13_023_a4 Numeric.ok_13_023_a3 Numeric.ok_13_023_a2 Numeric.ok_13_023_a1

theorem spanM13V016 : Segment data13 dataPacked13 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean13_016)
  (single mean13_017))
  (join 18 1 1
  (single mean13_018)
  (single mean13_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean13_020)
  (single mean13_021))
  (join 22 1 1
  (single mean13_022)
  (single mean13_023))))

private theorem mean13_024 : tested data13 dataPacked13 false 24 = true :=
  numericM024 Numeric.ok_13_024_a4 Numeric.ok_13_024_a3 Numeric.ok_13_024_a2 Numeric.ok_13_024_a1
private theorem mean13_025 : tested data13 dataPacked13 false 25 = true :=
  numericM025 Numeric.ok_13_025_a4 Numeric.ok_13_025_a3 Numeric.ok_13_025_a2 Numeric.ok_13_025_a1
private theorem mean13_026 : tested data13 dataPacked13 false 26 = true :=
  numericM026 Numeric.ok_13_026_a4 Numeric.ok_13_026_a3 Numeric.ok_13_026_a2 Numeric.ok_13_026_a1
private theorem mean13_027 : tested data13 dataPacked13 false 27 = true :=
  numericM027 Numeric.ok_13_027_a4 Numeric.ok_13_027_a3 Numeric.ok_13_027_a2 Numeric.ok_13_027_a1
private theorem mean13_028 : tested data13 dataPacked13 false 28 = true :=
  numericM028 Numeric.ok_13_028_a4 Numeric.ok_13_028_a3 Numeric.ok_13_028_a2 Numeric.ok_13_028_a1
private theorem mean13_029 : tested data13 dataPacked13 false 29 = true :=
  numericM029 Numeric.ok_13_029_a4 Numeric.ok_13_029_a3 Numeric.ok_13_029_a2 Numeric.ok_13_029_a1
private theorem mean13_030 : tested data13 dataPacked13 false 30 = true :=
  numericM030 Numeric.ok_13_030_a4 Numeric.ok_13_030_a3 Numeric.ok_13_030_a2 Numeric.ok_13_030_a1
private theorem mean13_031 : tested data13 dataPacked13 false 31 = true :=
  numericM031 Numeric.ok_13_031_a4 Numeric.ok_13_031_a3 Numeric.ok_13_031_a2 Numeric.ok_13_031_a1

theorem spanM13V024 : Segment data13 dataPacked13 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean13_024)
  (single mean13_025))
  (join 26 1 1
  (single mean13_026)
  (single mean13_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean13_028)
  (single mean13_029))
  (join 30 1 1
  (single mean13_030)
  (single mean13_031))))

private theorem mean13_032 : tested data13 dataPacked13 false 32 = true :=
  numericM032 Numeric.ok_13_032_a4 Numeric.ok_13_032_a3 Numeric.ok_13_032_a2 Numeric.ok_13_032_a1
private theorem mean13_033 : tested data13 dataPacked13 false 33 = true :=
  numericM033 Numeric.ok_13_033_a4 Numeric.ok_13_033_a3 Numeric.ok_13_033_a2 Numeric.ok_13_033_a1
private theorem mean13_034 : tested data13 dataPacked13 false 34 = true :=
  numericM034 Numeric.ok_13_034_a4 Numeric.ok_13_034_a3 Numeric.ok_13_034_a2 Numeric.ok_13_034_a1
private theorem mean13_035 : tested data13 dataPacked13 false 35 = true :=
  numericM035 Numeric.ok_13_035_a4 Numeric.ok_13_035_a3 Numeric.ok_13_035_a2 Numeric.ok_13_035_a1
private theorem mean13_036 : tested data13 dataPacked13 false 36 = true :=
  numericM036 Numeric.ok_13_036_a4 Numeric.ok_13_036_a3 Numeric.ok_13_036_a2 Numeric.ok_13_036_a1
private theorem mean13_037 : tested data13 dataPacked13 false 37 = true :=
  numericM037 Numeric.ok_13_037_a4 Numeric.ok_13_037_a3 Numeric.ok_13_037_a2 Numeric.ok_13_037_a1
private theorem mean13_038 : tested data13 dataPacked13 false 38 = true :=
  numericM038 Numeric.ok_13_038_a4 Numeric.ok_13_038_a3 Numeric.ok_13_038_a2 Numeric.ok_13_038_a1
private theorem mean13_039 : tested data13 dataPacked13 false 39 = true :=
  numericM039 Numeric.ok_13_039_a4 Numeric.ok_13_039_a3 Numeric.ok_13_039_a2 Numeric.ok_13_039_a1

theorem spanM13V032 : Segment data13 dataPacked13 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean13_032)
  (single mean13_033))
  (join 34 1 1
  (single mean13_034)
  (single mean13_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean13_036)
  (single mean13_037))
  (join 38 1 1
  (single mean13_038)
  (single mean13_039))))

private theorem mean13_040 : tested data13 dataPacked13 false 40 = true :=
  numericM040 Numeric.ok_13_040_a4 Numeric.ok_13_040_a3 Numeric.ok_13_040_a2 Numeric.ok_13_040_a1
private theorem mean13_041 : tested data13 dataPacked13 false 41 = true :=
  numericM041 Numeric.ok_13_041_a4 Numeric.ok_13_041_a3 Numeric.ok_13_041_a2 Numeric.ok_13_041_a1
private theorem mean13_042 : tested data13 dataPacked13 false 42 = true :=
  numericM042 Numeric.ok_13_042_a4 Numeric.ok_13_042_a3 Numeric.ok_13_042_a2 Numeric.ok_13_042_a1
private theorem mean13_043 : tested data13 dataPacked13 false 43 = true :=
  numericM043 Numeric.ok_13_043_a4 Numeric.ok_13_043_a3 Numeric.ok_13_043_a2 Numeric.ok_13_043_a1
private theorem mean13_044 : tested data13 dataPacked13 false 44 = true :=
  numericM044 Numeric.ok_13_044_a4 Numeric.ok_13_044_a3 Numeric.ok_13_044_a2 Numeric.ok_13_044_a1
private theorem mean13_045 : tested data13 dataPacked13 false 45 = true :=
  numericM045 Numeric.ok_13_045_a4 Numeric.ok_13_045_a3 Numeric.ok_13_045_a2 Numeric.ok_13_045_a1
private theorem mean13_046 : tested data13 dataPacked13 false 46 = true :=
  numericM046 Numeric.ok_13_046_a4 Numeric.ok_13_046_a3 Numeric.ok_13_046_a2 Numeric.ok_13_046_a1
private theorem mean13_047 : tested data13 dataPacked13 false 47 = true :=
  numericM047 Numeric.ok_13_047_a4 Numeric.ok_13_047_a3 Numeric.ok_13_047_a2 Numeric.ok_13_047_a1

theorem spanM13V040 : Segment data13 dataPacked13 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean13_040)
  (single mean13_041))
  (join 42 1 1
  (single mean13_042)
  (single mean13_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean13_044)
  (single mean13_045))
  (join 46 1 1
  (single mean13_046)
  (single mean13_047))))

private theorem mean13_064 : tested data13 dataPacked13 false 64 = true :=
  numericM064 Numeric.ok_13_064_a4 Numeric.ok_13_064_a3 Numeric.ok_13_064_a2 Numeric.ok_13_064_a1
private theorem mean13_065 : tested data13 dataPacked13 false 65 = true :=
  numericM065 Numeric.ok_13_065_a4 Numeric.ok_13_065_a3 Numeric.ok_13_065_a2 Numeric.ok_13_065_a1
private theorem mean13_066 : tested data13 dataPacked13 false 66 = true :=
  numericM066 Numeric.ok_13_066_a4 Numeric.ok_13_066_a3 Numeric.ok_13_066_a2 Numeric.ok_13_066_a1
private theorem mean13_067 : tested data13 dataPacked13 false 67 = true :=
  numericM067 Numeric.ok_13_067_a4 Numeric.ok_13_067_a3 Numeric.ok_13_067_a2 Numeric.ok_13_067_a1
private theorem mean13_068 : tested data13 dataPacked13 false 68 = true :=
  numericM068 Numeric.ok_13_068_a4 Numeric.ok_13_068_a3 Numeric.ok_13_068_a2 Numeric.ok_13_068_a1
private theorem mean13_069 : tested data13 dataPacked13 false 69 = true :=
  numericM069 Numeric.ok_13_069_a4 Numeric.ok_13_069_a3 Numeric.ok_13_069_a2 Numeric.ok_13_069_a1
private theorem mean13_070 : tested data13 dataPacked13 false 70 = true :=
  numericM070 Numeric.ok_13_070_a4 Numeric.ok_13_070_a3 Numeric.ok_13_070_a2 Numeric.ok_13_070_a1
private theorem mean13_071 : tested data13 dataPacked13 false 71 = true :=
  numericM071 Numeric.ok_13_071_a4 Numeric.ok_13_071_a3 Numeric.ok_13_071_a2 Numeric.ok_13_071_a1

theorem spanM13V064 : Segment data13 dataPacked13 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean13_064)
  (single mean13_065))
  (join 66 1 1
  (single mean13_066)
  (single mean13_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean13_068)
  (single mean13_069))
  (join 70 1 1
  (single mean13_070)
  (single mean13_071))))

private theorem mean13_088 : tested data13 dataPacked13 true 88 = true :=
  numericS088 Numeric.ok_13_088_a4 Numeric.ok_13_088_a5 Numeric.ok_13_088_a3 Numeric.ok_13_088_a2 Numeric.ok_13_088_a1
private theorem mean13_089 : tested data13 dataPacked13 true 89 = true :=
  numericS089 Numeric.ok_13_089_a4 Numeric.ok_13_089_a5 Numeric.ok_13_089_a3 Numeric.ok_13_089_a2 Numeric.ok_13_089_a1
private theorem mean13_090 : tested data13 dataPacked13 true 90 = true :=
  numericS090 Numeric.ok_13_090_a4 Numeric.ok_13_090_a5 Numeric.ok_13_090_a3 Numeric.ok_13_090_a2 Numeric.ok_13_090_a1
private theorem mean13_091 : tested data13 dataPacked13 true 91 = true :=
  numericS091 Numeric.ok_13_091_a4 Numeric.ok_13_091_a5 Numeric.ok_13_091_a3 Numeric.ok_13_091_a2 Numeric.ok_13_091_a1
private theorem mean13_092 : tested data13 dataPacked13 true 92 = true :=
  numericS092 Numeric.ok_13_092_a4 Numeric.ok_13_092_a5 Numeric.ok_13_092_a3 Numeric.ok_13_092_a2 Numeric.ok_13_092_a1
private theorem mean13_093 : tested data13 dataPacked13 true 93 = true :=
  numericS093 Numeric.ok_13_093_a4 Numeric.ok_13_093_a5 Numeric.ok_13_093_a3 Numeric.ok_13_093_a2 Numeric.ok_13_093_a1
private theorem mean13_094 : tested data13 dataPacked13 true 94 = true :=
  numericS094 Numeric.ok_13_094_a4 Numeric.ok_13_094_a5 Numeric.ok_13_094_a3 Numeric.ok_13_094_a2 Numeric.ok_13_094_a1
private theorem mean13_095 : tested data13 dataPacked13 true 95 = true :=
  numericS095 Numeric.ok_13_095_a4 Numeric.ok_13_095_a5 Numeric.ok_13_095_a3 Numeric.ok_13_095_a2 Numeric.ok_13_095_a1

theorem spanM13V088 : Segment data13 dataPacked13 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean13_088)
  (single mean13_089))
  (join 90 1 1
  (single mean13_090)
  (single mean13_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean13_092)
  (single mean13_093))
  (join 94 1 1
  (single mean13_094)
  (single mean13_095))))

private theorem mean13_096 : tested data13 dataPacked13 true 96 = true :=
  numericS096 Numeric.ok_13_096_a4 Numeric.ok_13_096_a5 Numeric.ok_13_096_a3 Numeric.ok_13_096_a2 Numeric.ok_13_096_a1
private theorem mean13_097 : tested data13 dataPacked13 true 97 = true :=
  numericS097 Numeric.ok_13_097_a4 Numeric.ok_13_097_a5 Numeric.ok_13_097_a3 Numeric.ok_13_097_a2 Numeric.ok_13_097_a1
private theorem mean13_098 : tested data13 dataPacked13 true 98 = true :=
  numericS098 Numeric.ok_13_098_a4 Numeric.ok_13_098_a5 Numeric.ok_13_098_a3 Numeric.ok_13_098_a2 Numeric.ok_13_098_a1
private theorem mean13_099 : tested data13 dataPacked13 true 99 = true :=
  numericS099 Numeric.ok_13_099_a4 Numeric.ok_13_099_a5 Numeric.ok_13_099_a3 Numeric.ok_13_099_a2 Numeric.ok_13_099_a1
private theorem mean13_100 : tested data13 dataPacked13 true 100 = true :=
  numericS100 Numeric.ok_13_100_a4 Numeric.ok_13_100_a5 Numeric.ok_13_100_a3 Numeric.ok_13_100_a2 Numeric.ok_13_100_b4 Numeric.ok_13_100_b3 Numeric.ok_13_100_b2
private theorem mean13_101 : tested data13 dataPacked13 true 101 = true :=
  numericS101 Numeric.ok_13_101_a4 Numeric.ok_13_101_a5 Numeric.ok_13_101_a3 Numeric.ok_13_101_a2 Numeric.ok_13_101_b4 Numeric.ok_13_101_b5 Numeric.ok_13_101_b3 Numeric.ok_13_101_b2
private theorem mean13_102 : tested data13 dataPacked13 true 102 = true :=
  numericS102 Numeric.ok_13_102_a4 Numeric.ok_13_102_a5 Numeric.ok_13_102_a3 Numeric.ok_13_102_a2 Numeric.ok_13_102_b4 Numeric.ok_13_102_b5 Numeric.ok_13_102_b3 Numeric.ok_13_102_b2
private theorem mean13_103 : tested data13 dataPacked13 true 103 = true :=
  numericS103 Numeric.ok_13_103_a4 Numeric.ok_13_103_a5 Numeric.ok_13_103_a3 Numeric.ok_13_103_a2 Numeric.ok_13_103_b4 Numeric.ok_13_103_b5 Numeric.ok_13_103_b3 Numeric.ok_13_103_b2

theorem spanM13V096 : Segment data13 dataPacked13 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean13_096)
  (single mean13_097))
  (join 98 1 1
  (single mean13_098)
  (single mean13_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean13_100)
  (single mean13_101))
  (join 102 1 1
  (single mean13_102)
  (single mean13_103))))

private theorem mean13_112 : tested data13 dataPacked13 false 112 = true :=
  numericM112 Numeric.ok_13_112_a4 Numeric.ok_13_112_a3 Numeric.ok_13_112_a2 Numeric.ok_13_112_b4 Numeric.ok_13_112_b3 Numeric.ok_13_112_b2
private theorem mean13_113 : tested data13 dataPacked13 false 113 = true :=
  numericM113 Numeric.ok_13_113_a4 Numeric.ok_13_113_a3 Numeric.ok_13_113_a2 Numeric.ok_13_113_b4 Numeric.ok_13_113_b3 Numeric.ok_13_113_b2
private theorem mean13_114 : tested data13 dataPacked13 false 114 = true :=
  numericM114 Numeric.ok_13_114_a4 Numeric.ok_13_114_a3 Numeric.ok_13_114_a2 Numeric.ok_13_114_b4 Numeric.ok_13_114_b3 Numeric.ok_13_114_b2
private theorem mean13_115 : tested data13 dataPacked13 false 115 = true :=
  numericM115 Numeric.ok_13_115_a4 Numeric.ok_13_115_a3 Numeric.ok_13_115_a2 Numeric.ok_13_115_b4 Numeric.ok_13_115_b3 Numeric.ok_13_115_b2
private theorem mean13_116 : tested data13 dataPacked13 false 116 = true :=
  numericM116 Numeric.ok_13_116_a4 Numeric.ok_13_116_a3 Numeric.ok_13_116_a2 Numeric.ok_13_116_b4 Numeric.ok_13_116_b3 Numeric.ok_13_116_b2
private theorem mean13_117 : tested data13 dataPacked13 false 117 = true :=
  numericM117 Numeric.ok_13_117_a4 Numeric.ok_13_117_a3 Numeric.ok_13_117_a2 Numeric.ok_13_117_b4 Numeric.ok_13_117_b3 Numeric.ok_13_117_b2
private theorem mean13_118 : tested data13 dataPacked13 false 118 = true :=
  numericM118 Numeric.ok_13_118_a4 Numeric.ok_13_118_a3 Numeric.ok_13_118_a2 Numeric.ok_13_118_b4 Numeric.ok_13_118_b3 Numeric.ok_13_118_b2
private theorem mean13_119 : tested data13 dataPacked13 false 119 = true :=
  numericM119 Numeric.ok_13_119_a4 Numeric.ok_13_119_a3 Numeric.ok_13_119_a2 Numeric.ok_13_119_b4 Numeric.ok_13_119_b3 Numeric.ok_13_119_b2

theorem spanM13V112 : Segment data13 dataPacked13 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean13_112)
  (single mean13_113))
  (join 114 1 1
  (single mean13_114)
  (single mean13_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean13_116)
  (single mean13_117))
  (join 118 1 1
  (single mean13_118)
  (single mean13_119))))

private theorem mean13_120 : tested data13 dataPacked13 false 120 = true :=
  numericM120 Numeric.ok_13_120_a4 Numeric.ok_13_120_a3 Numeric.ok_13_120_a2 Numeric.ok_13_120_b4 Numeric.ok_13_120_b3 Numeric.ok_13_120_b2
private theorem mean13_121 : tested data13 dataPacked13 false 121 = true :=
  numericM121 Numeric.ok_13_121_a4 Numeric.ok_13_121_a3 Numeric.ok_13_121_a2 Numeric.ok_13_121_b4 Numeric.ok_13_121_b3 Numeric.ok_13_121_b2
private theorem mean13_122 : tested data13 dataPacked13 false 122 = true :=
  numericM122 Numeric.ok_13_122_a4 Numeric.ok_13_122_a3 Numeric.ok_13_122_a2 Numeric.ok_13_122_b4 Numeric.ok_13_122_b3 Numeric.ok_13_122_b2
private theorem mean13_123 : tested data13 dataPacked13 false 123 = true :=
  numericM123 Numeric.ok_13_123_a4 Numeric.ok_13_123_a3 Numeric.ok_13_123_a2 Numeric.ok_13_123_b4 Numeric.ok_13_123_b3 Numeric.ok_13_123_b2
private theorem mean13_124 : tested data13 dataPacked13 false 124 = true :=
  numericM124 Numeric.ok_13_124_a4 Numeric.ok_13_124_a3 Numeric.ok_13_124_a2 Numeric.ok_13_124_b4 Numeric.ok_13_124_b3 Numeric.ok_13_124_b2
private theorem mean13_125 : tested data13 dataPacked13 false 125 = true :=
  numericM125 Numeric.ok_13_125_a4 Numeric.ok_13_125_a3 Numeric.ok_13_125_a2 Numeric.ok_13_125_b4 Numeric.ok_13_125_b3 Numeric.ok_13_125_b2
private theorem mean13_126 : tested data13 dataPacked13 false 126 = true :=
  numericM126 Numeric.ok_13_126_a4 Numeric.ok_13_126_a3 Numeric.ok_13_126_a2 Numeric.ok_13_126_b4 Numeric.ok_13_126_b3 Numeric.ok_13_126_b2
private theorem mean13_127 : tested data13 dataPacked13 false 127 = true :=
  numericM127 Numeric.ok_13_127_a4 Numeric.ok_13_127_a3 Numeric.ok_13_127_a2 Numeric.ok_13_127_b4 Numeric.ok_13_127_b3 Numeric.ok_13_127_b2

theorem spanM13V120 : Segment data13 dataPacked13 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean13_120)
  (single mean13_121))
  (join 122 1 1
  (single mean13_122)
  (single mean13_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean13_124)
  (single mean13_125))
  (join 126 1 1
  (single mean13_126)
  (single mean13_127))))

private theorem mean13_128 : tested data13 dataPacked13 false 128 = true :=
  numericM128 Numeric.ok_13_128_a4 Numeric.ok_13_128_a3 Numeric.ok_13_128_a2 Numeric.ok_13_128_b4 Numeric.ok_13_128_b3 Numeric.ok_13_128_b2
private theorem mean13_129 : tested data13 dataPacked13 false 129 = true :=
  numericM129 Numeric.ok_13_129_a4 Numeric.ok_13_129_a3 Numeric.ok_13_129_a2 Numeric.ok_13_129_b4 Numeric.ok_13_129_b3 Numeric.ok_13_129_b2
private theorem mean13_130 : tested data13 dataPacked13 false 130 = true :=
  numericM130 Numeric.ok_13_130_a4 Numeric.ok_13_130_a3 Numeric.ok_13_130_a2 Numeric.ok_13_130_b4 Numeric.ok_13_130_b3 Numeric.ok_13_130_b2
private theorem mean13_131 : tested data13 dataPacked13 false 131 = true :=
  numericM131 Numeric.ok_13_131_a4 Numeric.ok_13_131_a3 Numeric.ok_13_131_a2 Numeric.ok_13_131_b4 Numeric.ok_13_131_b3 Numeric.ok_13_131_b2
private theorem mean13_132 : tested data13 dataPacked13 false 132 = true :=
  numericM132 Numeric.ok_13_132_a4 Numeric.ok_13_132_a3 Numeric.ok_13_132_a2 Numeric.ok_13_132_b4 Numeric.ok_13_132_b3 Numeric.ok_13_132_b2
private theorem mean13_133 : tested data13 dataPacked13 false 133 = true :=
  numericM133 Numeric.ok_13_133_a4 Numeric.ok_13_133_a3 Numeric.ok_13_133_a2 Numeric.ok_13_133_b4 Numeric.ok_13_133_b3 Numeric.ok_13_133_b2
private theorem mean13_134 : tested data13 dataPacked13 false 134 = true :=
  numericM134 Numeric.ok_13_134_a4 Numeric.ok_13_134_a3 Numeric.ok_13_134_a2 Numeric.ok_13_134_b4 Numeric.ok_13_134_b3 Numeric.ok_13_134_b2
private theorem mean13_135 : tested data13 dataPacked13 false 135 = true :=
  numericM135 Numeric.ok_13_135_a4 Numeric.ok_13_135_a3 Numeric.ok_13_135_a2 Numeric.ok_13_135_b4 Numeric.ok_13_135_b3 Numeric.ok_13_135_b2

theorem spanM13V128 : Segment data13 dataPacked13 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean13_128)
  (single mean13_129))
  (join 130 1 1
  (single mean13_130)
  (single mean13_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean13_132)
  (single mean13_133))
  (join 134 1 1
  (single mean13_134)
  (single mean13_135))))

private theorem mean13_136 : tested data13 dataPacked13 false 136 = true :=
  numericM136 Numeric.ok_13_136_a4 Numeric.ok_13_136_a3 Numeric.ok_13_136_a2 Numeric.ok_13_136_b4 Numeric.ok_13_136_b3 Numeric.ok_13_136_b2
private theorem mean13_137 : tested data13 dataPacked13 false 137 = true :=
  numericM137 Numeric.ok_13_137_a4 Numeric.ok_13_137_a3 Numeric.ok_13_137_a2 Numeric.ok_13_137_b4 Numeric.ok_13_137_b3 Numeric.ok_13_137_b2
private theorem mean13_138 : tested data13 dataPacked13 false 138 = true :=
  numericM138 Numeric.ok_13_138_a4 Numeric.ok_13_138_a3 Numeric.ok_13_138_a2 Numeric.ok_13_138_b4 Numeric.ok_13_138_b3 Numeric.ok_13_138_b2
private theorem mean13_139 : tested data13 dataPacked13 false 139 = true :=
  numericM139 Numeric.ok_13_139_a4 Numeric.ok_13_139_a3 Numeric.ok_13_139_a2 Numeric.ok_13_139_b4 Numeric.ok_13_139_b3 Numeric.ok_13_139_b2
private theorem mean13_140 : tested data13 dataPacked13 false 140 = true :=
  numericM140 Numeric.ok_13_140_a4 Numeric.ok_13_140_a3 Numeric.ok_13_140_a2 Numeric.ok_13_140_b4 Numeric.ok_13_140_b3 Numeric.ok_13_140_b2

theorem spanM13V136 : Segment data13 dataPacked13 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean13_136)
  (single mean13_137))
  (join 138 1 2
  (single mean13_138)
  (join 139 1 1
  (single mean13_139)
  (single mean13_140))))


end Reservations.Exterior.CertKernel.Mixed
