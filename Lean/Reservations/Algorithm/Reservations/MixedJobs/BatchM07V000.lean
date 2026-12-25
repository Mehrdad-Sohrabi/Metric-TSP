import Reservations.MixVerify07
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M07V000
import Reservations.NumericMix.M07V008
import Reservations.NumericMix.M07V016
import Reservations.NumericMix.M07V024
import Reservations.NumericMix.M07V032
import Reservations.NumericMix.M07V040
import Reservations.NumericMix.M07V048
import Reservations.NumericMix.M07V056
import Reservations.NumericMix.M07V064
import Reservations.NumericMix.M07V104
import Reservations.NumericMix.M07V112
import Reservations.NumericMix.M07V120
import Reservations.NumericMix.M07V128
import Reservations.NumericMix.M07V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean07_000 : tested data07 dataPacked07 false 0 = true :=
  numericM000 Numeric.ok_07_000_a4 Numeric.ok_07_000_a3 Numeric.ok_07_000_a2 Numeric.ok_07_000_a1
private theorem mean07_001 : tested data07 dataPacked07 false 1 = true :=
  numericM001 Numeric.ok_07_001_a4 Numeric.ok_07_001_a3 Numeric.ok_07_001_a2 Numeric.ok_07_001_a1
private theorem mean07_002 : tested data07 dataPacked07 false 2 = true :=
  numericM002 Numeric.ok_07_002_a4 Numeric.ok_07_002_a3 Numeric.ok_07_002_a2 Numeric.ok_07_002_a1
private theorem mean07_003 : tested data07 dataPacked07 false 3 = true :=
  numericM003 Numeric.ok_07_003_a4 Numeric.ok_07_003_a3 Numeric.ok_07_003_a2 Numeric.ok_07_003_a1
private theorem mean07_004 : tested data07 dataPacked07 false 4 = true :=
  numericM004 Numeric.ok_07_004_a4 Numeric.ok_07_004_a3 Numeric.ok_07_004_a2 Numeric.ok_07_004_a1
private theorem mean07_005 : tested data07 dataPacked07 false 5 = true :=
  numericM005 Numeric.ok_07_005_a4 Numeric.ok_07_005_a3 Numeric.ok_07_005_a2 Numeric.ok_07_005_a1
private theorem mean07_006 : tested data07 dataPacked07 false 6 = true :=
  numericM006 Numeric.ok_07_006_a4 Numeric.ok_07_006_a3 Numeric.ok_07_006_a2 Numeric.ok_07_006_a1
private theorem mean07_007 : tested data07 dataPacked07 false 7 = true :=
  numericM007 Numeric.ok_07_007_a4 Numeric.ok_07_007_a3 Numeric.ok_07_007_a2 Numeric.ok_07_007_a1

theorem spanM07V000 : Segment data07 dataPacked07 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean07_000)
  (single mean07_001))
  (join 2 1 1
  (single mean07_002)
  (single mean07_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean07_004)
  (single mean07_005))
  (join 6 1 1
  (single mean07_006)
  (single mean07_007))))

private theorem mean07_008 : tested data07 dataPacked07 false 8 = true :=
  numericM008 Numeric.ok_07_008_a4 Numeric.ok_07_008_a3 Numeric.ok_07_008_a2 Numeric.ok_07_008_a1
private theorem mean07_009 : tested data07 dataPacked07 false 9 = true :=
  numericM009 Numeric.ok_07_009_a4 Numeric.ok_07_009_a3 Numeric.ok_07_009_a2 Numeric.ok_07_009_a1
private theorem mean07_010 : tested data07 dataPacked07 false 10 = true :=
  numericM010 Numeric.ok_07_010_a4 Numeric.ok_07_010_a3 Numeric.ok_07_010_a2 Numeric.ok_07_010_a1
private theorem mean07_011 : tested data07 dataPacked07 false 11 = true :=
  numericM011 Numeric.ok_07_011_a4 Numeric.ok_07_011_a3 Numeric.ok_07_011_a2 Numeric.ok_07_011_a1
private theorem mean07_012 : tested data07 dataPacked07 false 12 = true :=
  numericM012 Numeric.ok_07_012_a4 Numeric.ok_07_012_a3 Numeric.ok_07_012_a2 Numeric.ok_07_012_a1
private theorem mean07_013 : tested data07 dataPacked07 false 13 = true :=
  numericM013 Numeric.ok_07_013_a4 Numeric.ok_07_013_a3 Numeric.ok_07_013_a2 Numeric.ok_07_013_a1
private theorem mean07_014 : tested data07 dataPacked07 false 14 = true :=
  numericM014 Numeric.ok_07_014_a4 Numeric.ok_07_014_a3 Numeric.ok_07_014_a2 Numeric.ok_07_014_a1
private theorem mean07_015 : tested data07 dataPacked07 false 15 = true :=
  numericM015 Numeric.ok_07_015_a4 Numeric.ok_07_015_a3 Numeric.ok_07_015_a2 Numeric.ok_07_015_a1

theorem spanM07V008 : Segment data07 dataPacked07 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean07_008)
  (single mean07_009))
  (join 10 1 1
  (single mean07_010)
  (single mean07_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean07_012)
  (single mean07_013))
  (join 14 1 1
  (single mean07_014)
  (single mean07_015))))

private theorem mean07_016 : tested data07 dataPacked07 false 16 = true :=
  numericM016 Numeric.ok_07_016_a4 Numeric.ok_07_016_a3 Numeric.ok_07_016_a2 Numeric.ok_07_016_a1
private theorem mean07_017 : tested data07 dataPacked07 false 17 = true :=
  numericM017 Numeric.ok_07_017_a4 Numeric.ok_07_017_a3 Numeric.ok_07_017_a2 Numeric.ok_07_017_a1
private theorem mean07_018 : tested data07 dataPacked07 false 18 = true :=
  numericM018 Numeric.ok_07_018_a4 Numeric.ok_07_018_a3 Numeric.ok_07_018_a2 Numeric.ok_07_018_a1
private theorem mean07_019 : tested data07 dataPacked07 false 19 = true :=
  numericM019 Numeric.ok_07_019_a4 Numeric.ok_07_019_a3 Numeric.ok_07_019_a2 Numeric.ok_07_019_a1
private theorem mean07_020 : tested data07 dataPacked07 false 20 = true :=
  numericM020 Numeric.ok_07_020_a4 Numeric.ok_07_020_a3 Numeric.ok_07_020_a2 Numeric.ok_07_020_a1
private theorem mean07_021 : tested data07 dataPacked07 false 21 = true :=
  numericM021 Numeric.ok_07_021_a4 Numeric.ok_07_021_a3 Numeric.ok_07_021_a2 Numeric.ok_07_021_a1
private theorem mean07_022 : tested data07 dataPacked07 false 22 = true :=
  numericM022 Numeric.ok_07_022_a4 Numeric.ok_07_022_a3 Numeric.ok_07_022_a2 Numeric.ok_07_022_a1
private theorem mean07_023 : tested data07 dataPacked07 false 23 = true :=
  numericM023 Numeric.ok_07_023_a4 Numeric.ok_07_023_a3 Numeric.ok_07_023_a2 Numeric.ok_07_023_a1

theorem spanM07V016 : Segment data07 dataPacked07 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean07_016)
  (single mean07_017))
  (join 18 1 1
  (single mean07_018)
  (single mean07_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean07_020)
  (single mean07_021))
  (join 22 1 1
  (single mean07_022)
  (single mean07_023))))

private theorem mean07_024 : tested data07 dataPacked07 false 24 = true :=
  numericM024 Numeric.ok_07_024_a4 Numeric.ok_07_024_a3 Numeric.ok_07_024_a2 Numeric.ok_07_024_a1
private theorem mean07_025 : tested data07 dataPacked07 false 25 = true :=
  numericM025 Numeric.ok_07_025_a4 Numeric.ok_07_025_a3 Numeric.ok_07_025_a2 Numeric.ok_07_025_a1
private theorem mean07_026 : tested data07 dataPacked07 false 26 = true :=
  numericM026 Numeric.ok_07_026_a4 Numeric.ok_07_026_a3 Numeric.ok_07_026_a2 Numeric.ok_07_026_a1
private theorem mean07_027 : tested data07 dataPacked07 false 27 = true :=
  numericM027 Numeric.ok_07_027_a4 Numeric.ok_07_027_a3 Numeric.ok_07_027_a2 Numeric.ok_07_027_a1
private theorem mean07_028 : tested data07 dataPacked07 false 28 = true :=
  numericM028 Numeric.ok_07_028_a4 Numeric.ok_07_028_a3 Numeric.ok_07_028_a2 Numeric.ok_07_028_a1
private theorem mean07_029 : tested data07 dataPacked07 false 29 = true :=
  numericM029 Numeric.ok_07_029_a4 Numeric.ok_07_029_a3 Numeric.ok_07_029_a2 Numeric.ok_07_029_a1
private theorem mean07_030 : tested data07 dataPacked07 false 30 = true :=
  numericM030 Numeric.ok_07_030_a4 Numeric.ok_07_030_a3 Numeric.ok_07_030_a2 Numeric.ok_07_030_a1
private theorem mean07_031 : tested data07 dataPacked07 false 31 = true :=
  numericM031 Numeric.ok_07_031_a4 Numeric.ok_07_031_a3 Numeric.ok_07_031_a2 Numeric.ok_07_031_a1

theorem spanM07V024 : Segment data07 dataPacked07 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean07_024)
  (single mean07_025))
  (join 26 1 1
  (single mean07_026)
  (single mean07_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean07_028)
  (single mean07_029))
  (join 30 1 1
  (single mean07_030)
  (single mean07_031))))

private theorem mean07_032 : tested data07 dataPacked07 false 32 = true :=
  numericM032 Numeric.ok_07_032_a4 Numeric.ok_07_032_a3 Numeric.ok_07_032_a2 Numeric.ok_07_032_a1
private theorem mean07_033 : tested data07 dataPacked07 false 33 = true :=
  numericM033 Numeric.ok_07_033_a4 Numeric.ok_07_033_a3 Numeric.ok_07_033_a2 Numeric.ok_07_033_a1
private theorem mean07_034 : tested data07 dataPacked07 false 34 = true :=
  numericM034 Numeric.ok_07_034_a4 Numeric.ok_07_034_a3 Numeric.ok_07_034_a2 Numeric.ok_07_034_a1
private theorem mean07_035 : tested data07 dataPacked07 false 35 = true :=
  numericM035 Numeric.ok_07_035_a4 Numeric.ok_07_035_a3 Numeric.ok_07_035_a2 Numeric.ok_07_035_a1
private theorem mean07_036 : tested data07 dataPacked07 false 36 = true :=
  numericM036 Numeric.ok_07_036_a4 Numeric.ok_07_036_a3 Numeric.ok_07_036_a2 Numeric.ok_07_036_a1
private theorem mean07_037 : tested data07 dataPacked07 false 37 = true :=
  numericM037 Numeric.ok_07_037_a4 Numeric.ok_07_037_a3 Numeric.ok_07_037_a2 Numeric.ok_07_037_a1
private theorem mean07_038 : tested data07 dataPacked07 false 38 = true :=
  numericM038 Numeric.ok_07_038_a4 Numeric.ok_07_038_a3 Numeric.ok_07_038_a2 Numeric.ok_07_038_a1
private theorem mean07_039 : tested data07 dataPacked07 false 39 = true :=
  numericM039 Numeric.ok_07_039_a4 Numeric.ok_07_039_a3 Numeric.ok_07_039_a2 Numeric.ok_07_039_a1

theorem spanM07V032 : Segment data07 dataPacked07 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean07_032)
  (single mean07_033))
  (join 34 1 1
  (single mean07_034)
  (single mean07_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean07_036)
  (single mean07_037))
  (join 38 1 1
  (single mean07_038)
  (single mean07_039))))

private theorem mean07_040 : tested data07 dataPacked07 false 40 = true :=
  numericM040 Numeric.ok_07_040_a4 Numeric.ok_07_040_a3 Numeric.ok_07_040_a2 Numeric.ok_07_040_a1
private theorem mean07_041 : tested data07 dataPacked07 false 41 = true :=
  numericM041 Numeric.ok_07_041_a4 Numeric.ok_07_041_a3 Numeric.ok_07_041_a2 Numeric.ok_07_041_a1
private theorem mean07_042 : tested data07 dataPacked07 false 42 = true :=
  numericM042 Numeric.ok_07_042_a4 Numeric.ok_07_042_a3 Numeric.ok_07_042_a2 Numeric.ok_07_042_a1
private theorem mean07_043 : tested data07 dataPacked07 false 43 = true :=
  numericM043 Numeric.ok_07_043_a4 Numeric.ok_07_043_a3 Numeric.ok_07_043_a2 Numeric.ok_07_043_a1
private theorem mean07_044 : tested data07 dataPacked07 false 44 = true :=
  numericM044 Numeric.ok_07_044_a4 Numeric.ok_07_044_a3 Numeric.ok_07_044_a2 Numeric.ok_07_044_a1
private theorem mean07_045 : tested data07 dataPacked07 false 45 = true :=
  numericM045 Numeric.ok_07_045_a4 Numeric.ok_07_045_a3 Numeric.ok_07_045_a2 Numeric.ok_07_045_a1
private theorem mean07_046 : tested data07 dataPacked07 false 46 = true :=
  numericM046 Numeric.ok_07_046_a4 Numeric.ok_07_046_a3 Numeric.ok_07_046_a2 Numeric.ok_07_046_a1
private theorem mean07_047 : tested data07 dataPacked07 false 47 = true :=
  numericM047 Numeric.ok_07_047_a4 Numeric.ok_07_047_a3 Numeric.ok_07_047_a2 Numeric.ok_07_047_a1

theorem spanM07V040 : Segment data07 dataPacked07 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean07_040)
  (single mean07_041))
  (join 42 1 1
  (single mean07_042)
  (single mean07_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean07_044)
  (single mean07_045))
  (join 46 1 1
  (single mean07_046)
  (single mean07_047))))

private theorem mean07_048 : tested data07 dataPacked07 false 48 = true :=
  numericM048 Numeric.ok_07_048_a4 Numeric.ok_07_048_a3 Numeric.ok_07_048_a2 Numeric.ok_07_048_a1
private theorem mean07_049 : tested data07 dataPacked07 false 49 = true :=
  numericM049 Numeric.ok_07_049_a4 Numeric.ok_07_049_a3 Numeric.ok_07_049_a2 Numeric.ok_07_049_a1
private theorem mean07_050 : tested data07 dataPacked07 false 50 = true :=
  numericM050 Numeric.ok_07_050_a4 Numeric.ok_07_050_a3 Numeric.ok_07_050_a2 Numeric.ok_07_050_a1
private theorem mean07_051 : tested data07 dataPacked07 false 51 = true :=
  numericM051 Numeric.ok_07_051_a4 Numeric.ok_07_051_a3 Numeric.ok_07_051_a2 Numeric.ok_07_051_a1
private theorem mean07_052 : tested data07 dataPacked07 false 52 = true :=
  numericM052 Numeric.ok_07_052_a4 Numeric.ok_07_052_a3 Numeric.ok_07_052_a2 Numeric.ok_07_052_a1
private theorem mean07_053 : tested data07 dataPacked07 false 53 = true :=
  numericM053 Numeric.ok_07_053_a4 Numeric.ok_07_053_a3 Numeric.ok_07_053_a2 Numeric.ok_07_053_a1
private theorem mean07_054 : tested data07 dataPacked07 false 54 = true :=
  numericM054 Numeric.ok_07_054_a4 Numeric.ok_07_054_a3 Numeric.ok_07_054_a2 Numeric.ok_07_054_a1
private theorem mean07_055 : tested data07 dataPacked07 false 55 = true :=
  numericM055 Numeric.ok_07_055_a4 Numeric.ok_07_055_a3 Numeric.ok_07_055_a2 Numeric.ok_07_055_a1

theorem spanM07V048 : Segment data07 dataPacked07 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean07_048)
  (single mean07_049))
  (join 50 1 1
  (single mean07_050)
  (single mean07_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean07_052)
  (single mean07_053))
  (join 54 1 1
  (single mean07_054)
  (single mean07_055))))

private theorem mean07_056 : tested data07 dataPacked07 false 56 = true :=
  numericM056 Numeric.ok_07_056_a4 Numeric.ok_07_056_a3 Numeric.ok_07_056_a2 Numeric.ok_07_056_a1
private theorem mean07_057 : tested data07 dataPacked07 false 57 = true :=
  numericM057 Numeric.ok_07_057_a4 Numeric.ok_07_057_a3 Numeric.ok_07_057_a2 Numeric.ok_07_057_a1
private theorem mean07_058 : tested data07 dataPacked07 false 58 = true :=
  numericM058 Numeric.ok_07_058_a4 Numeric.ok_07_058_a3 Numeric.ok_07_058_a2 Numeric.ok_07_058_a1
private theorem mean07_059 : tested data07 dataPacked07 false 59 = true :=
  numericM059 Numeric.ok_07_059_a4 Numeric.ok_07_059_a3 Numeric.ok_07_059_a2 Numeric.ok_07_059_a1
private theorem mean07_060 : tested data07 dataPacked07 false 60 = true :=
  numericM060 Numeric.ok_07_060_a4 Numeric.ok_07_060_a3 Numeric.ok_07_060_a2 Numeric.ok_07_060_a1
private theorem mean07_061 : tested data07 dataPacked07 false 61 = true :=
  numericM061 Numeric.ok_07_061_a4 Numeric.ok_07_061_a3 Numeric.ok_07_061_a2 Numeric.ok_07_061_a1
private theorem mean07_062 : tested data07 dataPacked07 false 62 = true :=
  numericM062 Numeric.ok_07_062_a4 Numeric.ok_07_062_a3 Numeric.ok_07_062_a2 Numeric.ok_07_062_a1
private theorem mean07_063 : tested data07 dataPacked07 false 63 = true :=
  numericM063 Numeric.ok_07_063_a4 Numeric.ok_07_063_a3 Numeric.ok_07_063_a2 Numeric.ok_07_063_a1

theorem spanM07V056 : Segment data07 dataPacked07 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean07_056)
  (single mean07_057))
  (join 58 1 1
  (single mean07_058)
  (single mean07_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean07_060)
  (single mean07_061))
  (join 62 1 1
  (single mean07_062)
  (single mean07_063))))

private theorem mean07_064 : tested data07 dataPacked07 false 64 = true :=
  numericM064 Numeric.ok_07_064_a4 Numeric.ok_07_064_a3 Numeric.ok_07_064_a2 Numeric.ok_07_064_a1
private theorem mean07_065 : tested data07 dataPacked07 false 65 = true :=
  numericM065 Numeric.ok_07_065_a4 Numeric.ok_07_065_a3 Numeric.ok_07_065_a2 Numeric.ok_07_065_a1
private theorem mean07_066 : tested data07 dataPacked07 false 66 = true :=
  numericM066 Numeric.ok_07_066_a4 Numeric.ok_07_066_a3 Numeric.ok_07_066_a2 Numeric.ok_07_066_a1
private theorem mean07_067 : tested data07 dataPacked07 false 67 = true :=
  numericM067 Numeric.ok_07_067_a4 Numeric.ok_07_067_a3 Numeric.ok_07_067_a2 Numeric.ok_07_067_a1
private theorem mean07_068 : tested data07 dataPacked07 false 68 = true :=
  numericM068 Numeric.ok_07_068_a4 Numeric.ok_07_068_a3 Numeric.ok_07_068_a2 Numeric.ok_07_068_a1
private theorem mean07_069 : tested data07 dataPacked07 false 69 = true :=
  numericM069 Numeric.ok_07_069_a4 Numeric.ok_07_069_a3 Numeric.ok_07_069_a2 Numeric.ok_07_069_a1
private theorem mean07_070 : tested data07 dataPacked07 false 70 = true :=
  numericM070 Numeric.ok_07_070_a4 Numeric.ok_07_070_a3 Numeric.ok_07_070_a2 Numeric.ok_07_070_a1
private theorem mean07_071 : tested data07 dataPacked07 false 71 = true :=
  numericM071 Numeric.ok_07_071_a4 Numeric.ok_07_071_a3 Numeric.ok_07_071_a2 Numeric.ok_07_071_a1

theorem spanM07V064 : Segment data07 dataPacked07 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean07_064)
  (single mean07_065))
  (join 66 1 1
  (single mean07_066)
  (single mean07_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean07_068)
  (single mean07_069))
  (join 70 1 1
  (single mean07_070)
  (single mean07_071))))

private theorem mean07_104 : tested data07 dataPacked07 false 104 = true :=
  numericM104 Numeric.ok_07_104_a4 Numeric.ok_07_104_a3 Numeric.ok_07_104_a2 Numeric.ok_07_104_b4 Numeric.ok_07_104_b3 Numeric.ok_07_104_b2
private theorem mean07_105 : tested data07 dataPacked07 false 105 = true :=
  numericM105 Numeric.ok_07_105_a4 Numeric.ok_07_105_a3 Numeric.ok_07_105_a2 Numeric.ok_07_105_b4 Numeric.ok_07_105_b3 Numeric.ok_07_105_b2
private theorem mean07_106 : tested data07 dataPacked07 false 106 = true :=
  numericM106 Numeric.ok_07_106_a4 Numeric.ok_07_106_a3 Numeric.ok_07_106_a2 Numeric.ok_07_106_b4 Numeric.ok_07_106_b3 Numeric.ok_07_106_b2
private theorem mean07_107 : tested data07 dataPacked07 false 107 = true :=
  numericM107 Numeric.ok_07_107_a4 Numeric.ok_07_107_a3 Numeric.ok_07_107_a2 Numeric.ok_07_107_b4 Numeric.ok_07_107_b3 Numeric.ok_07_107_b2
private theorem mean07_108 : tested data07 dataPacked07 false 108 = true :=
  numericM108 Numeric.ok_07_108_a4 Numeric.ok_07_108_a3 Numeric.ok_07_108_a2 Numeric.ok_07_108_b4 Numeric.ok_07_108_b3 Numeric.ok_07_108_b2
private theorem mean07_109 : tested data07 dataPacked07 false 109 = true :=
  numericM109 Numeric.ok_07_109_a4 Numeric.ok_07_109_a3 Numeric.ok_07_109_a2 Numeric.ok_07_109_b4 Numeric.ok_07_109_b3 Numeric.ok_07_109_b2
private theorem mean07_110 : tested data07 dataPacked07 false 110 = true :=
  numericM110 Numeric.ok_07_110_a4 Numeric.ok_07_110_a3 Numeric.ok_07_110_a2 Numeric.ok_07_110_b4 Numeric.ok_07_110_b3 Numeric.ok_07_110_b2
private theorem mean07_111 : tested data07 dataPacked07 false 111 = true :=
  numericM111 Numeric.ok_07_111_a4 Numeric.ok_07_111_a3 Numeric.ok_07_111_a2 Numeric.ok_07_111_b4 Numeric.ok_07_111_b3 Numeric.ok_07_111_b2

theorem spanM07V104 : Segment data07 dataPacked07 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean07_104)
  (single mean07_105))
  (join 106 1 1
  (single mean07_106)
  (single mean07_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean07_108)
  (single mean07_109))
  (join 110 1 1
  (single mean07_110)
  (single mean07_111))))

private theorem mean07_112 : tested data07 dataPacked07 false 112 = true :=
  numericM112 Numeric.ok_07_112_a4 Numeric.ok_07_112_a3 Numeric.ok_07_112_a2 Numeric.ok_07_112_b4 Numeric.ok_07_112_b3 Numeric.ok_07_112_b2
private theorem mean07_113 : tested data07 dataPacked07 false 113 = true :=
  numericM113 Numeric.ok_07_113_a4 Numeric.ok_07_113_a3 Numeric.ok_07_113_a2 Numeric.ok_07_113_b4 Numeric.ok_07_113_b3 Numeric.ok_07_113_b2
private theorem mean07_114 : tested data07 dataPacked07 false 114 = true :=
  numericM114 Numeric.ok_07_114_a4 Numeric.ok_07_114_a3 Numeric.ok_07_114_a2 Numeric.ok_07_114_b4 Numeric.ok_07_114_b3 Numeric.ok_07_114_b2
private theorem mean07_115 : tested data07 dataPacked07 false 115 = true :=
  numericM115 Numeric.ok_07_115_a4 Numeric.ok_07_115_a3 Numeric.ok_07_115_a2 Numeric.ok_07_115_b4 Numeric.ok_07_115_b3 Numeric.ok_07_115_b2
private theorem mean07_116 : tested data07 dataPacked07 false 116 = true :=
  numericM116 Numeric.ok_07_116_a4 Numeric.ok_07_116_a3 Numeric.ok_07_116_a2 Numeric.ok_07_116_b4 Numeric.ok_07_116_b3 Numeric.ok_07_116_b2
private theorem mean07_117 : tested data07 dataPacked07 false 117 = true :=
  numericM117 Numeric.ok_07_117_a4 Numeric.ok_07_117_a3 Numeric.ok_07_117_a2 Numeric.ok_07_117_b4 Numeric.ok_07_117_b3 Numeric.ok_07_117_b2
private theorem mean07_118 : tested data07 dataPacked07 false 118 = true :=
  numericM118 Numeric.ok_07_118_a4 Numeric.ok_07_118_a3 Numeric.ok_07_118_a2 Numeric.ok_07_118_b4 Numeric.ok_07_118_b3 Numeric.ok_07_118_b2
private theorem mean07_119 : tested data07 dataPacked07 false 119 = true :=
  numericM119 Numeric.ok_07_119_a4 Numeric.ok_07_119_a3 Numeric.ok_07_119_a2 Numeric.ok_07_119_b4 Numeric.ok_07_119_b3 Numeric.ok_07_119_b2

theorem spanM07V112 : Segment data07 dataPacked07 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean07_112)
  (single mean07_113))
  (join 114 1 1
  (single mean07_114)
  (single mean07_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean07_116)
  (single mean07_117))
  (join 118 1 1
  (single mean07_118)
  (single mean07_119))))

private theorem mean07_120 : tested data07 dataPacked07 false 120 = true :=
  numericM120 Numeric.ok_07_120_a4 Numeric.ok_07_120_a3 Numeric.ok_07_120_a2 Numeric.ok_07_120_b4 Numeric.ok_07_120_b3 Numeric.ok_07_120_b2
private theorem mean07_121 : tested data07 dataPacked07 false 121 = true :=
  numericM121 Numeric.ok_07_121_a4 Numeric.ok_07_121_a3 Numeric.ok_07_121_a2 Numeric.ok_07_121_b4 Numeric.ok_07_121_b3 Numeric.ok_07_121_b2
private theorem mean07_122 : tested data07 dataPacked07 false 122 = true :=
  numericM122 Numeric.ok_07_122_a4 Numeric.ok_07_122_a3 Numeric.ok_07_122_a2 Numeric.ok_07_122_b4 Numeric.ok_07_122_b3 Numeric.ok_07_122_b2
private theorem mean07_123 : tested data07 dataPacked07 false 123 = true :=
  numericM123 Numeric.ok_07_123_a4 Numeric.ok_07_123_a3 Numeric.ok_07_123_a2 Numeric.ok_07_123_b4 Numeric.ok_07_123_b3 Numeric.ok_07_123_b2
private theorem mean07_124 : tested data07 dataPacked07 false 124 = true :=
  numericM124 Numeric.ok_07_124_a4 Numeric.ok_07_124_a3 Numeric.ok_07_124_a2 Numeric.ok_07_124_b4 Numeric.ok_07_124_b3 Numeric.ok_07_124_b2
private theorem mean07_125 : tested data07 dataPacked07 false 125 = true :=
  numericM125 Numeric.ok_07_125_a4 Numeric.ok_07_125_a3 Numeric.ok_07_125_a2 Numeric.ok_07_125_b4 Numeric.ok_07_125_b3 Numeric.ok_07_125_b2
private theorem mean07_126 : tested data07 dataPacked07 false 126 = true :=
  numericM126 Numeric.ok_07_126_a4 Numeric.ok_07_126_a3 Numeric.ok_07_126_a2 Numeric.ok_07_126_b4 Numeric.ok_07_126_b3 Numeric.ok_07_126_b2
private theorem mean07_127 : tested data07 dataPacked07 false 127 = true :=
  numericM127 Numeric.ok_07_127_a4 Numeric.ok_07_127_a3 Numeric.ok_07_127_a2 Numeric.ok_07_127_b4 Numeric.ok_07_127_b3 Numeric.ok_07_127_b2

theorem spanM07V120 : Segment data07 dataPacked07 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean07_120)
  (single mean07_121))
  (join 122 1 1
  (single mean07_122)
  (single mean07_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean07_124)
  (single mean07_125))
  (join 126 1 1
  (single mean07_126)
  (single mean07_127))))

private theorem mean07_128 : tested data07 dataPacked07 false 128 = true :=
  numericM128 Numeric.ok_07_128_a4 Numeric.ok_07_128_a3 Numeric.ok_07_128_a2 Numeric.ok_07_128_b4 Numeric.ok_07_128_b3 Numeric.ok_07_128_b2
private theorem mean07_129 : tested data07 dataPacked07 false 129 = true :=
  numericM129 Numeric.ok_07_129_a4 Numeric.ok_07_129_a3 Numeric.ok_07_129_a2 Numeric.ok_07_129_b4 Numeric.ok_07_129_b3 Numeric.ok_07_129_b2
private theorem mean07_130 : tested data07 dataPacked07 false 130 = true :=
  numericM130 Numeric.ok_07_130_a4 Numeric.ok_07_130_a3 Numeric.ok_07_130_a2 Numeric.ok_07_130_b4 Numeric.ok_07_130_b3 Numeric.ok_07_130_b2
private theorem mean07_131 : tested data07 dataPacked07 false 131 = true :=
  numericM131 Numeric.ok_07_131_a4 Numeric.ok_07_131_a3 Numeric.ok_07_131_a2 Numeric.ok_07_131_b4 Numeric.ok_07_131_b3 Numeric.ok_07_131_b2
private theorem mean07_132 : tested data07 dataPacked07 false 132 = true :=
  numericM132 Numeric.ok_07_132_a4 Numeric.ok_07_132_a3 Numeric.ok_07_132_a2 Numeric.ok_07_132_b4 Numeric.ok_07_132_b3 Numeric.ok_07_132_b2
private theorem mean07_133 : tested data07 dataPacked07 false 133 = true :=
  numericM133 Numeric.ok_07_133_a4 Numeric.ok_07_133_a3 Numeric.ok_07_133_a2 Numeric.ok_07_133_b4 Numeric.ok_07_133_b3 Numeric.ok_07_133_b2
private theorem mean07_134 : tested data07 dataPacked07 false 134 = true :=
  numericM134 Numeric.ok_07_134_a4 Numeric.ok_07_134_a3 Numeric.ok_07_134_a2 Numeric.ok_07_134_b4 Numeric.ok_07_134_b3 Numeric.ok_07_134_b2
private theorem mean07_135 : tested data07 dataPacked07 false 135 = true :=
  numericM135 Numeric.ok_07_135_a4 Numeric.ok_07_135_a3 Numeric.ok_07_135_a2 Numeric.ok_07_135_b4 Numeric.ok_07_135_b3 Numeric.ok_07_135_b2

theorem spanM07V128 : Segment data07 dataPacked07 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean07_128)
  (single mean07_129))
  (join 130 1 1
  (single mean07_130)
  (single mean07_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean07_132)
  (single mean07_133))
  (join 134 1 1
  (single mean07_134)
  (single mean07_135))))

private theorem mean07_136 : tested data07 dataPacked07 false 136 = true :=
  numericM136 Numeric.ok_07_136_a4 Numeric.ok_07_136_a3 Numeric.ok_07_136_a2 Numeric.ok_07_136_b4 Numeric.ok_07_136_b3 Numeric.ok_07_136_b2
private theorem mean07_137 : tested data07 dataPacked07 false 137 = true :=
  numericM137 Numeric.ok_07_137_a4 Numeric.ok_07_137_a3 Numeric.ok_07_137_a2 Numeric.ok_07_137_b4 Numeric.ok_07_137_b3 Numeric.ok_07_137_b2
private theorem mean07_138 : tested data07 dataPacked07 false 138 = true :=
  numericM138 Numeric.ok_07_138_a4 Numeric.ok_07_138_a3 Numeric.ok_07_138_a2 Numeric.ok_07_138_b4 Numeric.ok_07_138_b3 Numeric.ok_07_138_b2
private theorem mean07_139 : tested data07 dataPacked07 false 139 = true :=
  numericM139 Numeric.ok_07_139_a4 Numeric.ok_07_139_a3 Numeric.ok_07_139_a2 Numeric.ok_07_139_b4 Numeric.ok_07_139_b3 Numeric.ok_07_139_b2
private theorem mean07_140 : tested data07 dataPacked07 false 140 = true :=
  numericM140 Numeric.ok_07_140_a4 Numeric.ok_07_140_a3 Numeric.ok_07_140_a2 Numeric.ok_07_140_b4 Numeric.ok_07_140_b3 Numeric.ok_07_140_b2

theorem spanM07V136 : Segment data07 dataPacked07 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean07_136)
  (single mean07_137))
  (join 138 1 2
  (single mean07_138)
  (join 139 1 1
  (single mean07_139)
  (single mean07_140))))


end Reservations.Exterior.CertKernel.Mixed
