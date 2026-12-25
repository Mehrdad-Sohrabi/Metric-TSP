import Reservations.MixVerify03
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M03V000
import Reservations.NumericMix.M03V008
import Reservations.NumericMix.M03V016
import Reservations.NumericMix.M03V024
import Reservations.NumericMix.M03V032
import Reservations.NumericMix.M03V040
import Reservations.NumericMix.M03V048
import Reservations.NumericMix.M03V056
import Reservations.NumericMix.M03V064
import Reservations.NumericMix.M03V072
import Reservations.NumericMix.M03V080
import Reservations.NumericMix.M03V088
import Reservations.NumericMix.M03V096
import Reservations.NumericMix.M03V104
import Reservations.NumericMix.M03V112
import Reservations.NumericMix.M03V120
import Reservations.NumericMix.M03V128
import Reservations.NumericMix.M03V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean03_000 : tested data03 dataPacked03 false 0 = true :=
  numericM000 Numeric.ok_03_000_a4 Numeric.ok_03_000_a3 Numeric.ok_03_000_a2 Numeric.ok_03_000_a1
private theorem mean03_001 : tested data03 dataPacked03 false 1 = true :=
  numericM001 Numeric.ok_03_001_a4 Numeric.ok_03_001_a3 Numeric.ok_03_001_a2 Numeric.ok_03_001_a1
private theorem mean03_002 : tested data03 dataPacked03 false 2 = true :=
  numericM002 Numeric.ok_03_002_a4 Numeric.ok_03_002_a3 Numeric.ok_03_002_a2 Numeric.ok_03_002_a1
private theorem mean03_003 : tested data03 dataPacked03 false 3 = true :=
  numericM003 Numeric.ok_03_003_a4 Numeric.ok_03_003_a3 Numeric.ok_03_003_a2 Numeric.ok_03_003_a1
private theorem mean03_004 : tested data03 dataPacked03 false 4 = true :=
  numericM004 Numeric.ok_03_004_a4 Numeric.ok_03_004_a3 Numeric.ok_03_004_a2 Numeric.ok_03_004_a1
private theorem mean03_005 : tested data03 dataPacked03 false 5 = true :=
  numericM005 Numeric.ok_03_005_a4 Numeric.ok_03_005_a3 Numeric.ok_03_005_a2 Numeric.ok_03_005_a1
private theorem mean03_006 : tested data03 dataPacked03 false 6 = true :=
  numericM006 Numeric.ok_03_006_a4 Numeric.ok_03_006_a3 Numeric.ok_03_006_a2 Numeric.ok_03_006_a1
private theorem mean03_007 : tested data03 dataPacked03 false 7 = true :=
  numericM007 Numeric.ok_03_007_a4 Numeric.ok_03_007_a3 Numeric.ok_03_007_a2 Numeric.ok_03_007_a1

theorem spanM03V000 : Segment data03 dataPacked03 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean03_000)
  (single mean03_001))
  (join 2 1 1
  (single mean03_002)
  (single mean03_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean03_004)
  (single mean03_005))
  (join 6 1 1
  (single mean03_006)
  (single mean03_007))))

private theorem mean03_008 : tested data03 dataPacked03 false 8 = true :=
  numericM008 Numeric.ok_03_008_a4 Numeric.ok_03_008_a3 Numeric.ok_03_008_a2 Numeric.ok_03_008_a1
private theorem mean03_009 : tested data03 dataPacked03 false 9 = true :=
  numericM009 Numeric.ok_03_009_a4 Numeric.ok_03_009_a3 Numeric.ok_03_009_a2 Numeric.ok_03_009_a1
private theorem mean03_010 : tested data03 dataPacked03 false 10 = true :=
  numericM010 Numeric.ok_03_010_a4 Numeric.ok_03_010_a3 Numeric.ok_03_010_a2 Numeric.ok_03_010_a1
private theorem mean03_011 : tested data03 dataPacked03 false 11 = true :=
  numericM011 Numeric.ok_03_011_a4 Numeric.ok_03_011_a3 Numeric.ok_03_011_a2 Numeric.ok_03_011_a1
private theorem mean03_012 : tested data03 dataPacked03 false 12 = true :=
  numericM012 Numeric.ok_03_012_a4 Numeric.ok_03_012_a3 Numeric.ok_03_012_a2 Numeric.ok_03_012_a1
private theorem mean03_013 : tested data03 dataPacked03 false 13 = true :=
  numericM013 Numeric.ok_03_013_a4 Numeric.ok_03_013_a3 Numeric.ok_03_013_a2 Numeric.ok_03_013_a1
private theorem mean03_014 : tested data03 dataPacked03 false 14 = true :=
  numericM014 Numeric.ok_03_014_a4 Numeric.ok_03_014_a3 Numeric.ok_03_014_a2 Numeric.ok_03_014_a1
private theorem mean03_015 : tested data03 dataPacked03 false 15 = true :=
  numericM015 Numeric.ok_03_015_a4 Numeric.ok_03_015_a3 Numeric.ok_03_015_a2 Numeric.ok_03_015_a1

theorem spanM03V008 : Segment data03 dataPacked03 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean03_008)
  (single mean03_009))
  (join 10 1 1
  (single mean03_010)
  (single mean03_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean03_012)
  (single mean03_013))
  (join 14 1 1
  (single mean03_014)
  (single mean03_015))))

private theorem mean03_016 : tested data03 dataPacked03 false 16 = true :=
  numericM016 Numeric.ok_03_016_a4 Numeric.ok_03_016_a3 Numeric.ok_03_016_a2 Numeric.ok_03_016_a1
private theorem mean03_017 : tested data03 dataPacked03 false 17 = true :=
  numericM017 Numeric.ok_03_017_a4 Numeric.ok_03_017_a3 Numeric.ok_03_017_a2 Numeric.ok_03_017_a1
private theorem mean03_018 : tested data03 dataPacked03 false 18 = true :=
  numericM018 Numeric.ok_03_018_a4 Numeric.ok_03_018_a3 Numeric.ok_03_018_a2 Numeric.ok_03_018_a1
private theorem mean03_019 : tested data03 dataPacked03 false 19 = true :=
  numericM019 Numeric.ok_03_019_a4 Numeric.ok_03_019_a3 Numeric.ok_03_019_a2 Numeric.ok_03_019_a1
private theorem mean03_020 : tested data03 dataPacked03 false 20 = true :=
  numericM020 Numeric.ok_03_020_a4 Numeric.ok_03_020_a3 Numeric.ok_03_020_a2 Numeric.ok_03_020_a1
private theorem mean03_021 : tested data03 dataPacked03 false 21 = true :=
  numericM021 Numeric.ok_03_021_a4 Numeric.ok_03_021_a3 Numeric.ok_03_021_a2 Numeric.ok_03_021_a1
private theorem mean03_022 : tested data03 dataPacked03 false 22 = true :=
  numericM022 Numeric.ok_03_022_a4 Numeric.ok_03_022_a3 Numeric.ok_03_022_a2 Numeric.ok_03_022_a1
private theorem mean03_023 : tested data03 dataPacked03 false 23 = true :=
  numericM023 Numeric.ok_03_023_a4 Numeric.ok_03_023_a3 Numeric.ok_03_023_a2 Numeric.ok_03_023_a1

theorem spanM03V016 : Segment data03 dataPacked03 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean03_016)
  (single mean03_017))
  (join 18 1 1
  (single mean03_018)
  (single mean03_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean03_020)
  (single mean03_021))
  (join 22 1 1
  (single mean03_022)
  (single mean03_023))))

private theorem mean03_024 : tested data03 dataPacked03 false 24 = true :=
  numericM024 Numeric.ok_03_024_a4 Numeric.ok_03_024_a3 Numeric.ok_03_024_a2 Numeric.ok_03_024_a1
private theorem mean03_025 : tested data03 dataPacked03 false 25 = true :=
  numericM025 Numeric.ok_03_025_a4 Numeric.ok_03_025_a3 Numeric.ok_03_025_a2 Numeric.ok_03_025_a1
private theorem mean03_026 : tested data03 dataPacked03 false 26 = true :=
  numericM026 Numeric.ok_03_026_a4 Numeric.ok_03_026_a3 Numeric.ok_03_026_a2 Numeric.ok_03_026_a1
private theorem mean03_027 : tested data03 dataPacked03 false 27 = true :=
  numericM027 Numeric.ok_03_027_a4 Numeric.ok_03_027_a3 Numeric.ok_03_027_a2 Numeric.ok_03_027_a1
private theorem mean03_028 : tested data03 dataPacked03 false 28 = true :=
  numericM028 Numeric.ok_03_028_a4 Numeric.ok_03_028_a3 Numeric.ok_03_028_a2 Numeric.ok_03_028_a1
private theorem mean03_029 : tested data03 dataPacked03 false 29 = true :=
  numericM029 Numeric.ok_03_029_a4 Numeric.ok_03_029_a3 Numeric.ok_03_029_a2 Numeric.ok_03_029_a1
private theorem mean03_030 : tested data03 dataPacked03 false 30 = true :=
  numericM030 Numeric.ok_03_030_a4 Numeric.ok_03_030_a3 Numeric.ok_03_030_a2 Numeric.ok_03_030_a1
private theorem mean03_031 : tested data03 dataPacked03 false 31 = true :=
  numericM031 Numeric.ok_03_031_a4 Numeric.ok_03_031_a3 Numeric.ok_03_031_a2 Numeric.ok_03_031_a1

theorem spanM03V024 : Segment data03 dataPacked03 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean03_024)
  (single mean03_025))
  (join 26 1 1
  (single mean03_026)
  (single mean03_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean03_028)
  (single mean03_029))
  (join 30 1 1
  (single mean03_030)
  (single mean03_031))))

private theorem mean03_032 : tested data03 dataPacked03 false 32 = true :=
  numericM032 Numeric.ok_03_032_a4 Numeric.ok_03_032_a3 Numeric.ok_03_032_a2 Numeric.ok_03_032_a1
private theorem mean03_033 : tested data03 dataPacked03 false 33 = true :=
  numericM033 Numeric.ok_03_033_a4 Numeric.ok_03_033_a3 Numeric.ok_03_033_a2 Numeric.ok_03_033_a1
private theorem mean03_034 : tested data03 dataPacked03 false 34 = true :=
  numericM034 Numeric.ok_03_034_a4 Numeric.ok_03_034_a3 Numeric.ok_03_034_a2 Numeric.ok_03_034_a1
private theorem mean03_035 : tested data03 dataPacked03 false 35 = true :=
  numericM035 Numeric.ok_03_035_a4 Numeric.ok_03_035_a3 Numeric.ok_03_035_a2 Numeric.ok_03_035_a1
private theorem mean03_036 : tested data03 dataPacked03 false 36 = true :=
  numericM036 Numeric.ok_03_036_a4 Numeric.ok_03_036_a3 Numeric.ok_03_036_a2 Numeric.ok_03_036_a1
private theorem mean03_037 : tested data03 dataPacked03 false 37 = true :=
  numericM037 Numeric.ok_03_037_a4 Numeric.ok_03_037_a3 Numeric.ok_03_037_a2 Numeric.ok_03_037_a1
private theorem mean03_038 : tested data03 dataPacked03 false 38 = true :=
  numericM038 Numeric.ok_03_038_a4 Numeric.ok_03_038_a3 Numeric.ok_03_038_a2 Numeric.ok_03_038_a1
private theorem mean03_039 : tested data03 dataPacked03 false 39 = true :=
  numericM039 Numeric.ok_03_039_a4 Numeric.ok_03_039_a3 Numeric.ok_03_039_a2 Numeric.ok_03_039_a1

theorem spanM03V032 : Segment data03 dataPacked03 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean03_032)
  (single mean03_033))
  (join 34 1 1
  (single mean03_034)
  (single mean03_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean03_036)
  (single mean03_037))
  (join 38 1 1
  (single mean03_038)
  (single mean03_039))))

private theorem mean03_040 : tested data03 dataPacked03 false 40 = true :=
  numericM040 Numeric.ok_03_040_a4 Numeric.ok_03_040_a3 Numeric.ok_03_040_a2 Numeric.ok_03_040_a1
private theorem mean03_041 : tested data03 dataPacked03 false 41 = true :=
  numericM041 Numeric.ok_03_041_a4 Numeric.ok_03_041_a3 Numeric.ok_03_041_a2 Numeric.ok_03_041_a1
private theorem mean03_042 : tested data03 dataPacked03 false 42 = true :=
  numericM042 Numeric.ok_03_042_a4 Numeric.ok_03_042_a3 Numeric.ok_03_042_a2 Numeric.ok_03_042_a1
private theorem mean03_043 : tested data03 dataPacked03 false 43 = true :=
  numericM043 Numeric.ok_03_043_a4 Numeric.ok_03_043_a3 Numeric.ok_03_043_a2 Numeric.ok_03_043_a1
private theorem mean03_044 : tested data03 dataPacked03 false 44 = true :=
  numericM044 Numeric.ok_03_044_a4 Numeric.ok_03_044_a3 Numeric.ok_03_044_a2 Numeric.ok_03_044_a1
private theorem mean03_045 : tested data03 dataPacked03 false 45 = true :=
  numericM045 Numeric.ok_03_045_a4 Numeric.ok_03_045_a3 Numeric.ok_03_045_a2 Numeric.ok_03_045_a1
private theorem mean03_046 : tested data03 dataPacked03 false 46 = true :=
  numericM046 Numeric.ok_03_046_a4 Numeric.ok_03_046_a3 Numeric.ok_03_046_a2 Numeric.ok_03_046_a1
private theorem mean03_047 : tested data03 dataPacked03 false 47 = true :=
  numericM047 Numeric.ok_03_047_a4 Numeric.ok_03_047_a3 Numeric.ok_03_047_a2 Numeric.ok_03_047_a1

theorem spanM03V040 : Segment data03 dataPacked03 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean03_040)
  (single mean03_041))
  (join 42 1 1
  (single mean03_042)
  (single mean03_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean03_044)
  (single mean03_045))
  (join 46 1 1
  (single mean03_046)
  (single mean03_047))))

private theorem mean03_048 : tested data03 dataPacked03 false 48 = true :=
  numericM048 Numeric.ok_03_048_a4 Numeric.ok_03_048_a3 Numeric.ok_03_048_a2 Numeric.ok_03_048_a1
private theorem mean03_049 : tested data03 dataPacked03 false 49 = true :=
  numericM049 Numeric.ok_03_049_a4 Numeric.ok_03_049_a3 Numeric.ok_03_049_a2 Numeric.ok_03_049_a1
private theorem mean03_050 : tested data03 dataPacked03 false 50 = true :=
  numericM050 Numeric.ok_03_050_a4 Numeric.ok_03_050_a3 Numeric.ok_03_050_a2 Numeric.ok_03_050_a1
private theorem mean03_051 : tested data03 dataPacked03 false 51 = true :=
  numericM051 Numeric.ok_03_051_a4 Numeric.ok_03_051_a3 Numeric.ok_03_051_a2 Numeric.ok_03_051_a1
private theorem mean03_052 : tested data03 dataPacked03 false 52 = true :=
  numericM052 Numeric.ok_03_052_a4 Numeric.ok_03_052_a3 Numeric.ok_03_052_a2 Numeric.ok_03_052_a1
private theorem mean03_053 : tested data03 dataPacked03 false 53 = true :=
  numericM053 Numeric.ok_03_053_a4 Numeric.ok_03_053_a3 Numeric.ok_03_053_a2 Numeric.ok_03_053_a1
private theorem mean03_054 : tested data03 dataPacked03 false 54 = true :=
  numericM054 Numeric.ok_03_054_a4 Numeric.ok_03_054_a3 Numeric.ok_03_054_a2 Numeric.ok_03_054_a1
private theorem mean03_055 : tested data03 dataPacked03 false 55 = true :=
  numericM055 Numeric.ok_03_055_a4 Numeric.ok_03_055_a3 Numeric.ok_03_055_a2 Numeric.ok_03_055_a1

theorem spanM03V048 : Segment data03 dataPacked03 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean03_048)
  (single mean03_049))
  (join 50 1 1
  (single mean03_050)
  (single mean03_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean03_052)
  (single mean03_053))
  (join 54 1 1
  (single mean03_054)
  (single mean03_055))))

private theorem mean03_056 : tested data03 dataPacked03 false 56 = true :=
  numericM056 Numeric.ok_03_056_a4 Numeric.ok_03_056_a3 Numeric.ok_03_056_a2 Numeric.ok_03_056_a1
private theorem mean03_057 : tested data03 dataPacked03 false 57 = true :=
  numericM057 Numeric.ok_03_057_a4 Numeric.ok_03_057_a3 Numeric.ok_03_057_a2 Numeric.ok_03_057_a1
private theorem mean03_058 : tested data03 dataPacked03 false 58 = true :=
  numericM058 Numeric.ok_03_058_a4 Numeric.ok_03_058_a3 Numeric.ok_03_058_a2 Numeric.ok_03_058_a1
private theorem mean03_059 : tested data03 dataPacked03 false 59 = true :=
  numericM059 Numeric.ok_03_059_a4 Numeric.ok_03_059_a3 Numeric.ok_03_059_a2 Numeric.ok_03_059_a1
private theorem mean03_060 : tested data03 dataPacked03 false 60 = true :=
  numericM060 Numeric.ok_03_060_a4 Numeric.ok_03_060_a3 Numeric.ok_03_060_a2 Numeric.ok_03_060_a1
private theorem mean03_061 : tested data03 dataPacked03 false 61 = true :=
  numericM061 Numeric.ok_03_061_a4 Numeric.ok_03_061_a3 Numeric.ok_03_061_a2 Numeric.ok_03_061_a1
private theorem mean03_062 : tested data03 dataPacked03 false 62 = true :=
  numericM062 Numeric.ok_03_062_a4 Numeric.ok_03_062_a3 Numeric.ok_03_062_a2 Numeric.ok_03_062_a1
private theorem mean03_063 : tested data03 dataPacked03 false 63 = true :=
  numericM063 Numeric.ok_03_063_a4 Numeric.ok_03_063_a3 Numeric.ok_03_063_a2 Numeric.ok_03_063_a1

theorem spanM03V056 : Segment data03 dataPacked03 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean03_056)
  (single mean03_057))
  (join 58 1 1
  (single mean03_058)
  (single mean03_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean03_060)
  (single mean03_061))
  (join 62 1 1
  (single mean03_062)
  (single mean03_063))))

private theorem mean03_064 : tested data03 dataPacked03 false 64 = true :=
  numericM064 Numeric.ok_03_064_a4 Numeric.ok_03_064_a3 Numeric.ok_03_064_a2 Numeric.ok_03_064_a1
private theorem mean03_065 : tested data03 dataPacked03 false 65 = true :=
  numericM065 Numeric.ok_03_065_a4 Numeric.ok_03_065_a3 Numeric.ok_03_065_a2 Numeric.ok_03_065_a1
private theorem mean03_066 : tested data03 dataPacked03 false 66 = true :=
  numericM066 Numeric.ok_03_066_a4 Numeric.ok_03_066_a3 Numeric.ok_03_066_a2 Numeric.ok_03_066_a1
private theorem mean03_067 : tested data03 dataPacked03 false 67 = true :=
  numericM067 Numeric.ok_03_067_a4 Numeric.ok_03_067_a3 Numeric.ok_03_067_a2 Numeric.ok_03_067_a1
private theorem mean03_068 : tested data03 dataPacked03 false 68 = true :=
  numericM068 Numeric.ok_03_068_a4 Numeric.ok_03_068_a3 Numeric.ok_03_068_a2 Numeric.ok_03_068_a1
private theorem mean03_069 : tested data03 dataPacked03 false 69 = true :=
  numericM069 Numeric.ok_03_069_a4 Numeric.ok_03_069_a3 Numeric.ok_03_069_a2 Numeric.ok_03_069_a1
private theorem mean03_070 : tested data03 dataPacked03 false 70 = true :=
  numericM070 Numeric.ok_03_070_a4 Numeric.ok_03_070_a3 Numeric.ok_03_070_a2 Numeric.ok_03_070_a1
private theorem mean03_071 : tested data03 dataPacked03 false 71 = true :=
  numericM071 Numeric.ok_03_071_a4 Numeric.ok_03_071_a3 Numeric.ok_03_071_a2 Numeric.ok_03_071_a1

theorem spanM03V064 : Segment data03 dataPacked03 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean03_064)
  (single mean03_065))
  (join 66 1 1
  (single mean03_066)
  (single mean03_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean03_068)
  (single mean03_069))
  (join 70 1 1
  (single mean03_070)
  (single mean03_071))))

private theorem mean03_072 : tested data03 dataPacked03 false 72 = true :=
  numericM072 Numeric.ok_03_072_a4 Numeric.ok_03_072_a3 Numeric.ok_03_072_a2 Numeric.ok_03_072_a1
private theorem mean03_073 : tested data03 dataPacked03 false 73 = true :=
  numericM073 Numeric.ok_03_073_a4 Numeric.ok_03_073_a3 Numeric.ok_03_073_a2 Numeric.ok_03_073_a1
private theorem mean03_074 : tested data03 dataPacked03 false 74 = true :=
  numericM074 Numeric.ok_03_074_a4 Numeric.ok_03_074_a3 Numeric.ok_03_074_a2 Numeric.ok_03_074_a1
private theorem mean03_075 : tested data03 dataPacked03 false 75 = true :=
  numericM075 Numeric.ok_03_075_a4 Numeric.ok_03_075_a3 Numeric.ok_03_075_a2 Numeric.ok_03_075_a1
private theorem mean03_076 : tested data03 dataPacked03 false 76 = true :=
  numericM076 Numeric.ok_03_076_a4 Numeric.ok_03_076_a3 Numeric.ok_03_076_a2 Numeric.ok_03_076_a1
private theorem mean03_077 : tested data03 dataPacked03 false 77 = true :=
  numericM077 Numeric.ok_03_077_a4 Numeric.ok_03_077_a3 Numeric.ok_03_077_a2 Numeric.ok_03_077_a1
private theorem mean03_078 : tested data03 dataPacked03 false 78 = true :=
  numericM078 Numeric.ok_03_078_a4 Numeric.ok_03_078_a3 Numeric.ok_03_078_a2 Numeric.ok_03_078_a1
private theorem mean03_079 : tested data03 dataPacked03 false 79 = true :=
  numericM079 Numeric.ok_03_079_a4 Numeric.ok_03_079_a3 Numeric.ok_03_079_a2 Numeric.ok_03_079_a1

theorem spanM03V072 : Segment data03 dataPacked03 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean03_072)
  (single mean03_073))
  (join 74 1 1
  (single mean03_074)
  (single mean03_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean03_076)
  (single mean03_077))
  (join 78 1 1
  (single mean03_078)
  (single mean03_079))))

private theorem mean03_080 : tested data03 dataPacked03 false 80 = true :=
  numericM080 Numeric.ok_03_080_a4 Numeric.ok_03_080_a3 Numeric.ok_03_080_a2 Numeric.ok_03_080_a1
private theorem mean03_081 : tested data03 dataPacked03 false 81 = true :=
  numericM081 Numeric.ok_03_081_a4 Numeric.ok_03_081_a3 Numeric.ok_03_081_a2 Numeric.ok_03_081_a1
private theorem mean03_082 : tested data03 dataPacked03 false 82 = true :=
  numericM082 Numeric.ok_03_082_a4 Numeric.ok_03_082_a3 Numeric.ok_03_082_a2 Numeric.ok_03_082_a1
private theorem mean03_083 : tested data03 dataPacked03 false 83 = true :=
  numericM083 Numeric.ok_03_083_a4 Numeric.ok_03_083_a3 Numeric.ok_03_083_a2 Numeric.ok_03_083_a1
private theorem mean03_084 : tested data03 dataPacked03 false 84 = true :=
  numericM084 Numeric.ok_03_084_a4 Numeric.ok_03_084_a3 Numeric.ok_03_084_a2 Numeric.ok_03_084_a1
private theorem mean03_085 : tested data03 dataPacked03 false 85 = true :=
  numericM085 Numeric.ok_03_085_a4 Numeric.ok_03_085_a3 Numeric.ok_03_085_a2 Numeric.ok_03_085_a1
private theorem mean03_086 : tested data03 dataPacked03 false 86 = true :=
  numericM086 Numeric.ok_03_086_a4 Numeric.ok_03_086_a3 Numeric.ok_03_086_a2 Numeric.ok_03_086_a1
private theorem mean03_087 : tested data03 dataPacked03 false 87 = true :=
  numericM087 Numeric.ok_03_087_a4 Numeric.ok_03_087_a3 Numeric.ok_03_087_a2 Numeric.ok_03_087_a1

theorem spanM03V080 : Segment data03 dataPacked03 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean03_080)
  (single mean03_081))
  (join 82 1 1
  (single mean03_082)
  (single mean03_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean03_084)
  (single mean03_085))
  (join 86 1 1
  (single mean03_086)
  (single mean03_087))))

private theorem mean03_088 : tested data03 dataPacked03 false 88 = true :=
  numericM088 Numeric.ok_03_088_a4 Numeric.ok_03_088_a3 Numeric.ok_03_088_a2 Numeric.ok_03_088_a1
private theorem mean03_089 : tested data03 dataPacked03 false 89 = true :=
  numericM089 Numeric.ok_03_089_a4 Numeric.ok_03_089_a3 Numeric.ok_03_089_a2 Numeric.ok_03_089_a1
private theorem mean03_090 : tested data03 dataPacked03 false 90 = true :=
  numericM090 Numeric.ok_03_090_a4 Numeric.ok_03_090_a3 Numeric.ok_03_090_a2 Numeric.ok_03_090_a1
private theorem mean03_091 : tested data03 dataPacked03 false 91 = true :=
  numericM091 Numeric.ok_03_091_a4 Numeric.ok_03_091_a3 Numeric.ok_03_091_a2 Numeric.ok_03_091_a1
private theorem mean03_092 : tested data03 dataPacked03 false 92 = true :=
  numericM092 Numeric.ok_03_092_a4 Numeric.ok_03_092_a3 Numeric.ok_03_092_a2 Numeric.ok_03_092_a1
private theorem mean03_093 : tested data03 dataPacked03 false 93 = true :=
  numericM093 Numeric.ok_03_093_a4 Numeric.ok_03_093_a3 Numeric.ok_03_093_a2 Numeric.ok_03_093_a1
private theorem mean03_094 : tested data03 dataPacked03 false 94 = true :=
  numericM094 Numeric.ok_03_094_a4 Numeric.ok_03_094_a3 Numeric.ok_03_094_a2 Numeric.ok_03_094_a1
private theorem mean03_095 : tested data03 dataPacked03 false 95 = true :=
  numericM095 Numeric.ok_03_095_a4 Numeric.ok_03_095_a3 Numeric.ok_03_095_a2 Numeric.ok_03_095_a1

theorem spanM03V088 : Segment data03 dataPacked03 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean03_088)
  (single mean03_089))
  (join 90 1 1
  (single mean03_090)
  (single mean03_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean03_092)
  (single mean03_093))
  (join 94 1 1
  (single mean03_094)
  (single mean03_095))))

private theorem mean03_096 : tested data03 dataPacked03 false 96 = true :=
  numericM096 Numeric.ok_03_096_a4 Numeric.ok_03_096_a3 Numeric.ok_03_096_a2 Numeric.ok_03_096_a1
private theorem mean03_097 : tested data03 dataPacked03 false 97 = true :=
  numericM097 Numeric.ok_03_097_a4 Numeric.ok_03_097_a3 Numeric.ok_03_097_a2 Numeric.ok_03_097_a1
private theorem mean03_098 : tested data03 dataPacked03 false 98 = true :=
  numericM098 Numeric.ok_03_098_a4 Numeric.ok_03_098_a3 Numeric.ok_03_098_a2 Numeric.ok_03_098_a1
private theorem mean03_099 : tested data03 dataPacked03 false 99 = true :=
  numericM099 Numeric.ok_03_099_a4 Numeric.ok_03_099_a3 Numeric.ok_03_099_a2 Numeric.ok_03_099_a1
private theorem mean03_100 : tested data03 dataPacked03 false 100 = true :=
  numericM100 Numeric.ok_03_100_a4 Numeric.ok_03_100_a3 Numeric.ok_03_100_a2 Numeric.ok_03_100_b4 Numeric.ok_03_100_b3 Numeric.ok_03_100_b2
private theorem mean03_101 : tested data03 dataPacked03 false 101 = true :=
  numericM101 Numeric.ok_03_101_a4 Numeric.ok_03_101_a3 Numeric.ok_03_101_a2 Numeric.ok_03_101_b4 Numeric.ok_03_101_b3 Numeric.ok_03_101_b2
private theorem mean03_102 : tested data03 dataPacked03 false 102 = true :=
  numericM102 Numeric.ok_03_102_a4 Numeric.ok_03_102_a3 Numeric.ok_03_102_a2 Numeric.ok_03_102_b4 Numeric.ok_03_102_b3 Numeric.ok_03_102_b2
private theorem mean03_103 : tested data03 dataPacked03 false 103 = true :=
  numericM103 Numeric.ok_03_103_a4 Numeric.ok_03_103_a3 Numeric.ok_03_103_a2 Numeric.ok_03_103_b4 Numeric.ok_03_103_b3 Numeric.ok_03_103_b2

theorem spanM03V096 : Segment data03 dataPacked03 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean03_096)
  (single mean03_097))
  (join 98 1 1
  (single mean03_098)
  (single mean03_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean03_100)
  (single mean03_101))
  (join 102 1 1
  (single mean03_102)
  (single mean03_103))))

private theorem mean03_104 : tested data03 dataPacked03 false 104 = true :=
  numericM104 Numeric.ok_03_104_a4 Numeric.ok_03_104_a3 Numeric.ok_03_104_a2 Numeric.ok_03_104_b4 Numeric.ok_03_104_b3 Numeric.ok_03_104_b2
private theorem mean03_105 : tested data03 dataPacked03 false 105 = true :=
  numericM105 Numeric.ok_03_105_a4 Numeric.ok_03_105_a3 Numeric.ok_03_105_a2 Numeric.ok_03_105_b4 Numeric.ok_03_105_b3 Numeric.ok_03_105_b2
private theorem mean03_106 : tested data03 dataPacked03 false 106 = true :=
  numericM106 Numeric.ok_03_106_a4 Numeric.ok_03_106_a3 Numeric.ok_03_106_a2 Numeric.ok_03_106_b4 Numeric.ok_03_106_b3 Numeric.ok_03_106_b2
private theorem mean03_107 : tested data03 dataPacked03 false 107 = true :=
  numericM107 Numeric.ok_03_107_a4 Numeric.ok_03_107_a3 Numeric.ok_03_107_a2 Numeric.ok_03_107_b4 Numeric.ok_03_107_b3 Numeric.ok_03_107_b2
private theorem mean03_108 : tested data03 dataPacked03 false 108 = true :=
  numericM108 Numeric.ok_03_108_a4 Numeric.ok_03_108_a3 Numeric.ok_03_108_a2 Numeric.ok_03_108_b4 Numeric.ok_03_108_b3 Numeric.ok_03_108_b2
private theorem mean03_109 : tested data03 dataPacked03 false 109 = true :=
  numericM109 Numeric.ok_03_109_a4 Numeric.ok_03_109_a3 Numeric.ok_03_109_a2 Numeric.ok_03_109_b4 Numeric.ok_03_109_b3 Numeric.ok_03_109_b2
private theorem mean03_110 : tested data03 dataPacked03 false 110 = true :=
  numericM110 Numeric.ok_03_110_a4 Numeric.ok_03_110_a3 Numeric.ok_03_110_a2 Numeric.ok_03_110_b4 Numeric.ok_03_110_b3 Numeric.ok_03_110_b2
private theorem mean03_111 : tested data03 dataPacked03 false 111 = true :=
  numericM111 Numeric.ok_03_111_a4 Numeric.ok_03_111_a3 Numeric.ok_03_111_a2 Numeric.ok_03_111_b4 Numeric.ok_03_111_b3 Numeric.ok_03_111_b2

theorem spanM03V104 : Segment data03 dataPacked03 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean03_104)
  (single mean03_105))
  (join 106 1 1
  (single mean03_106)
  (single mean03_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean03_108)
  (single mean03_109))
  (join 110 1 1
  (single mean03_110)
  (single mean03_111))))

private theorem mean03_112 : tested data03 dataPacked03 false 112 = true :=
  numericM112 Numeric.ok_03_112_a4 Numeric.ok_03_112_a3 Numeric.ok_03_112_a2 Numeric.ok_03_112_b4 Numeric.ok_03_112_b3 Numeric.ok_03_112_b2
private theorem mean03_113 : tested data03 dataPacked03 false 113 = true :=
  numericM113 Numeric.ok_03_113_a4 Numeric.ok_03_113_a3 Numeric.ok_03_113_a2 Numeric.ok_03_113_b4 Numeric.ok_03_113_b3 Numeric.ok_03_113_b2
private theorem mean03_114 : tested data03 dataPacked03 false 114 = true :=
  numericM114 Numeric.ok_03_114_a4 Numeric.ok_03_114_a3 Numeric.ok_03_114_a2 Numeric.ok_03_114_b4 Numeric.ok_03_114_b3 Numeric.ok_03_114_b2
private theorem mean03_115 : tested data03 dataPacked03 false 115 = true :=
  numericM115 Numeric.ok_03_115_a4 Numeric.ok_03_115_a3 Numeric.ok_03_115_a2 Numeric.ok_03_115_b4 Numeric.ok_03_115_b3 Numeric.ok_03_115_b2
private theorem mean03_116 : tested data03 dataPacked03 false 116 = true :=
  numericM116 Numeric.ok_03_116_a4 Numeric.ok_03_116_a3 Numeric.ok_03_116_a2 Numeric.ok_03_116_b4 Numeric.ok_03_116_b3 Numeric.ok_03_116_b2
private theorem mean03_117 : tested data03 dataPacked03 false 117 = true :=
  numericM117 Numeric.ok_03_117_a4 Numeric.ok_03_117_a3 Numeric.ok_03_117_a2 Numeric.ok_03_117_b4 Numeric.ok_03_117_b3 Numeric.ok_03_117_b2
private theorem mean03_118 : tested data03 dataPacked03 false 118 = true :=
  numericM118 Numeric.ok_03_118_a4 Numeric.ok_03_118_a3 Numeric.ok_03_118_a2 Numeric.ok_03_118_b4 Numeric.ok_03_118_b3 Numeric.ok_03_118_b2
private theorem mean03_119 : tested data03 dataPacked03 false 119 = true :=
  numericM119 Numeric.ok_03_119_a4 Numeric.ok_03_119_a3 Numeric.ok_03_119_a2 Numeric.ok_03_119_b4 Numeric.ok_03_119_b3 Numeric.ok_03_119_b2

theorem spanM03V112 : Segment data03 dataPacked03 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean03_112)
  (single mean03_113))
  (join 114 1 1
  (single mean03_114)
  (single mean03_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean03_116)
  (single mean03_117))
  (join 118 1 1
  (single mean03_118)
  (single mean03_119))))

private theorem mean03_120 : tested data03 dataPacked03 false 120 = true :=
  numericM120 Numeric.ok_03_120_a4 Numeric.ok_03_120_a3 Numeric.ok_03_120_a2 Numeric.ok_03_120_b4 Numeric.ok_03_120_b3 Numeric.ok_03_120_b2
private theorem mean03_121 : tested data03 dataPacked03 false 121 = true :=
  numericM121 Numeric.ok_03_121_a4 Numeric.ok_03_121_a3 Numeric.ok_03_121_a2 Numeric.ok_03_121_b4 Numeric.ok_03_121_b3 Numeric.ok_03_121_b2
private theorem mean03_122 : tested data03 dataPacked03 false 122 = true :=
  numericM122 Numeric.ok_03_122_a4 Numeric.ok_03_122_a3 Numeric.ok_03_122_a2 Numeric.ok_03_122_b4 Numeric.ok_03_122_b3 Numeric.ok_03_122_b2
private theorem mean03_123 : tested data03 dataPacked03 false 123 = true :=
  numericM123 Numeric.ok_03_123_a4 Numeric.ok_03_123_a3 Numeric.ok_03_123_a2 Numeric.ok_03_123_b4 Numeric.ok_03_123_b3 Numeric.ok_03_123_b2
private theorem mean03_124 : tested data03 dataPacked03 false 124 = true :=
  numericM124 Numeric.ok_03_124_a4 Numeric.ok_03_124_a3 Numeric.ok_03_124_a2 Numeric.ok_03_124_b4 Numeric.ok_03_124_b3 Numeric.ok_03_124_b2
private theorem mean03_125 : tested data03 dataPacked03 false 125 = true :=
  numericM125 Numeric.ok_03_125_a4 Numeric.ok_03_125_a3 Numeric.ok_03_125_a2 Numeric.ok_03_125_b4 Numeric.ok_03_125_b3 Numeric.ok_03_125_b2
private theorem mean03_126 : tested data03 dataPacked03 false 126 = true :=
  numericM126 Numeric.ok_03_126_a4 Numeric.ok_03_126_a3 Numeric.ok_03_126_a2 Numeric.ok_03_126_b4 Numeric.ok_03_126_b3 Numeric.ok_03_126_b2
private theorem mean03_127 : tested data03 dataPacked03 false 127 = true :=
  numericM127 Numeric.ok_03_127_a4 Numeric.ok_03_127_a3 Numeric.ok_03_127_a2 Numeric.ok_03_127_b4 Numeric.ok_03_127_b3 Numeric.ok_03_127_b2

theorem spanM03V120 : Segment data03 dataPacked03 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean03_120)
  (single mean03_121))
  (join 122 1 1
  (single mean03_122)
  (single mean03_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean03_124)
  (single mean03_125))
  (join 126 1 1
  (single mean03_126)
  (single mean03_127))))

private theorem mean03_128 : tested data03 dataPacked03 false 128 = true :=
  numericM128 Numeric.ok_03_128_a4 Numeric.ok_03_128_a3 Numeric.ok_03_128_a2 Numeric.ok_03_128_b4 Numeric.ok_03_128_b3 Numeric.ok_03_128_b2
private theorem mean03_129 : tested data03 dataPacked03 false 129 = true :=
  numericM129 Numeric.ok_03_129_a4 Numeric.ok_03_129_a3 Numeric.ok_03_129_a2 Numeric.ok_03_129_b4 Numeric.ok_03_129_b3 Numeric.ok_03_129_b2
private theorem mean03_130 : tested data03 dataPacked03 false 130 = true :=
  numericM130 Numeric.ok_03_130_a4 Numeric.ok_03_130_a3 Numeric.ok_03_130_a2 Numeric.ok_03_130_b4 Numeric.ok_03_130_b3 Numeric.ok_03_130_b2
private theorem mean03_131 : tested data03 dataPacked03 false 131 = true :=
  numericM131 Numeric.ok_03_131_a4 Numeric.ok_03_131_a3 Numeric.ok_03_131_a2 Numeric.ok_03_131_b4 Numeric.ok_03_131_b3 Numeric.ok_03_131_b2
private theorem mean03_132 : tested data03 dataPacked03 false 132 = true :=
  numericM132 Numeric.ok_03_132_a4 Numeric.ok_03_132_a3 Numeric.ok_03_132_a2 Numeric.ok_03_132_b4 Numeric.ok_03_132_b3 Numeric.ok_03_132_b2
private theorem mean03_133 : tested data03 dataPacked03 false 133 = true :=
  numericM133 Numeric.ok_03_133_a4 Numeric.ok_03_133_a3 Numeric.ok_03_133_a2 Numeric.ok_03_133_b4 Numeric.ok_03_133_b3 Numeric.ok_03_133_b2
private theorem mean03_134 : tested data03 dataPacked03 false 134 = true :=
  numericM134 Numeric.ok_03_134_a4 Numeric.ok_03_134_a3 Numeric.ok_03_134_a2 Numeric.ok_03_134_b4 Numeric.ok_03_134_b3 Numeric.ok_03_134_b2
private theorem mean03_135 : tested data03 dataPacked03 false 135 = true :=
  numericM135 Numeric.ok_03_135_a4 Numeric.ok_03_135_a3 Numeric.ok_03_135_a2 Numeric.ok_03_135_b4 Numeric.ok_03_135_b3 Numeric.ok_03_135_b2

theorem spanM03V128 : Segment data03 dataPacked03 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean03_128)
  (single mean03_129))
  (join 130 1 1
  (single mean03_130)
  (single mean03_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean03_132)
  (single mean03_133))
  (join 134 1 1
  (single mean03_134)
  (single mean03_135))))

private theorem mean03_136 : tested data03 dataPacked03 false 136 = true :=
  numericM136 Numeric.ok_03_136_a4 Numeric.ok_03_136_a3 Numeric.ok_03_136_a2 Numeric.ok_03_136_b4 Numeric.ok_03_136_b3 Numeric.ok_03_136_b2
private theorem mean03_137 : tested data03 dataPacked03 false 137 = true :=
  numericM137 Numeric.ok_03_137_a4 Numeric.ok_03_137_a3 Numeric.ok_03_137_a2 Numeric.ok_03_137_b4 Numeric.ok_03_137_b3 Numeric.ok_03_137_b2
private theorem mean03_138 : tested data03 dataPacked03 false 138 = true :=
  numericM138 Numeric.ok_03_138_a4 Numeric.ok_03_138_a3 Numeric.ok_03_138_a2 Numeric.ok_03_138_b4 Numeric.ok_03_138_b3 Numeric.ok_03_138_b2
private theorem mean03_139 : tested data03 dataPacked03 false 139 = true :=
  numericM139 Numeric.ok_03_139_a4 Numeric.ok_03_139_a3 Numeric.ok_03_139_a2 Numeric.ok_03_139_b4 Numeric.ok_03_139_b3 Numeric.ok_03_139_b2
private theorem mean03_140 : tested data03 dataPacked03 false 140 = true :=
  numericM140 Numeric.ok_03_140_a4 Numeric.ok_03_140_a3 Numeric.ok_03_140_a2 Numeric.ok_03_140_b4 Numeric.ok_03_140_b3 Numeric.ok_03_140_b2

theorem spanM03V136 : Segment data03 dataPacked03 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean03_136)
  (single mean03_137))
  (join 138 1 2
  (single mean03_138)
  (join 139 1 1
  (single mean03_139)
  (single mean03_140))))


end Reservations.Exterior.CertKernel.Mixed
