import Reservations.MixVerify04
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M04V000
import Reservations.NumericMix.M04V008
import Reservations.NumericMix.M04V016
import Reservations.NumericMix.M04V024
import Reservations.NumericMix.M04V032
import Reservations.NumericMix.M04V040
import Reservations.NumericMix.M04V048
import Reservations.NumericMix.M04V056
import Reservations.NumericMix.M04V064
import Reservations.NumericMix.M04V072
import Reservations.NumericMix.M04V080
import Reservations.NumericMix.M04V088
import Reservations.NumericMix.M04V096
import Reservations.NumericMix.M04V104
import Reservations.NumericMix.M04V112
import Reservations.NumericMix.M04V120
import Reservations.NumericMix.M04V128
import Reservations.NumericMix.M04V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean04_000 : tested data04 dataPacked04 false 0 = true :=
  numericM000 Numeric.ok_04_000_a4 Numeric.ok_04_000_a3 Numeric.ok_04_000_a2 Numeric.ok_04_000_a1
private theorem mean04_001 : tested data04 dataPacked04 false 1 = true :=
  numericM001 Numeric.ok_04_001_a4 Numeric.ok_04_001_a3 Numeric.ok_04_001_a2 Numeric.ok_04_001_a1
private theorem mean04_002 : tested data04 dataPacked04 false 2 = true :=
  numericM002 Numeric.ok_04_002_a4 Numeric.ok_04_002_a3 Numeric.ok_04_002_a2 Numeric.ok_04_002_a1
private theorem mean04_003 : tested data04 dataPacked04 false 3 = true :=
  numericM003 Numeric.ok_04_003_a4 Numeric.ok_04_003_a3 Numeric.ok_04_003_a2 Numeric.ok_04_003_a1
private theorem mean04_004 : tested data04 dataPacked04 false 4 = true :=
  numericM004 Numeric.ok_04_004_a4 Numeric.ok_04_004_a3 Numeric.ok_04_004_a2 Numeric.ok_04_004_a1
private theorem mean04_005 : tested data04 dataPacked04 false 5 = true :=
  numericM005 Numeric.ok_04_005_a4 Numeric.ok_04_005_a3 Numeric.ok_04_005_a2 Numeric.ok_04_005_a1
private theorem mean04_006 : tested data04 dataPacked04 false 6 = true :=
  numericM006 Numeric.ok_04_006_a4 Numeric.ok_04_006_a3 Numeric.ok_04_006_a2 Numeric.ok_04_006_a1
private theorem mean04_007 : tested data04 dataPacked04 false 7 = true :=
  numericM007 Numeric.ok_04_007_a4 Numeric.ok_04_007_a3 Numeric.ok_04_007_a2 Numeric.ok_04_007_a1

theorem spanM04V000 : Segment data04 dataPacked04 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean04_000)
  (single mean04_001))
  (join 2 1 1
  (single mean04_002)
  (single mean04_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean04_004)
  (single mean04_005))
  (join 6 1 1
  (single mean04_006)
  (single mean04_007))))

private theorem mean04_008 : tested data04 dataPacked04 false 8 = true :=
  numericM008 Numeric.ok_04_008_a4 Numeric.ok_04_008_a3 Numeric.ok_04_008_a2 Numeric.ok_04_008_a1
private theorem mean04_009 : tested data04 dataPacked04 false 9 = true :=
  numericM009 Numeric.ok_04_009_a4 Numeric.ok_04_009_a3 Numeric.ok_04_009_a2 Numeric.ok_04_009_a1
private theorem mean04_010 : tested data04 dataPacked04 false 10 = true :=
  numericM010 Numeric.ok_04_010_a4 Numeric.ok_04_010_a3 Numeric.ok_04_010_a2 Numeric.ok_04_010_a1
private theorem mean04_011 : tested data04 dataPacked04 false 11 = true :=
  numericM011 Numeric.ok_04_011_a4 Numeric.ok_04_011_a3 Numeric.ok_04_011_a2 Numeric.ok_04_011_a1
private theorem mean04_012 : tested data04 dataPacked04 false 12 = true :=
  numericM012 Numeric.ok_04_012_a4 Numeric.ok_04_012_a3 Numeric.ok_04_012_a2 Numeric.ok_04_012_a1
private theorem mean04_013 : tested data04 dataPacked04 false 13 = true :=
  numericM013 Numeric.ok_04_013_a4 Numeric.ok_04_013_a3 Numeric.ok_04_013_a2 Numeric.ok_04_013_a1
private theorem mean04_014 : tested data04 dataPacked04 false 14 = true :=
  numericM014 Numeric.ok_04_014_a4 Numeric.ok_04_014_a3 Numeric.ok_04_014_a2 Numeric.ok_04_014_a1
private theorem mean04_015 : tested data04 dataPacked04 false 15 = true :=
  numericM015 Numeric.ok_04_015_a4 Numeric.ok_04_015_a3 Numeric.ok_04_015_a2 Numeric.ok_04_015_a1

theorem spanM04V008 : Segment data04 dataPacked04 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean04_008)
  (single mean04_009))
  (join 10 1 1
  (single mean04_010)
  (single mean04_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean04_012)
  (single mean04_013))
  (join 14 1 1
  (single mean04_014)
  (single mean04_015))))

private theorem mean04_016 : tested data04 dataPacked04 false 16 = true :=
  numericM016 Numeric.ok_04_016_a4 Numeric.ok_04_016_a3 Numeric.ok_04_016_a2 Numeric.ok_04_016_a1
private theorem mean04_017 : tested data04 dataPacked04 false 17 = true :=
  numericM017 Numeric.ok_04_017_a4 Numeric.ok_04_017_a3 Numeric.ok_04_017_a2 Numeric.ok_04_017_a1
private theorem mean04_018 : tested data04 dataPacked04 false 18 = true :=
  numericM018 Numeric.ok_04_018_a4 Numeric.ok_04_018_a3 Numeric.ok_04_018_a2 Numeric.ok_04_018_a1
private theorem mean04_019 : tested data04 dataPacked04 false 19 = true :=
  numericM019 Numeric.ok_04_019_a4 Numeric.ok_04_019_a3 Numeric.ok_04_019_a2 Numeric.ok_04_019_a1
private theorem mean04_020 : tested data04 dataPacked04 false 20 = true :=
  numericM020 Numeric.ok_04_020_a4 Numeric.ok_04_020_a3 Numeric.ok_04_020_a2 Numeric.ok_04_020_a1
private theorem mean04_021 : tested data04 dataPacked04 false 21 = true :=
  numericM021 Numeric.ok_04_021_a4 Numeric.ok_04_021_a3 Numeric.ok_04_021_a2 Numeric.ok_04_021_a1
private theorem mean04_022 : tested data04 dataPacked04 false 22 = true :=
  numericM022 Numeric.ok_04_022_a4 Numeric.ok_04_022_a3 Numeric.ok_04_022_a2 Numeric.ok_04_022_a1
private theorem mean04_023 : tested data04 dataPacked04 false 23 = true :=
  numericM023 Numeric.ok_04_023_a4 Numeric.ok_04_023_a3 Numeric.ok_04_023_a2 Numeric.ok_04_023_a1

theorem spanM04V016 : Segment data04 dataPacked04 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean04_016)
  (single mean04_017))
  (join 18 1 1
  (single mean04_018)
  (single mean04_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean04_020)
  (single mean04_021))
  (join 22 1 1
  (single mean04_022)
  (single mean04_023))))

private theorem mean04_024 : tested data04 dataPacked04 false 24 = true :=
  numericM024 Numeric.ok_04_024_a4 Numeric.ok_04_024_a3 Numeric.ok_04_024_a2 Numeric.ok_04_024_a1
private theorem mean04_025 : tested data04 dataPacked04 false 25 = true :=
  numericM025 Numeric.ok_04_025_a4 Numeric.ok_04_025_a3 Numeric.ok_04_025_a2 Numeric.ok_04_025_a1
private theorem mean04_026 : tested data04 dataPacked04 false 26 = true :=
  numericM026 Numeric.ok_04_026_a4 Numeric.ok_04_026_a3 Numeric.ok_04_026_a2 Numeric.ok_04_026_a1
private theorem mean04_027 : tested data04 dataPacked04 false 27 = true :=
  numericM027 Numeric.ok_04_027_a4 Numeric.ok_04_027_a3 Numeric.ok_04_027_a2 Numeric.ok_04_027_a1
private theorem mean04_028 : tested data04 dataPacked04 false 28 = true :=
  numericM028 Numeric.ok_04_028_a4 Numeric.ok_04_028_a3 Numeric.ok_04_028_a2 Numeric.ok_04_028_a1
private theorem mean04_029 : tested data04 dataPacked04 false 29 = true :=
  numericM029 Numeric.ok_04_029_a4 Numeric.ok_04_029_a3 Numeric.ok_04_029_a2 Numeric.ok_04_029_a1
private theorem mean04_030 : tested data04 dataPacked04 false 30 = true :=
  numericM030 Numeric.ok_04_030_a4 Numeric.ok_04_030_a3 Numeric.ok_04_030_a2 Numeric.ok_04_030_a1
private theorem mean04_031 : tested data04 dataPacked04 false 31 = true :=
  numericM031 Numeric.ok_04_031_a4 Numeric.ok_04_031_a3 Numeric.ok_04_031_a2 Numeric.ok_04_031_a1

theorem spanM04V024 : Segment data04 dataPacked04 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean04_024)
  (single mean04_025))
  (join 26 1 1
  (single mean04_026)
  (single mean04_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean04_028)
  (single mean04_029))
  (join 30 1 1
  (single mean04_030)
  (single mean04_031))))

private theorem mean04_032 : tested data04 dataPacked04 false 32 = true :=
  numericM032 Numeric.ok_04_032_a4 Numeric.ok_04_032_a3 Numeric.ok_04_032_a2 Numeric.ok_04_032_a1
private theorem mean04_033 : tested data04 dataPacked04 false 33 = true :=
  numericM033 Numeric.ok_04_033_a4 Numeric.ok_04_033_a3 Numeric.ok_04_033_a2 Numeric.ok_04_033_a1
private theorem mean04_034 : tested data04 dataPacked04 false 34 = true :=
  numericM034 Numeric.ok_04_034_a4 Numeric.ok_04_034_a3 Numeric.ok_04_034_a2 Numeric.ok_04_034_a1
private theorem mean04_035 : tested data04 dataPacked04 false 35 = true :=
  numericM035 Numeric.ok_04_035_a4 Numeric.ok_04_035_a3 Numeric.ok_04_035_a2 Numeric.ok_04_035_a1
private theorem mean04_036 : tested data04 dataPacked04 false 36 = true :=
  numericM036 Numeric.ok_04_036_a4 Numeric.ok_04_036_a3 Numeric.ok_04_036_a2 Numeric.ok_04_036_a1
private theorem mean04_037 : tested data04 dataPacked04 false 37 = true :=
  numericM037 Numeric.ok_04_037_a4 Numeric.ok_04_037_a3 Numeric.ok_04_037_a2 Numeric.ok_04_037_a1
private theorem mean04_038 : tested data04 dataPacked04 false 38 = true :=
  numericM038 Numeric.ok_04_038_a4 Numeric.ok_04_038_a3 Numeric.ok_04_038_a2 Numeric.ok_04_038_a1
private theorem mean04_039 : tested data04 dataPacked04 false 39 = true :=
  numericM039 Numeric.ok_04_039_a4 Numeric.ok_04_039_a3 Numeric.ok_04_039_a2 Numeric.ok_04_039_a1

theorem spanM04V032 : Segment data04 dataPacked04 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean04_032)
  (single mean04_033))
  (join 34 1 1
  (single mean04_034)
  (single mean04_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean04_036)
  (single mean04_037))
  (join 38 1 1
  (single mean04_038)
  (single mean04_039))))

private theorem mean04_040 : tested data04 dataPacked04 false 40 = true :=
  numericM040 Numeric.ok_04_040_a4 Numeric.ok_04_040_a3 Numeric.ok_04_040_a2 Numeric.ok_04_040_a1
private theorem mean04_041 : tested data04 dataPacked04 false 41 = true :=
  numericM041 Numeric.ok_04_041_a4 Numeric.ok_04_041_a3 Numeric.ok_04_041_a2 Numeric.ok_04_041_a1
private theorem mean04_042 : tested data04 dataPacked04 false 42 = true :=
  numericM042 Numeric.ok_04_042_a4 Numeric.ok_04_042_a3 Numeric.ok_04_042_a2 Numeric.ok_04_042_a1
private theorem mean04_043 : tested data04 dataPacked04 false 43 = true :=
  numericM043 Numeric.ok_04_043_a4 Numeric.ok_04_043_a3 Numeric.ok_04_043_a2 Numeric.ok_04_043_a1
private theorem mean04_044 : tested data04 dataPacked04 false 44 = true :=
  numericM044 Numeric.ok_04_044_a4 Numeric.ok_04_044_a3 Numeric.ok_04_044_a2 Numeric.ok_04_044_a1
private theorem mean04_045 : tested data04 dataPacked04 false 45 = true :=
  numericM045 Numeric.ok_04_045_a4 Numeric.ok_04_045_a3 Numeric.ok_04_045_a2 Numeric.ok_04_045_a1
private theorem mean04_046 : tested data04 dataPacked04 false 46 = true :=
  numericM046 Numeric.ok_04_046_a4 Numeric.ok_04_046_a3 Numeric.ok_04_046_a2 Numeric.ok_04_046_a1
private theorem mean04_047 : tested data04 dataPacked04 false 47 = true :=
  numericM047 Numeric.ok_04_047_a4 Numeric.ok_04_047_a3 Numeric.ok_04_047_a2 Numeric.ok_04_047_a1

theorem spanM04V040 : Segment data04 dataPacked04 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean04_040)
  (single mean04_041))
  (join 42 1 1
  (single mean04_042)
  (single mean04_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean04_044)
  (single mean04_045))
  (join 46 1 1
  (single mean04_046)
  (single mean04_047))))

private theorem mean04_048 : tested data04 dataPacked04 false 48 = true :=
  numericM048 Numeric.ok_04_048_a4 Numeric.ok_04_048_a3 Numeric.ok_04_048_a2 Numeric.ok_04_048_a1
private theorem mean04_049 : tested data04 dataPacked04 false 49 = true :=
  numericM049 Numeric.ok_04_049_a4 Numeric.ok_04_049_a3 Numeric.ok_04_049_a2 Numeric.ok_04_049_a1
private theorem mean04_050 : tested data04 dataPacked04 false 50 = true :=
  numericM050 Numeric.ok_04_050_a4 Numeric.ok_04_050_a3 Numeric.ok_04_050_a2 Numeric.ok_04_050_a1
private theorem mean04_051 : tested data04 dataPacked04 false 51 = true :=
  numericM051 Numeric.ok_04_051_a4 Numeric.ok_04_051_a3 Numeric.ok_04_051_a2 Numeric.ok_04_051_a1
private theorem mean04_052 : tested data04 dataPacked04 false 52 = true :=
  numericM052 Numeric.ok_04_052_a4 Numeric.ok_04_052_a3 Numeric.ok_04_052_a2 Numeric.ok_04_052_a1
private theorem mean04_053 : tested data04 dataPacked04 false 53 = true :=
  numericM053 Numeric.ok_04_053_a4 Numeric.ok_04_053_a3 Numeric.ok_04_053_a2 Numeric.ok_04_053_a1
private theorem mean04_054 : tested data04 dataPacked04 false 54 = true :=
  numericM054 Numeric.ok_04_054_a4 Numeric.ok_04_054_a3 Numeric.ok_04_054_a2 Numeric.ok_04_054_a1
private theorem mean04_055 : tested data04 dataPacked04 false 55 = true :=
  numericM055 Numeric.ok_04_055_a4 Numeric.ok_04_055_a3 Numeric.ok_04_055_a2 Numeric.ok_04_055_a1

theorem spanM04V048 : Segment data04 dataPacked04 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean04_048)
  (single mean04_049))
  (join 50 1 1
  (single mean04_050)
  (single mean04_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean04_052)
  (single mean04_053))
  (join 54 1 1
  (single mean04_054)
  (single mean04_055))))

private theorem mean04_056 : tested data04 dataPacked04 false 56 = true :=
  numericM056 Numeric.ok_04_056_a4 Numeric.ok_04_056_a3 Numeric.ok_04_056_a2 Numeric.ok_04_056_a1
private theorem mean04_057 : tested data04 dataPacked04 false 57 = true :=
  numericM057 Numeric.ok_04_057_a4 Numeric.ok_04_057_a3 Numeric.ok_04_057_a2 Numeric.ok_04_057_a1
private theorem mean04_058 : tested data04 dataPacked04 false 58 = true :=
  numericM058 Numeric.ok_04_058_a4 Numeric.ok_04_058_a3 Numeric.ok_04_058_a2 Numeric.ok_04_058_a1
private theorem mean04_059 : tested data04 dataPacked04 false 59 = true :=
  numericM059 Numeric.ok_04_059_a4 Numeric.ok_04_059_a3 Numeric.ok_04_059_a2 Numeric.ok_04_059_a1
private theorem mean04_060 : tested data04 dataPacked04 false 60 = true :=
  numericM060 Numeric.ok_04_060_a4 Numeric.ok_04_060_a3 Numeric.ok_04_060_a2 Numeric.ok_04_060_a1
private theorem mean04_061 : tested data04 dataPacked04 false 61 = true :=
  numericM061 Numeric.ok_04_061_a4 Numeric.ok_04_061_a3 Numeric.ok_04_061_a2 Numeric.ok_04_061_a1
private theorem mean04_062 : tested data04 dataPacked04 false 62 = true :=
  numericM062 Numeric.ok_04_062_a4 Numeric.ok_04_062_a3 Numeric.ok_04_062_a2 Numeric.ok_04_062_a1
private theorem mean04_063 : tested data04 dataPacked04 false 63 = true :=
  numericM063 Numeric.ok_04_063_a4 Numeric.ok_04_063_a3 Numeric.ok_04_063_a2 Numeric.ok_04_063_a1

theorem spanM04V056 : Segment data04 dataPacked04 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean04_056)
  (single mean04_057))
  (join 58 1 1
  (single mean04_058)
  (single mean04_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean04_060)
  (single mean04_061))
  (join 62 1 1
  (single mean04_062)
  (single mean04_063))))

private theorem mean04_064 : tested data04 dataPacked04 false 64 = true :=
  numericM064 Numeric.ok_04_064_a4 Numeric.ok_04_064_a3 Numeric.ok_04_064_a2 Numeric.ok_04_064_a1
private theorem mean04_065 : tested data04 dataPacked04 false 65 = true :=
  numericM065 Numeric.ok_04_065_a4 Numeric.ok_04_065_a3 Numeric.ok_04_065_a2 Numeric.ok_04_065_a1
private theorem mean04_066 : tested data04 dataPacked04 false 66 = true :=
  numericM066 Numeric.ok_04_066_a4 Numeric.ok_04_066_a3 Numeric.ok_04_066_a2 Numeric.ok_04_066_a1
private theorem mean04_067 : tested data04 dataPacked04 false 67 = true :=
  numericM067 Numeric.ok_04_067_a4 Numeric.ok_04_067_a3 Numeric.ok_04_067_a2 Numeric.ok_04_067_a1
private theorem mean04_068 : tested data04 dataPacked04 false 68 = true :=
  numericM068 Numeric.ok_04_068_a4 Numeric.ok_04_068_a3 Numeric.ok_04_068_a2 Numeric.ok_04_068_a1
private theorem mean04_069 : tested data04 dataPacked04 false 69 = true :=
  numericM069 Numeric.ok_04_069_a4 Numeric.ok_04_069_a3 Numeric.ok_04_069_a2 Numeric.ok_04_069_a1
private theorem mean04_070 : tested data04 dataPacked04 false 70 = true :=
  numericM070 Numeric.ok_04_070_a4 Numeric.ok_04_070_a3 Numeric.ok_04_070_a2 Numeric.ok_04_070_a1
private theorem mean04_071 : tested data04 dataPacked04 false 71 = true :=
  numericM071 Numeric.ok_04_071_a4 Numeric.ok_04_071_a3 Numeric.ok_04_071_a2 Numeric.ok_04_071_a1

theorem spanM04V064 : Segment data04 dataPacked04 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean04_064)
  (single mean04_065))
  (join 66 1 1
  (single mean04_066)
  (single mean04_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean04_068)
  (single mean04_069))
  (join 70 1 1
  (single mean04_070)
  (single mean04_071))))

private theorem mean04_072 : tested data04 dataPacked04 false 72 = true :=
  numericM072 Numeric.ok_04_072_a4 Numeric.ok_04_072_a3 Numeric.ok_04_072_a2 Numeric.ok_04_072_a1
private theorem mean04_073 : tested data04 dataPacked04 false 73 = true :=
  numericM073 Numeric.ok_04_073_a4 Numeric.ok_04_073_a3 Numeric.ok_04_073_a2 Numeric.ok_04_073_a1
private theorem mean04_074 : tested data04 dataPacked04 false 74 = true :=
  numericM074 Numeric.ok_04_074_a4 Numeric.ok_04_074_a3 Numeric.ok_04_074_a2 Numeric.ok_04_074_a1
private theorem mean04_075 : tested data04 dataPacked04 false 75 = true :=
  numericM075 Numeric.ok_04_075_a4 Numeric.ok_04_075_a3 Numeric.ok_04_075_a2 Numeric.ok_04_075_a1
private theorem mean04_076 : tested data04 dataPacked04 false 76 = true :=
  numericM076 Numeric.ok_04_076_a4 Numeric.ok_04_076_a3 Numeric.ok_04_076_a2 Numeric.ok_04_076_a1
private theorem mean04_077 : tested data04 dataPacked04 false 77 = true :=
  numericM077 Numeric.ok_04_077_a4 Numeric.ok_04_077_a3 Numeric.ok_04_077_a2 Numeric.ok_04_077_a1
private theorem mean04_078 : tested data04 dataPacked04 false 78 = true :=
  numericM078 Numeric.ok_04_078_a4 Numeric.ok_04_078_a3 Numeric.ok_04_078_a2 Numeric.ok_04_078_a1
private theorem mean04_079 : tested data04 dataPacked04 false 79 = true :=
  numericM079 Numeric.ok_04_079_a4 Numeric.ok_04_079_a3 Numeric.ok_04_079_a2 Numeric.ok_04_079_a1

theorem spanM04V072 : Segment data04 dataPacked04 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean04_072)
  (single mean04_073))
  (join 74 1 1
  (single mean04_074)
  (single mean04_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean04_076)
  (single mean04_077))
  (join 78 1 1
  (single mean04_078)
  (single mean04_079))))

private theorem mean04_080 : tested data04 dataPacked04 false 80 = true :=
  numericM080 Numeric.ok_04_080_a4 Numeric.ok_04_080_a3 Numeric.ok_04_080_a2 Numeric.ok_04_080_a1
private theorem mean04_081 : tested data04 dataPacked04 false 81 = true :=
  numericM081 Numeric.ok_04_081_a4 Numeric.ok_04_081_a3 Numeric.ok_04_081_a2 Numeric.ok_04_081_a1
private theorem mean04_082 : tested data04 dataPacked04 false 82 = true :=
  numericM082 Numeric.ok_04_082_a4 Numeric.ok_04_082_a3 Numeric.ok_04_082_a2 Numeric.ok_04_082_a1
private theorem mean04_083 : tested data04 dataPacked04 false 83 = true :=
  numericM083 Numeric.ok_04_083_a4 Numeric.ok_04_083_a3 Numeric.ok_04_083_a2 Numeric.ok_04_083_a1
private theorem mean04_084 : tested data04 dataPacked04 false 84 = true :=
  numericM084 Numeric.ok_04_084_a4 Numeric.ok_04_084_a3 Numeric.ok_04_084_a2 Numeric.ok_04_084_a1
private theorem mean04_085 : tested data04 dataPacked04 false 85 = true :=
  numericM085 Numeric.ok_04_085_a4 Numeric.ok_04_085_a3 Numeric.ok_04_085_a2 Numeric.ok_04_085_a1
private theorem mean04_086 : tested data04 dataPacked04 false 86 = true :=
  numericM086 Numeric.ok_04_086_a4 Numeric.ok_04_086_a3 Numeric.ok_04_086_a2 Numeric.ok_04_086_a1
private theorem mean04_087 : tested data04 dataPacked04 false 87 = true :=
  numericM087 Numeric.ok_04_087_a4 Numeric.ok_04_087_a3 Numeric.ok_04_087_a2 Numeric.ok_04_087_a1

theorem spanM04V080 : Segment data04 dataPacked04 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean04_080)
  (single mean04_081))
  (join 82 1 1
  (single mean04_082)
  (single mean04_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean04_084)
  (single mean04_085))
  (join 86 1 1
  (single mean04_086)
  (single mean04_087))))

private theorem mean04_088 : tested data04 dataPacked04 false 88 = true :=
  numericM088 Numeric.ok_04_088_a4 Numeric.ok_04_088_a3 Numeric.ok_04_088_a2 Numeric.ok_04_088_a1
private theorem mean04_089 : tested data04 dataPacked04 false 89 = true :=
  numericM089 Numeric.ok_04_089_a4 Numeric.ok_04_089_a3 Numeric.ok_04_089_a2 Numeric.ok_04_089_a1
private theorem mean04_090 : tested data04 dataPacked04 false 90 = true :=
  numericM090 Numeric.ok_04_090_a4 Numeric.ok_04_090_a3 Numeric.ok_04_090_a2 Numeric.ok_04_090_a1
private theorem mean04_091 : tested data04 dataPacked04 false 91 = true :=
  numericM091 Numeric.ok_04_091_a4 Numeric.ok_04_091_a3 Numeric.ok_04_091_a2 Numeric.ok_04_091_a1
private theorem mean04_092 : tested data04 dataPacked04 false 92 = true :=
  numericM092 Numeric.ok_04_092_a4 Numeric.ok_04_092_a3 Numeric.ok_04_092_a2 Numeric.ok_04_092_a1
private theorem mean04_093 : tested data04 dataPacked04 false 93 = true :=
  numericM093 Numeric.ok_04_093_a4 Numeric.ok_04_093_a3 Numeric.ok_04_093_a2 Numeric.ok_04_093_a1
private theorem mean04_094 : tested data04 dataPacked04 false 94 = true :=
  numericM094 Numeric.ok_04_094_a4 Numeric.ok_04_094_a3 Numeric.ok_04_094_a2 Numeric.ok_04_094_a1
private theorem mean04_095 : tested data04 dataPacked04 false 95 = true :=
  numericM095 Numeric.ok_04_095_a4 Numeric.ok_04_095_a3 Numeric.ok_04_095_a2 Numeric.ok_04_095_a1

theorem spanM04V088 : Segment data04 dataPacked04 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean04_088)
  (single mean04_089))
  (join 90 1 1
  (single mean04_090)
  (single mean04_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean04_092)
  (single mean04_093))
  (join 94 1 1
  (single mean04_094)
  (single mean04_095))))

private theorem mean04_096 : tested data04 dataPacked04 false 96 = true :=
  numericM096 Numeric.ok_04_096_a4 Numeric.ok_04_096_a3 Numeric.ok_04_096_a2 Numeric.ok_04_096_a1
private theorem mean04_097 : tested data04 dataPacked04 false 97 = true :=
  numericM097 Numeric.ok_04_097_a4 Numeric.ok_04_097_a3 Numeric.ok_04_097_a2 Numeric.ok_04_097_a1
private theorem mean04_098 : tested data04 dataPacked04 false 98 = true :=
  numericM098 Numeric.ok_04_098_a4 Numeric.ok_04_098_a3 Numeric.ok_04_098_a2 Numeric.ok_04_098_a1
private theorem mean04_099 : tested data04 dataPacked04 false 99 = true :=
  numericM099 Numeric.ok_04_099_a4 Numeric.ok_04_099_a3 Numeric.ok_04_099_a2 Numeric.ok_04_099_a1
private theorem mean04_100 : tested data04 dataPacked04 false 100 = true :=
  numericM100 Numeric.ok_04_100_a4 Numeric.ok_04_100_a3 Numeric.ok_04_100_a2 Numeric.ok_04_100_b4 Numeric.ok_04_100_b3 Numeric.ok_04_100_b2
private theorem mean04_101 : tested data04 dataPacked04 false 101 = true :=
  numericM101 Numeric.ok_04_101_a4 Numeric.ok_04_101_a3 Numeric.ok_04_101_a2 Numeric.ok_04_101_b4 Numeric.ok_04_101_b3 Numeric.ok_04_101_b2
private theorem mean04_102 : tested data04 dataPacked04 false 102 = true :=
  numericM102 Numeric.ok_04_102_a4 Numeric.ok_04_102_a3 Numeric.ok_04_102_a2 Numeric.ok_04_102_b4 Numeric.ok_04_102_b3 Numeric.ok_04_102_b2
private theorem mean04_103 : tested data04 dataPacked04 false 103 = true :=
  numericM103 Numeric.ok_04_103_a4 Numeric.ok_04_103_a3 Numeric.ok_04_103_a2 Numeric.ok_04_103_b4 Numeric.ok_04_103_b3 Numeric.ok_04_103_b2

theorem spanM04V096 : Segment data04 dataPacked04 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean04_096)
  (single mean04_097))
  (join 98 1 1
  (single mean04_098)
  (single mean04_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean04_100)
  (single mean04_101))
  (join 102 1 1
  (single mean04_102)
  (single mean04_103))))

private theorem mean04_104 : tested data04 dataPacked04 false 104 = true :=
  numericM104 Numeric.ok_04_104_a4 Numeric.ok_04_104_a3 Numeric.ok_04_104_a2 Numeric.ok_04_104_b4 Numeric.ok_04_104_b3 Numeric.ok_04_104_b2
private theorem mean04_105 : tested data04 dataPacked04 false 105 = true :=
  numericM105 Numeric.ok_04_105_a4 Numeric.ok_04_105_a3 Numeric.ok_04_105_a2 Numeric.ok_04_105_b4 Numeric.ok_04_105_b3 Numeric.ok_04_105_b2
private theorem mean04_106 : tested data04 dataPacked04 false 106 = true :=
  numericM106 Numeric.ok_04_106_a4 Numeric.ok_04_106_a3 Numeric.ok_04_106_a2 Numeric.ok_04_106_b4 Numeric.ok_04_106_b3 Numeric.ok_04_106_b2
private theorem mean04_107 : tested data04 dataPacked04 false 107 = true :=
  numericM107 Numeric.ok_04_107_a4 Numeric.ok_04_107_a3 Numeric.ok_04_107_a2 Numeric.ok_04_107_b4 Numeric.ok_04_107_b3 Numeric.ok_04_107_b2
private theorem mean04_108 : tested data04 dataPacked04 false 108 = true :=
  numericM108 Numeric.ok_04_108_a4 Numeric.ok_04_108_a3 Numeric.ok_04_108_a2 Numeric.ok_04_108_b4 Numeric.ok_04_108_b3 Numeric.ok_04_108_b2
private theorem mean04_109 : tested data04 dataPacked04 false 109 = true :=
  numericM109 Numeric.ok_04_109_a4 Numeric.ok_04_109_a3 Numeric.ok_04_109_a2 Numeric.ok_04_109_b4 Numeric.ok_04_109_b3 Numeric.ok_04_109_b2
private theorem mean04_110 : tested data04 dataPacked04 false 110 = true :=
  numericM110 Numeric.ok_04_110_a4 Numeric.ok_04_110_a3 Numeric.ok_04_110_a2 Numeric.ok_04_110_b4 Numeric.ok_04_110_b3 Numeric.ok_04_110_b2
private theorem mean04_111 : tested data04 dataPacked04 false 111 = true :=
  numericM111 Numeric.ok_04_111_a4 Numeric.ok_04_111_a3 Numeric.ok_04_111_a2 Numeric.ok_04_111_b4 Numeric.ok_04_111_b3 Numeric.ok_04_111_b2

theorem spanM04V104 : Segment data04 dataPacked04 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean04_104)
  (single mean04_105))
  (join 106 1 1
  (single mean04_106)
  (single mean04_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean04_108)
  (single mean04_109))
  (join 110 1 1
  (single mean04_110)
  (single mean04_111))))

private theorem mean04_112 : tested data04 dataPacked04 false 112 = true :=
  numericM112 Numeric.ok_04_112_a4 Numeric.ok_04_112_a3 Numeric.ok_04_112_a2 Numeric.ok_04_112_b4 Numeric.ok_04_112_b3 Numeric.ok_04_112_b2
private theorem mean04_113 : tested data04 dataPacked04 false 113 = true :=
  numericM113 Numeric.ok_04_113_a4 Numeric.ok_04_113_a3 Numeric.ok_04_113_a2 Numeric.ok_04_113_b4 Numeric.ok_04_113_b3 Numeric.ok_04_113_b2
private theorem mean04_114 : tested data04 dataPacked04 false 114 = true :=
  numericM114 Numeric.ok_04_114_a4 Numeric.ok_04_114_a3 Numeric.ok_04_114_a2 Numeric.ok_04_114_b4 Numeric.ok_04_114_b3 Numeric.ok_04_114_b2
private theorem mean04_115 : tested data04 dataPacked04 false 115 = true :=
  numericM115 Numeric.ok_04_115_a4 Numeric.ok_04_115_a3 Numeric.ok_04_115_a2 Numeric.ok_04_115_b4 Numeric.ok_04_115_b3 Numeric.ok_04_115_b2
private theorem mean04_116 : tested data04 dataPacked04 false 116 = true :=
  numericM116 Numeric.ok_04_116_a4 Numeric.ok_04_116_a3 Numeric.ok_04_116_a2 Numeric.ok_04_116_b4 Numeric.ok_04_116_b3 Numeric.ok_04_116_b2
private theorem mean04_117 : tested data04 dataPacked04 false 117 = true :=
  numericM117 Numeric.ok_04_117_a4 Numeric.ok_04_117_a3 Numeric.ok_04_117_a2 Numeric.ok_04_117_b4 Numeric.ok_04_117_b3 Numeric.ok_04_117_b2
private theorem mean04_118 : tested data04 dataPacked04 false 118 = true :=
  numericM118 Numeric.ok_04_118_a4 Numeric.ok_04_118_a3 Numeric.ok_04_118_a2 Numeric.ok_04_118_b4 Numeric.ok_04_118_b3 Numeric.ok_04_118_b2
private theorem mean04_119 : tested data04 dataPacked04 false 119 = true :=
  numericM119 Numeric.ok_04_119_a4 Numeric.ok_04_119_a3 Numeric.ok_04_119_a2 Numeric.ok_04_119_b4 Numeric.ok_04_119_b3 Numeric.ok_04_119_b2

theorem spanM04V112 : Segment data04 dataPacked04 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean04_112)
  (single mean04_113))
  (join 114 1 1
  (single mean04_114)
  (single mean04_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean04_116)
  (single mean04_117))
  (join 118 1 1
  (single mean04_118)
  (single mean04_119))))

private theorem mean04_120 : tested data04 dataPacked04 false 120 = true :=
  numericM120 Numeric.ok_04_120_a4 Numeric.ok_04_120_a3 Numeric.ok_04_120_a2 Numeric.ok_04_120_b4 Numeric.ok_04_120_b3 Numeric.ok_04_120_b2
private theorem mean04_121 : tested data04 dataPacked04 false 121 = true :=
  numericM121 Numeric.ok_04_121_a4 Numeric.ok_04_121_a3 Numeric.ok_04_121_a2 Numeric.ok_04_121_b4 Numeric.ok_04_121_b3 Numeric.ok_04_121_b2
private theorem mean04_122 : tested data04 dataPacked04 false 122 = true :=
  numericM122 Numeric.ok_04_122_a4 Numeric.ok_04_122_a3 Numeric.ok_04_122_a2 Numeric.ok_04_122_b4 Numeric.ok_04_122_b3 Numeric.ok_04_122_b2
private theorem mean04_123 : tested data04 dataPacked04 false 123 = true :=
  numericM123 Numeric.ok_04_123_a4 Numeric.ok_04_123_a3 Numeric.ok_04_123_a2 Numeric.ok_04_123_b4 Numeric.ok_04_123_b3 Numeric.ok_04_123_b2
private theorem mean04_124 : tested data04 dataPacked04 false 124 = true :=
  numericM124 Numeric.ok_04_124_a4 Numeric.ok_04_124_a3 Numeric.ok_04_124_a2 Numeric.ok_04_124_b4 Numeric.ok_04_124_b3 Numeric.ok_04_124_b2
private theorem mean04_125 : tested data04 dataPacked04 false 125 = true :=
  numericM125 Numeric.ok_04_125_a4 Numeric.ok_04_125_a3 Numeric.ok_04_125_a2 Numeric.ok_04_125_b4 Numeric.ok_04_125_b3 Numeric.ok_04_125_b2
private theorem mean04_126 : tested data04 dataPacked04 false 126 = true :=
  numericM126 Numeric.ok_04_126_a4 Numeric.ok_04_126_a3 Numeric.ok_04_126_a2 Numeric.ok_04_126_b4 Numeric.ok_04_126_b3 Numeric.ok_04_126_b2
private theorem mean04_127 : tested data04 dataPacked04 false 127 = true :=
  numericM127 Numeric.ok_04_127_a4 Numeric.ok_04_127_a3 Numeric.ok_04_127_a2 Numeric.ok_04_127_b4 Numeric.ok_04_127_b3 Numeric.ok_04_127_b2

theorem spanM04V120 : Segment data04 dataPacked04 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean04_120)
  (single mean04_121))
  (join 122 1 1
  (single mean04_122)
  (single mean04_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean04_124)
  (single mean04_125))
  (join 126 1 1
  (single mean04_126)
  (single mean04_127))))

private theorem mean04_128 : tested data04 dataPacked04 false 128 = true :=
  numericM128 Numeric.ok_04_128_a4 Numeric.ok_04_128_a3 Numeric.ok_04_128_a2 Numeric.ok_04_128_b4 Numeric.ok_04_128_b3 Numeric.ok_04_128_b2
private theorem mean04_129 : tested data04 dataPacked04 false 129 = true :=
  numericM129 Numeric.ok_04_129_a4 Numeric.ok_04_129_a3 Numeric.ok_04_129_a2 Numeric.ok_04_129_b4 Numeric.ok_04_129_b3 Numeric.ok_04_129_b2
private theorem mean04_130 : tested data04 dataPacked04 false 130 = true :=
  numericM130 Numeric.ok_04_130_a4 Numeric.ok_04_130_a3 Numeric.ok_04_130_a2 Numeric.ok_04_130_b4 Numeric.ok_04_130_b3 Numeric.ok_04_130_b2
private theorem mean04_131 : tested data04 dataPacked04 false 131 = true :=
  numericM131 Numeric.ok_04_131_a4 Numeric.ok_04_131_a3 Numeric.ok_04_131_a2 Numeric.ok_04_131_b4 Numeric.ok_04_131_b3 Numeric.ok_04_131_b2
private theorem mean04_132 : tested data04 dataPacked04 false 132 = true :=
  numericM132 Numeric.ok_04_132_a4 Numeric.ok_04_132_a3 Numeric.ok_04_132_a2 Numeric.ok_04_132_b4 Numeric.ok_04_132_b3 Numeric.ok_04_132_b2
private theorem mean04_133 : tested data04 dataPacked04 false 133 = true :=
  numericM133 Numeric.ok_04_133_a4 Numeric.ok_04_133_a3 Numeric.ok_04_133_a2 Numeric.ok_04_133_b4 Numeric.ok_04_133_b3 Numeric.ok_04_133_b2
private theorem mean04_134 : tested data04 dataPacked04 false 134 = true :=
  numericM134 Numeric.ok_04_134_a4 Numeric.ok_04_134_a3 Numeric.ok_04_134_a2 Numeric.ok_04_134_b4 Numeric.ok_04_134_b3 Numeric.ok_04_134_b2
private theorem mean04_135 : tested data04 dataPacked04 false 135 = true :=
  numericM135 Numeric.ok_04_135_a4 Numeric.ok_04_135_a3 Numeric.ok_04_135_a2 Numeric.ok_04_135_b4 Numeric.ok_04_135_b3 Numeric.ok_04_135_b2

theorem spanM04V128 : Segment data04 dataPacked04 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean04_128)
  (single mean04_129))
  (join 130 1 1
  (single mean04_130)
  (single mean04_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean04_132)
  (single mean04_133))
  (join 134 1 1
  (single mean04_134)
  (single mean04_135))))

private theorem mean04_136 : tested data04 dataPacked04 false 136 = true :=
  numericM136 Numeric.ok_04_136_a4 Numeric.ok_04_136_a3 Numeric.ok_04_136_a2 Numeric.ok_04_136_b4 Numeric.ok_04_136_b3 Numeric.ok_04_136_b2
private theorem mean04_137 : tested data04 dataPacked04 false 137 = true :=
  numericM137 Numeric.ok_04_137_a4 Numeric.ok_04_137_a3 Numeric.ok_04_137_a2 Numeric.ok_04_137_b4 Numeric.ok_04_137_b3 Numeric.ok_04_137_b2
private theorem mean04_138 : tested data04 dataPacked04 false 138 = true :=
  numericM138 Numeric.ok_04_138_a4 Numeric.ok_04_138_a3 Numeric.ok_04_138_a2 Numeric.ok_04_138_b4 Numeric.ok_04_138_b3 Numeric.ok_04_138_b2
private theorem mean04_139 : tested data04 dataPacked04 false 139 = true :=
  numericM139 Numeric.ok_04_139_a4 Numeric.ok_04_139_a3 Numeric.ok_04_139_a2 Numeric.ok_04_139_b4 Numeric.ok_04_139_b3 Numeric.ok_04_139_b2
private theorem mean04_140 : tested data04 dataPacked04 false 140 = true :=
  numericM140 Numeric.ok_04_140_a4 Numeric.ok_04_140_a3 Numeric.ok_04_140_a2 Numeric.ok_04_140_b4 Numeric.ok_04_140_b3 Numeric.ok_04_140_b2

theorem spanM04V136 : Segment data04 dataPacked04 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean04_136)
  (single mean04_137))
  (join 138 1 2
  (single mean04_138)
  (join 139 1 1
  (single mean04_139)
  (single mean04_140))))


end Reservations.Exterior.CertKernel.Mixed
