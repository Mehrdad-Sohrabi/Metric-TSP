import Reservations.MixVerify06
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M06V000
import Reservations.NumericMix.M06V008
import Reservations.NumericMix.M06V016
import Reservations.NumericMix.M06V024
import Reservations.NumericMix.M06V032
import Reservations.NumericMix.M06V040
import Reservations.NumericMix.M06V048
import Reservations.NumericMix.M06V056
import Reservations.NumericMix.M06V064
import Reservations.NumericMix.M06V072
import Reservations.NumericMix.M06V096
import Reservations.NumericMix.M06V104
import Reservations.NumericMix.M06V112
import Reservations.NumericMix.M06V120
import Reservations.NumericMix.M06V128
import Reservations.NumericMix.M06V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean06_000 : tested data06 dataPacked06 false 0 = true :=
  numericM000 Numeric.ok_06_000_a4 Numeric.ok_06_000_a3 Numeric.ok_06_000_a2 Numeric.ok_06_000_a1
private theorem mean06_001 : tested data06 dataPacked06 false 1 = true :=
  numericM001 Numeric.ok_06_001_a4 Numeric.ok_06_001_a3 Numeric.ok_06_001_a2 Numeric.ok_06_001_a1
private theorem mean06_002 : tested data06 dataPacked06 false 2 = true :=
  numericM002 Numeric.ok_06_002_a4 Numeric.ok_06_002_a3 Numeric.ok_06_002_a2 Numeric.ok_06_002_a1
private theorem mean06_003 : tested data06 dataPacked06 false 3 = true :=
  numericM003 Numeric.ok_06_003_a4 Numeric.ok_06_003_a3 Numeric.ok_06_003_a2 Numeric.ok_06_003_a1
private theorem mean06_004 : tested data06 dataPacked06 false 4 = true :=
  numericM004 Numeric.ok_06_004_a4 Numeric.ok_06_004_a3 Numeric.ok_06_004_a2 Numeric.ok_06_004_a1
private theorem mean06_005 : tested data06 dataPacked06 false 5 = true :=
  numericM005 Numeric.ok_06_005_a4 Numeric.ok_06_005_a3 Numeric.ok_06_005_a2 Numeric.ok_06_005_a1
private theorem mean06_006 : tested data06 dataPacked06 false 6 = true :=
  numericM006 Numeric.ok_06_006_a4 Numeric.ok_06_006_a3 Numeric.ok_06_006_a2 Numeric.ok_06_006_a1
private theorem mean06_007 : tested data06 dataPacked06 false 7 = true :=
  numericM007 Numeric.ok_06_007_a4 Numeric.ok_06_007_a3 Numeric.ok_06_007_a2 Numeric.ok_06_007_a1

theorem spanM06V000 : Segment data06 dataPacked06 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean06_000)
  (single mean06_001))
  (join 2 1 1
  (single mean06_002)
  (single mean06_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean06_004)
  (single mean06_005))
  (join 6 1 1
  (single mean06_006)
  (single mean06_007))))

private theorem mean06_008 : tested data06 dataPacked06 false 8 = true :=
  numericM008 Numeric.ok_06_008_a4 Numeric.ok_06_008_a3 Numeric.ok_06_008_a2 Numeric.ok_06_008_a1
private theorem mean06_009 : tested data06 dataPacked06 false 9 = true :=
  numericM009 Numeric.ok_06_009_a4 Numeric.ok_06_009_a3 Numeric.ok_06_009_a2 Numeric.ok_06_009_a1
private theorem mean06_010 : tested data06 dataPacked06 false 10 = true :=
  numericM010 Numeric.ok_06_010_a4 Numeric.ok_06_010_a3 Numeric.ok_06_010_a2 Numeric.ok_06_010_a1
private theorem mean06_011 : tested data06 dataPacked06 false 11 = true :=
  numericM011 Numeric.ok_06_011_a4 Numeric.ok_06_011_a3 Numeric.ok_06_011_a2 Numeric.ok_06_011_a1
private theorem mean06_012 : tested data06 dataPacked06 false 12 = true :=
  numericM012 Numeric.ok_06_012_a4 Numeric.ok_06_012_a3 Numeric.ok_06_012_a2 Numeric.ok_06_012_a1
private theorem mean06_013 : tested data06 dataPacked06 false 13 = true :=
  numericM013 Numeric.ok_06_013_a4 Numeric.ok_06_013_a3 Numeric.ok_06_013_a2 Numeric.ok_06_013_a1
private theorem mean06_014 : tested data06 dataPacked06 false 14 = true :=
  numericM014 Numeric.ok_06_014_a4 Numeric.ok_06_014_a3 Numeric.ok_06_014_a2 Numeric.ok_06_014_a1
private theorem mean06_015 : tested data06 dataPacked06 false 15 = true :=
  numericM015 Numeric.ok_06_015_a4 Numeric.ok_06_015_a3 Numeric.ok_06_015_a2 Numeric.ok_06_015_a1

theorem spanM06V008 : Segment data06 dataPacked06 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean06_008)
  (single mean06_009))
  (join 10 1 1
  (single mean06_010)
  (single mean06_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean06_012)
  (single mean06_013))
  (join 14 1 1
  (single mean06_014)
  (single mean06_015))))

private theorem mean06_016 : tested data06 dataPacked06 false 16 = true :=
  numericM016 Numeric.ok_06_016_a4 Numeric.ok_06_016_a3 Numeric.ok_06_016_a2 Numeric.ok_06_016_a1
private theorem mean06_017 : tested data06 dataPacked06 false 17 = true :=
  numericM017 Numeric.ok_06_017_a4 Numeric.ok_06_017_a3 Numeric.ok_06_017_a2 Numeric.ok_06_017_a1
private theorem mean06_018 : tested data06 dataPacked06 false 18 = true :=
  numericM018 Numeric.ok_06_018_a4 Numeric.ok_06_018_a3 Numeric.ok_06_018_a2 Numeric.ok_06_018_a1
private theorem mean06_019 : tested data06 dataPacked06 false 19 = true :=
  numericM019 Numeric.ok_06_019_a4 Numeric.ok_06_019_a3 Numeric.ok_06_019_a2 Numeric.ok_06_019_a1
private theorem mean06_020 : tested data06 dataPacked06 false 20 = true :=
  numericM020 Numeric.ok_06_020_a4 Numeric.ok_06_020_a3 Numeric.ok_06_020_a2 Numeric.ok_06_020_a1
private theorem mean06_021 : tested data06 dataPacked06 false 21 = true :=
  numericM021 Numeric.ok_06_021_a4 Numeric.ok_06_021_a3 Numeric.ok_06_021_a2 Numeric.ok_06_021_a1
private theorem mean06_022 : tested data06 dataPacked06 false 22 = true :=
  numericM022 Numeric.ok_06_022_a4 Numeric.ok_06_022_a3 Numeric.ok_06_022_a2 Numeric.ok_06_022_a1
private theorem mean06_023 : tested data06 dataPacked06 false 23 = true :=
  numericM023 Numeric.ok_06_023_a4 Numeric.ok_06_023_a3 Numeric.ok_06_023_a2 Numeric.ok_06_023_a1

theorem spanM06V016 : Segment data06 dataPacked06 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean06_016)
  (single mean06_017))
  (join 18 1 1
  (single mean06_018)
  (single mean06_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean06_020)
  (single mean06_021))
  (join 22 1 1
  (single mean06_022)
  (single mean06_023))))

private theorem mean06_024 : tested data06 dataPacked06 false 24 = true :=
  numericM024 Numeric.ok_06_024_a4 Numeric.ok_06_024_a3 Numeric.ok_06_024_a2 Numeric.ok_06_024_a1
private theorem mean06_025 : tested data06 dataPacked06 false 25 = true :=
  numericM025 Numeric.ok_06_025_a4 Numeric.ok_06_025_a3 Numeric.ok_06_025_a2 Numeric.ok_06_025_a1
private theorem mean06_026 : tested data06 dataPacked06 false 26 = true :=
  numericM026 Numeric.ok_06_026_a4 Numeric.ok_06_026_a3 Numeric.ok_06_026_a2 Numeric.ok_06_026_a1
private theorem mean06_027 : tested data06 dataPacked06 false 27 = true :=
  numericM027 Numeric.ok_06_027_a4 Numeric.ok_06_027_a3 Numeric.ok_06_027_a2 Numeric.ok_06_027_a1
private theorem mean06_028 : tested data06 dataPacked06 false 28 = true :=
  numericM028 Numeric.ok_06_028_a4 Numeric.ok_06_028_a3 Numeric.ok_06_028_a2 Numeric.ok_06_028_a1
private theorem mean06_029 : tested data06 dataPacked06 false 29 = true :=
  numericM029 Numeric.ok_06_029_a4 Numeric.ok_06_029_a3 Numeric.ok_06_029_a2 Numeric.ok_06_029_a1
private theorem mean06_030 : tested data06 dataPacked06 false 30 = true :=
  numericM030 Numeric.ok_06_030_a4 Numeric.ok_06_030_a3 Numeric.ok_06_030_a2 Numeric.ok_06_030_a1
private theorem mean06_031 : tested data06 dataPacked06 false 31 = true :=
  numericM031 Numeric.ok_06_031_a4 Numeric.ok_06_031_a3 Numeric.ok_06_031_a2 Numeric.ok_06_031_a1

theorem spanM06V024 : Segment data06 dataPacked06 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean06_024)
  (single mean06_025))
  (join 26 1 1
  (single mean06_026)
  (single mean06_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean06_028)
  (single mean06_029))
  (join 30 1 1
  (single mean06_030)
  (single mean06_031))))

private theorem mean06_032 : tested data06 dataPacked06 false 32 = true :=
  numericM032 Numeric.ok_06_032_a4 Numeric.ok_06_032_a3 Numeric.ok_06_032_a2 Numeric.ok_06_032_a1
private theorem mean06_033 : tested data06 dataPacked06 false 33 = true :=
  numericM033 Numeric.ok_06_033_a4 Numeric.ok_06_033_a3 Numeric.ok_06_033_a2 Numeric.ok_06_033_a1
private theorem mean06_034 : tested data06 dataPacked06 false 34 = true :=
  numericM034 Numeric.ok_06_034_a4 Numeric.ok_06_034_a3 Numeric.ok_06_034_a2 Numeric.ok_06_034_a1
private theorem mean06_035 : tested data06 dataPacked06 false 35 = true :=
  numericM035 Numeric.ok_06_035_a4 Numeric.ok_06_035_a3 Numeric.ok_06_035_a2 Numeric.ok_06_035_a1
private theorem mean06_036 : tested data06 dataPacked06 false 36 = true :=
  numericM036 Numeric.ok_06_036_a4 Numeric.ok_06_036_a3 Numeric.ok_06_036_a2 Numeric.ok_06_036_a1
private theorem mean06_037 : tested data06 dataPacked06 false 37 = true :=
  numericM037 Numeric.ok_06_037_a4 Numeric.ok_06_037_a3 Numeric.ok_06_037_a2 Numeric.ok_06_037_a1
private theorem mean06_038 : tested data06 dataPacked06 false 38 = true :=
  numericM038 Numeric.ok_06_038_a4 Numeric.ok_06_038_a3 Numeric.ok_06_038_a2 Numeric.ok_06_038_a1
private theorem mean06_039 : tested data06 dataPacked06 false 39 = true :=
  numericM039 Numeric.ok_06_039_a4 Numeric.ok_06_039_a3 Numeric.ok_06_039_a2 Numeric.ok_06_039_a1

theorem spanM06V032 : Segment data06 dataPacked06 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean06_032)
  (single mean06_033))
  (join 34 1 1
  (single mean06_034)
  (single mean06_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean06_036)
  (single mean06_037))
  (join 38 1 1
  (single mean06_038)
  (single mean06_039))))

private theorem mean06_040 : tested data06 dataPacked06 false 40 = true :=
  numericM040 Numeric.ok_06_040_a4 Numeric.ok_06_040_a3 Numeric.ok_06_040_a2 Numeric.ok_06_040_a1
private theorem mean06_041 : tested data06 dataPacked06 false 41 = true :=
  numericM041 Numeric.ok_06_041_a4 Numeric.ok_06_041_a3 Numeric.ok_06_041_a2 Numeric.ok_06_041_a1
private theorem mean06_042 : tested data06 dataPacked06 false 42 = true :=
  numericM042 Numeric.ok_06_042_a4 Numeric.ok_06_042_a3 Numeric.ok_06_042_a2 Numeric.ok_06_042_a1
private theorem mean06_043 : tested data06 dataPacked06 false 43 = true :=
  numericM043 Numeric.ok_06_043_a4 Numeric.ok_06_043_a3 Numeric.ok_06_043_a2 Numeric.ok_06_043_a1
private theorem mean06_044 : tested data06 dataPacked06 false 44 = true :=
  numericM044 Numeric.ok_06_044_a4 Numeric.ok_06_044_a3 Numeric.ok_06_044_a2 Numeric.ok_06_044_a1
private theorem mean06_045 : tested data06 dataPacked06 false 45 = true :=
  numericM045 Numeric.ok_06_045_a4 Numeric.ok_06_045_a3 Numeric.ok_06_045_a2 Numeric.ok_06_045_a1
private theorem mean06_046 : tested data06 dataPacked06 false 46 = true :=
  numericM046 Numeric.ok_06_046_a4 Numeric.ok_06_046_a3 Numeric.ok_06_046_a2 Numeric.ok_06_046_a1
private theorem mean06_047 : tested data06 dataPacked06 false 47 = true :=
  numericM047 Numeric.ok_06_047_a4 Numeric.ok_06_047_a3 Numeric.ok_06_047_a2 Numeric.ok_06_047_a1

theorem spanM06V040 : Segment data06 dataPacked06 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean06_040)
  (single mean06_041))
  (join 42 1 1
  (single mean06_042)
  (single mean06_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean06_044)
  (single mean06_045))
  (join 46 1 1
  (single mean06_046)
  (single mean06_047))))

private theorem mean06_048 : tested data06 dataPacked06 false 48 = true :=
  numericM048 Numeric.ok_06_048_a4 Numeric.ok_06_048_a3 Numeric.ok_06_048_a2 Numeric.ok_06_048_a1
private theorem mean06_049 : tested data06 dataPacked06 false 49 = true :=
  numericM049 Numeric.ok_06_049_a4 Numeric.ok_06_049_a3 Numeric.ok_06_049_a2 Numeric.ok_06_049_a1
private theorem mean06_050 : tested data06 dataPacked06 false 50 = true :=
  numericM050 Numeric.ok_06_050_a4 Numeric.ok_06_050_a3 Numeric.ok_06_050_a2 Numeric.ok_06_050_a1
private theorem mean06_051 : tested data06 dataPacked06 false 51 = true :=
  numericM051 Numeric.ok_06_051_a4 Numeric.ok_06_051_a3 Numeric.ok_06_051_a2 Numeric.ok_06_051_a1
private theorem mean06_052 : tested data06 dataPacked06 false 52 = true :=
  numericM052 Numeric.ok_06_052_a4 Numeric.ok_06_052_a3 Numeric.ok_06_052_a2 Numeric.ok_06_052_a1
private theorem mean06_053 : tested data06 dataPacked06 false 53 = true :=
  numericM053 Numeric.ok_06_053_a4 Numeric.ok_06_053_a3 Numeric.ok_06_053_a2 Numeric.ok_06_053_a1
private theorem mean06_054 : tested data06 dataPacked06 false 54 = true :=
  numericM054 Numeric.ok_06_054_a4 Numeric.ok_06_054_a3 Numeric.ok_06_054_a2 Numeric.ok_06_054_a1
private theorem mean06_055 : tested data06 dataPacked06 false 55 = true :=
  numericM055 Numeric.ok_06_055_a4 Numeric.ok_06_055_a3 Numeric.ok_06_055_a2 Numeric.ok_06_055_a1

theorem spanM06V048 : Segment data06 dataPacked06 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean06_048)
  (single mean06_049))
  (join 50 1 1
  (single mean06_050)
  (single mean06_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean06_052)
  (single mean06_053))
  (join 54 1 1
  (single mean06_054)
  (single mean06_055))))

private theorem mean06_056 : tested data06 dataPacked06 false 56 = true :=
  numericM056 Numeric.ok_06_056_a4 Numeric.ok_06_056_a3 Numeric.ok_06_056_a2 Numeric.ok_06_056_a1
private theorem mean06_057 : tested data06 dataPacked06 false 57 = true :=
  numericM057 Numeric.ok_06_057_a4 Numeric.ok_06_057_a3 Numeric.ok_06_057_a2 Numeric.ok_06_057_a1
private theorem mean06_058 : tested data06 dataPacked06 false 58 = true :=
  numericM058 Numeric.ok_06_058_a4 Numeric.ok_06_058_a3 Numeric.ok_06_058_a2 Numeric.ok_06_058_a1
private theorem mean06_059 : tested data06 dataPacked06 false 59 = true :=
  numericM059 Numeric.ok_06_059_a4 Numeric.ok_06_059_a3 Numeric.ok_06_059_a2 Numeric.ok_06_059_a1
private theorem mean06_060 : tested data06 dataPacked06 false 60 = true :=
  numericM060 Numeric.ok_06_060_a4 Numeric.ok_06_060_a3 Numeric.ok_06_060_a2 Numeric.ok_06_060_a1
private theorem mean06_061 : tested data06 dataPacked06 false 61 = true :=
  numericM061 Numeric.ok_06_061_a4 Numeric.ok_06_061_a3 Numeric.ok_06_061_a2 Numeric.ok_06_061_a1
private theorem mean06_062 : tested data06 dataPacked06 false 62 = true :=
  numericM062 Numeric.ok_06_062_a4 Numeric.ok_06_062_a3 Numeric.ok_06_062_a2 Numeric.ok_06_062_a1
private theorem mean06_063 : tested data06 dataPacked06 false 63 = true :=
  numericM063 Numeric.ok_06_063_a4 Numeric.ok_06_063_a3 Numeric.ok_06_063_a2 Numeric.ok_06_063_a1

theorem spanM06V056 : Segment data06 dataPacked06 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean06_056)
  (single mean06_057))
  (join 58 1 1
  (single mean06_058)
  (single mean06_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean06_060)
  (single mean06_061))
  (join 62 1 1
  (single mean06_062)
  (single mean06_063))))

private theorem mean06_064 : tested data06 dataPacked06 false 64 = true :=
  numericM064 Numeric.ok_06_064_a4 Numeric.ok_06_064_a3 Numeric.ok_06_064_a2 Numeric.ok_06_064_a1
private theorem mean06_065 : tested data06 dataPacked06 false 65 = true :=
  numericM065 Numeric.ok_06_065_a4 Numeric.ok_06_065_a3 Numeric.ok_06_065_a2 Numeric.ok_06_065_a1
private theorem mean06_066 : tested data06 dataPacked06 false 66 = true :=
  numericM066 Numeric.ok_06_066_a4 Numeric.ok_06_066_a3 Numeric.ok_06_066_a2 Numeric.ok_06_066_a1
private theorem mean06_067 : tested data06 dataPacked06 false 67 = true :=
  numericM067 Numeric.ok_06_067_a4 Numeric.ok_06_067_a3 Numeric.ok_06_067_a2 Numeric.ok_06_067_a1
private theorem mean06_068 : tested data06 dataPacked06 false 68 = true :=
  numericM068 Numeric.ok_06_068_a4 Numeric.ok_06_068_a3 Numeric.ok_06_068_a2 Numeric.ok_06_068_a1
private theorem mean06_069 : tested data06 dataPacked06 false 69 = true :=
  numericM069 Numeric.ok_06_069_a4 Numeric.ok_06_069_a3 Numeric.ok_06_069_a2 Numeric.ok_06_069_a1
private theorem mean06_070 : tested data06 dataPacked06 false 70 = true :=
  numericM070 Numeric.ok_06_070_a4 Numeric.ok_06_070_a3 Numeric.ok_06_070_a2 Numeric.ok_06_070_a1
private theorem mean06_071 : tested data06 dataPacked06 false 71 = true :=
  numericM071 Numeric.ok_06_071_a4 Numeric.ok_06_071_a3 Numeric.ok_06_071_a2 Numeric.ok_06_071_a1

theorem spanM06V064 : Segment data06 dataPacked06 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean06_064)
  (single mean06_065))
  (join 66 1 1
  (single mean06_066)
  (single mean06_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean06_068)
  (single mean06_069))
  (join 70 1 1
  (single mean06_070)
  (single mean06_071))))

private theorem mean06_072 : tested data06 dataPacked06 false 72 = true :=
  numericM072 Numeric.ok_06_072_a4 Numeric.ok_06_072_a3 Numeric.ok_06_072_a2 Numeric.ok_06_072_a1
private theorem mean06_073 : tested data06 dataPacked06 false 73 = true :=
  numericM073 Numeric.ok_06_073_a4 Numeric.ok_06_073_a3 Numeric.ok_06_073_a2 Numeric.ok_06_073_a1
private theorem mean06_074 : tested data06 dataPacked06 false 74 = true :=
  numericM074 Numeric.ok_06_074_a4 Numeric.ok_06_074_a3 Numeric.ok_06_074_a2 Numeric.ok_06_074_a1
private theorem mean06_075 : tested data06 dataPacked06 false 75 = true :=
  numericM075 Numeric.ok_06_075_a4 Numeric.ok_06_075_a3 Numeric.ok_06_075_a2 Numeric.ok_06_075_a1
private theorem mean06_076 : tested data06 dataPacked06 false 76 = true :=
  numericM076 Numeric.ok_06_076_a4 Numeric.ok_06_076_a3 Numeric.ok_06_076_a2 Numeric.ok_06_076_a1
private theorem mean06_077 : tested data06 dataPacked06 false 77 = true :=
  numericM077 Numeric.ok_06_077_a4 Numeric.ok_06_077_a3 Numeric.ok_06_077_a2 Numeric.ok_06_077_a1
private theorem mean06_078 : tested data06 dataPacked06 false 78 = true :=
  numericM078 Numeric.ok_06_078_a4 Numeric.ok_06_078_a3 Numeric.ok_06_078_a2 Numeric.ok_06_078_a1
private theorem mean06_079 : tested data06 dataPacked06 false 79 = true :=
  numericM079 Numeric.ok_06_079_a4 Numeric.ok_06_079_a3 Numeric.ok_06_079_a2 Numeric.ok_06_079_a1

theorem spanM06V072 : Segment data06 dataPacked06 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean06_072)
  (single mean06_073))
  (join 74 1 1
  (single mean06_074)
  (single mean06_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean06_076)
  (single mean06_077))
  (join 78 1 1
  (single mean06_078)
  (single mean06_079))))

private theorem mean06_096 : tested data06 dataPacked06 false 96 = true :=
  numericM096 Numeric.ok_06_096_a4 Numeric.ok_06_096_a3 Numeric.ok_06_096_a2 Numeric.ok_06_096_a1
private theorem mean06_097 : tested data06 dataPacked06 false 97 = true :=
  numericM097 Numeric.ok_06_097_a4 Numeric.ok_06_097_a3 Numeric.ok_06_097_a2 Numeric.ok_06_097_a1
private theorem mean06_098 : tested data06 dataPacked06 false 98 = true :=
  numericM098 Numeric.ok_06_098_a4 Numeric.ok_06_098_a3 Numeric.ok_06_098_a2 Numeric.ok_06_098_a1
private theorem mean06_099 : tested data06 dataPacked06 false 99 = true :=
  numericM099 Numeric.ok_06_099_a4 Numeric.ok_06_099_a3 Numeric.ok_06_099_a2 Numeric.ok_06_099_a1
private theorem mean06_100 : tested data06 dataPacked06 false 100 = true :=
  numericM100 Numeric.ok_06_100_a4 Numeric.ok_06_100_a3 Numeric.ok_06_100_a2 Numeric.ok_06_100_b4 Numeric.ok_06_100_b3 Numeric.ok_06_100_b2
private theorem mean06_101 : tested data06 dataPacked06 false 101 = true :=
  numericM101 Numeric.ok_06_101_a4 Numeric.ok_06_101_a3 Numeric.ok_06_101_a2 Numeric.ok_06_101_b4 Numeric.ok_06_101_b3 Numeric.ok_06_101_b2
private theorem mean06_102 : tested data06 dataPacked06 false 102 = true :=
  numericM102 Numeric.ok_06_102_a4 Numeric.ok_06_102_a3 Numeric.ok_06_102_a2 Numeric.ok_06_102_b4 Numeric.ok_06_102_b3 Numeric.ok_06_102_b2
private theorem mean06_103 : tested data06 dataPacked06 false 103 = true :=
  numericM103 Numeric.ok_06_103_a4 Numeric.ok_06_103_a3 Numeric.ok_06_103_a2 Numeric.ok_06_103_b4 Numeric.ok_06_103_b3 Numeric.ok_06_103_b2

theorem spanM06V096 : Segment data06 dataPacked06 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean06_096)
  (single mean06_097))
  (join 98 1 1
  (single mean06_098)
  (single mean06_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean06_100)
  (single mean06_101))
  (join 102 1 1
  (single mean06_102)
  (single mean06_103))))

private theorem mean06_104 : tested data06 dataPacked06 false 104 = true :=
  numericM104 Numeric.ok_06_104_a4 Numeric.ok_06_104_a3 Numeric.ok_06_104_a2 Numeric.ok_06_104_b4 Numeric.ok_06_104_b3 Numeric.ok_06_104_b2
private theorem mean06_105 : tested data06 dataPacked06 false 105 = true :=
  numericM105 Numeric.ok_06_105_a4 Numeric.ok_06_105_a3 Numeric.ok_06_105_a2 Numeric.ok_06_105_b4 Numeric.ok_06_105_b3 Numeric.ok_06_105_b2
private theorem mean06_106 : tested data06 dataPacked06 false 106 = true :=
  numericM106 Numeric.ok_06_106_a4 Numeric.ok_06_106_a3 Numeric.ok_06_106_a2 Numeric.ok_06_106_b4 Numeric.ok_06_106_b3 Numeric.ok_06_106_b2
private theorem mean06_107 : tested data06 dataPacked06 false 107 = true :=
  numericM107 Numeric.ok_06_107_a4 Numeric.ok_06_107_a3 Numeric.ok_06_107_a2 Numeric.ok_06_107_b4 Numeric.ok_06_107_b3 Numeric.ok_06_107_b2
private theorem mean06_108 : tested data06 dataPacked06 false 108 = true :=
  numericM108 Numeric.ok_06_108_a4 Numeric.ok_06_108_a3 Numeric.ok_06_108_a2 Numeric.ok_06_108_b4 Numeric.ok_06_108_b3 Numeric.ok_06_108_b2
private theorem mean06_109 : tested data06 dataPacked06 false 109 = true :=
  numericM109 Numeric.ok_06_109_a4 Numeric.ok_06_109_a3 Numeric.ok_06_109_a2 Numeric.ok_06_109_b4 Numeric.ok_06_109_b3 Numeric.ok_06_109_b2
private theorem mean06_110 : tested data06 dataPacked06 false 110 = true :=
  numericM110 Numeric.ok_06_110_a4 Numeric.ok_06_110_a3 Numeric.ok_06_110_a2 Numeric.ok_06_110_b4 Numeric.ok_06_110_b3 Numeric.ok_06_110_b2
private theorem mean06_111 : tested data06 dataPacked06 false 111 = true :=
  numericM111 Numeric.ok_06_111_a4 Numeric.ok_06_111_a3 Numeric.ok_06_111_a2 Numeric.ok_06_111_b4 Numeric.ok_06_111_b3 Numeric.ok_06_111_b2

theorem spanM06V104 : Segment data06 dataPacked06 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean06_104)
  (single mean06_105))
  (join 106 1 1
  (single mean06_106)
  (single mean06_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean06_108)
  (single mean06_109))
  (join 110 1 1
  (single mean06_110)
  (single mean06_111))))

private theorem mean06_112 : tested data06 dataPacked06 false 112 = true :=
  numericM112 Numeric.ok_06_112_a4 Numeric.ok_06_112_a3 Numeric.ok_06_112_a2 Numeric.ok_06_112_b4 Numeric.ok_06_112_b3 Numeric.ok_06_112_b2
private theorem mean06_113 : tested data06 dataPacked06 false 113 = true :=
  numericM113 Numeric.ok_06_113_a4 Numeric.ok_06_113_a3 Numeric.ok_06_113_a2 Numeric.ok_06_113_b4 Numeric.ok_06_113_b3 Numeric.ok_06_113_b2
private theorem mean06_114 : tested data06 dataPacked06 false 114 = true :=
  numericM114 Numeric.ok_06_114_a4 Numeric.ok_06_114_a3 Numeric.ok_06_114_a2 Numeric.ok_06_114_b4 Numeric.ok_06_114_b3 Numeric.ok_06_114_b2
private theorem mean06_115 : tested data06 dataPacked06 false 115 = true :=
  numericM115 Numeric.ok_06_115_a4 Numeric.ok_06_115_a3 Numeric.ok_06_115_a2 Numeric.ok_06_115_b4 Numeric.ok_06_115_b3 Numeric.ok_06_115_b2
private theorem mean06_116 : tested data06 dataPacked06 false 116 = true :=
  numericM116 Numeric.ok_06_116_a4 Numeric.ok_06_116_a3 Numeric.ok_06_116_a2 Numeric.ok_06_116_b4 Numeric.ok_06_116_b3 Numeric.ok_06_116_b2
private theorem mean06_117 : tested data06 dataPacked06 false 117 = true :=
  numericM117 Numeric.ok_06_117_a4 Numeric.ok_06_117_a3 Numeric.ok_06_117_a2 Numeric.ok_06_117_b4 Numeric.ok_06_117_b3 Numeric.ok_06_117_b2
private theorem mean06_118 : tested data06 dataPacked06 false 118 = true :=
  numericM118 Numeric.ok_06_118_a4 Numeric.ok_06_118_a3 Numeric.ok_06_118_a2 Numeric.ok_06_118_b4 Numeric.ok_06_118_b3 Numeric.ok_06_118_b2
private theorem mean06_119 : tested data06 dataPacked06 false 119 = true :=
  numericM119 Numeric.ok_06_119_a4 Numeric.ok_06_119_a3 Numeric.ok_06_119_a2 Numeric.ok_06_119_b4 Numeric.ok_06_119_b3 Numeric.ok_06_119_b2

theorem spanM06V112 : Segment data06 dataPacked06 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean06_112)
  (single mean06_113))
  (join 114 1 1
  (single mean06_114)
  (single mean06_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean06_116)
  (single mean06_117))
  (join 118 1 1
  (single mean06_118)
  (single mean06_119))))

private theorem mean06_120 : tested data06 dataPacked06 false 120 = true :=
  numericM120 Numeric.ok_06_120_a4 Numeric.ok_06_120_a3 Numeric.ok_06_120_a2 Numeric.ok_06_120_b4 Numeric.ok_06_120_b3 Numeric.ok_06_120_b2
private theorem mean06_121 : tested data06 dataPacked06 false 121 = true :=
  numericM121 Numeric.ok_06_121_a4 Numeric.ok_06_121_a3 Numeric.ok_06_121_a2 Numeric.ok_06_121_b4 Numeric.ok_06_121_b3 Numeric.ok_06_121_b2
private theorem mean06_122 : tested data06 dataPacked06 false 122 = true :=
  numericM122 Numeric.ok_06_122_a4 Numeric.ok_06_122_a3 Numeric.ok_06_122_a2 Numeric.ok_06_122_b4 Numeric.ok_06_122_b3 Numeric.ok_06_122_b2
private theorem mean06_123 : tested data06 dataPacked06 false 123 = true :=
  numericM123 Numeric.ok_06_123_a4 Numeric.ok_06_123_a3 Numeric.ok_06_123_a2 Numeric.ok_06_123_b4 Numeric.ok_06_123_b3 Numeric.ok_06_123_b2
private theorem mean06_124 : tested data06 dataPacked06 false 124 = true :=
  numericM124 Numeric.ok_06_124_a4 Numeric.ok_06_124_a3 Numeric.ok_06_124_a2 Numeric.ok_06_124_b4 Numeric.ok_06_124_b3 Numeric.ok_06_124_b2
private theorem mean06_125 : tested data06 dataPacked06 false 125 = true :=
  numericM125 Numeric.ok_06_125_a4 Numeric.ok_06_125_a3 Numeric.ok_06_125_a2 Numeric.ok_06_125_b4 Numeric.ok_06_125_b3 Numeric.ok_06_125_b2
private theorem mean06_126 : tested data06 dataPacked06 false 126 = true :=
  numericM126 Numeric.ok_06_126_a4 Numeric.ok_06_126_a3 Numeric.ok_06_126_a2 Numeric.ok_06_126_b4 Numeric.ok_06_126_b3 Numeric.ok_06_126_b2
private theorem mean06_127 : tested data06 dataPacked06 false 127 = true :=
  numericM127 Numeric.ok_06_127_a4 Numeric.ok_06_127_a3 Numeric.ok_06_127_a2 Numeric.ok_06_127_b4 Numeric.ok_06_127_b3 Numeric.ok_06_127_b2

theorem spanM06V120 : Segment data06 dataPacked06 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean06_120)
  (single mean06_121))
  (join 122 1 1
  (single mean06_122)
  (single mean06_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean06_124)
  (single mean06_125))
  (join 126 1 1
  (single mean06_126)
  (single mean06_127))))

private theorem mean06_128 : tested data06 dataPacked06 false 128 = true :=
  numericM128 Numeric.ok_06_128_a4 Numeric.ok_06_128_a3 Numeric.ok_06_128_a2 Numeric.ok_06_128_b4 Numeric.ok_06_128_b3 Numeric.ok_06_128_b2
private theorem mean06_129 : tested data06 dataPacked06 false 129 = true :=
  numericM129 Numeric.ok_06_129_a4 Numeric.ok_06_129_a3 Numeric.ok_06_129_a2 Numeric.ok_06_129_b4 Numeric.ok_06_129_b3 Numeric.ok_06_129_b2
private theorem mean06_130 : tested data06 dataPacked06 false 130 = true :=
  numericM130 Numeric.ok_06_130_a4 Numeric.ok_06_130_a3 Numeric.ok_06_130_a2 Numeric.ok_06_130_b4 Numeric.ok_06_130_b3 Numeric.ok_06_130_b2
private theorem mean06_131 : tested data06 dataPacked06 false 131 = true :=
  numericM131 Numeric.ok_06_131_a4 Numeric.ok_06_131_a3 Numeric.ok_06_131_a2 Numeric.ok_06_131_b4 Numeric.ok_06_131_b3 Numeric.ok_06_131_b2
private theorem mean06_132 : tested data06 dataPacked06 false 132 = true :=
  numericM132 Numeric.ok_06_132_a4 Numeric.ok_06_132_a3 Numeric.ok_06_132_a2 Numeric.ok_06_132_b4 Numeric.ok_06_132_b3 Numeric.ok_06_132_b2
private theorem mean06_133 : tested data06 dataPacked06 false 133 = true :=
  numericM133 Numeric.ok_06_133_a4 Numeric.ok_06_133_a3 Numeric.ok_06_133_a2 Numeric.ok_06_133_b4 Numeric.ok_06_133_b3 Numeric.ok_06_133_b2
private theorem mean06_134 : tested data06 dataPacked06 false 134 = true :=
  numericM134 Numeric.ok_06_134_a4 Numeric.ok_06_134_a3 Numeric.ok_06_134_a2 Numeric.ok_06_134_b4 Numeric.ok_06_134_b3 Numeric.ok_06_134_b2
private theorem mean06_135 : tested data06 dataPacked06 false 135 = true :=
  numericM135 Numeric.ok_06_135_a4 Numeric.ok_06_135_a3 Numeric.ok_06_135_a2 Numeric.ok_06_135_b4 Numeric.ok_06_135_b3 Numeric.ok_06_135_b2

theorem spanM06V128 : Segment data06 dataPacked06 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean06_128)
  (single mean06_129))
  (join 130 1 1
  (single mean06_130)
  (single mean06_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean06_132)
  (single mean06_133))
  (join 134 1 1
  (single mean06_134)
  (single mean06_135))))

private theorem mean06_136 : tested data06 dataPacked06 false 136 = true :=
  numericM136 Numeric.ok_06_136_a4 Numeric.ok_06_136_a3 Numeric.ok_06_136_a2 Numeric.ok_06_136_b4 Numeric.ok_06_136_b3 Numeric.ok_06_136_b2
private theorem mean06_137 : tested data06 dataPacked06 false 137 = true :=
  numericM137 Numeric.ok_06_137_a4 Numeric.ok_06_137_a3 Numeric.ok_06_137_a2 Numeric.ok_06_137_b4 Numeric.ok_06_137_b3 Numeric.ok_06_137_b2
private theorem mean06_138 : tested data06 dataPacked06 false 138 = true :=
  numericM138 Numeric.ok_06_138_a4 Numeric.ok_06_138_a3 Numeric.ok_06_138_a2 Numeric.ok_06_138_b4 Numeric.ok_06_138_b3 Numeric.ok_06_138_b2
private theorem mean06_139 : tested data06 dataPacked06 false 139 = true :=
  numericM139 Numeric.ok_06_139_a4 Numeric.ok_06_139_a3 Numeric.ok_06_139_a2 Numeric.ok_06_139_b4 Numeric.ok_06_139_b3 Numeric.ok_06_139_b2
private theorem mean06_140 : tested data06 dataPacked06 false 140 = true :=
  numericM140 Numeric.ok_06_140_a4 Numeric.ok_06_140_a3 Numeric.ok_06_140_a2 Numeric.ok_06_140_b4 Numeric.ok_06_140_b3 Numeric.ok_06_140_b2

theorem spanM06V136 : Segment data06 dataPacked06 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean06_136)
  (single mean06_137))
  (join 138 1 2
  (single mean06_138)
  (join 139 1 1
  (single mean06_139)
  (single mean06_140))))


end Reservations.Exterior.CertKernel.Mixed
