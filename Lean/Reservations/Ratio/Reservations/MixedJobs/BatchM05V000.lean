import Reservations.MixVerify05
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M05V000
import Reservations.NumericMix.M05V008
import Reservations.NumericMix.M05V016
import Reservations.NumericMix.M05V024
import Reservations.NumericMix.M05V032
import Reservations.NumericMix.M05V040
import Reservations.NumericMix.M05V048
import Reservations.NumericMix.M05V056
import Reservations.NumericMix.M05V064
import Reservations.NumericMix.M05V072
import Reservations.NumericMix.M05V080
import Reservations.NumericMix.M05V096
import Reservations.NumericMix.M05V104
import Reservations.NumericMix.M05V112
import Reservations.NumericMix.M05V120
import Reservations.NumericMix.M05V128
import Reservations.NumericMix.M05V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean05_000 : tested data05 dataPacked05 false 0 = true :=
  numericM000 Numeric.ok_05_000_a4 Numeric.ok_05_000_a3 Numeric.ok_05_000_a2 Numeric.ok_05_000_a1
private theorem mean05_001 : tested data05 dataPacked05 false 1 = true :=
  numericM001 Numeric.ok_05_001_a4 Numeric.ok_05_001_a3 Numeric.ok_05_001_a2 Numeric.ok_05_001_a1
private theorem mean05_002 : tested data05 dataPacked05 false 2 = true :=
  numericM002 Numeric.ok_05_002_a4 Numeric.ok_05_002_a3 Numeric.ok_05_002_a2 Numeric.ok_05_002_a1
private theorem mean05_003 : tested data05 dataPacked05 false 3 = true :=
  numericM003 Numeric.ok_05_003_a4 Numeric.ok_05_003_a3 Numeric.ok_05_003_a2 Numeric.ok_05_003_a1
private theorem mean05_004 : tested data05 dataPacked05 false 4 = true :=
  numericM004 Numeric.ok_05_004_a4 Numeric.ok_05_004_a3 Numeric.ok_05_004_a2 Numeric.ok_05_004_a1
private theorem mean05_005 : tested data05 dataPacked05 false 5 = true :=
  numericM005 Numeric.ok_05_005_a4 Numeric.ok_05_005_a3 Numeric.ok_05_005_a2 Numeric.ok_05_005_a1
private theorem mean05_006 : tested data05 dataPacked05 false 6 = true :=
  numericM006 Numeric.ok_05_006_a4 Numeric.ok_05_006_a3 Numeric.ok_05_006_a2 Numeric.ok_05_006_a1
private theorem mean05_007 : tested data05 dataPacked05 false 7 = true :=
  numericM007 Numeric.ok_05_007_a4 Numeric.ok_05_007_a3 Numeric.ok_05_007_a2 Numeric.ok_05_007_a1

theorem spanM05V000 : Segment data05 dataPacked05 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean05_000)
  (single mean05_001))
  (join 2 1 1
  (single mean05_002)
  (single mean05_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean05_004)
  (single mean05_005))
  (join 6 1 1
  (single mean05_006)
  (single mean05_007))))

private theorem mean05_008 : tested data05 dataPacked05 false 8 = true :=
  numericM008 Numeric.ok_05_008_a4 Numeric.ok_05_008_a3 Numeric.ok_05_008_a2 Numeric.ok_05_008_a1
private theorem mean05_009 : tested data05 dataPacked05 false 9 = true :=
  numericM009 Numeric.ok_05_009_a4 Numeric.ok_05_009_a3 Numeric.ok_05_009_a2 Numeric.ok_05_009_a1
private theorem mean05_010 : tested data05 dataPacked05 false 10 = true :=
  numericM010 Numeric.ok_05_010_a4 Numeric.ok_05_010_a3 Numeric.ok_05_010_a2 Numeric.ok_05_010_a1
private theorem mean05_011 : tested data05 dataPacked05 false 11 = true :=
  numericM011 Numeric.ok_05_011_a4 Numeric.ok_05_011_a3 Numeric.ok_05_011_a2 Numeric.ok_05_011_a1
private theorem mean05_012 : tested data05 dataPacked05 false 12 = true :=
  numericM012 Numeric.ok_05_012_a4 Numeric.ok_05_012_a3 Numeric.ok_05_012_a2 Numeric.ok_05_012_a1
private theorem mean05_013 : tested data05 dataPacked05 false 13 = true :=
  numericM013 Numeric.ok_05_013_a4 Numeric.ok_05_013_a3 Numeric.ok_05_013_a2 Numeric.ok_05_013_a1
private theorem mean05_014 : tested data05 dataPacked05 false 14 = true :=
  numericM014 Numeric.ok_05_014_a4 Numeric.ok_05_014_a3 Numeric.ok_05_014_a2 Numeric.ok_05_014_a1
private theorem mean05_015 : tested data05 dataPacked05 false 15 = true :=
  numericM015 Numeric.ok_05_015_a4 Numeric.ok_05_015_a3 Numeric.ok_05_015_a2 Numeric.ok_05_015_a1

theorem spanM05V008 : Segment data05 dataPacked05 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean05_008)
  (single mean05_009))
  (join 10 1 1
  (single mean05_010)
  (single mean05_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean05_012)
  (single mean05_013))
  (join 14 1 1
  (single mean05_014)
  (single mean05_015))))

private theorem mean05_016 : tested data05 dataPacked05 false 16 = true :=
  numericM016 Numeric.ok_05_016_a4 Numeric.ok_05_016_a3 Numeric.ok_05_016_a2 Numeric.ok_05_016_a1
private theorem mean05_017 : tested data05 dataPacked05 false 17 = true :=
  numericM017 Numeric.ok_05_017_a4 Numeric.ok_05_017_a3 Numeric.ok_05_017_a2 Numeric.ok_05_017_a1
private theorem mean05_018 : tested data05 dataPacked05 false 18 = true :=
  numericM018 Numeric.ok_05_018_a4 Numeric.ok_05_018_a3 Numeric.ok_05_018_a2 Numeric.ok_05_018_a1
private theorem mean05_019 : tested data05 dataPacked05 false 19 = true :=
  numericM019 Numeric.ok_05_019_a4 Numeric.ok_05_019_a3 Numeric.ok_05_019_a2 Numeric.ok_05_019_a1
private theorem mean05_020 : tested data05 dataPacked05 false 20 = true :=
  numericM020 Numeric.ok_05_020_a4 Numeric.ok_05_020_a3 Numeric.ok_05_020_a2 Numeric.ok_05_020_a1
private theorem mean05_021 : tested data05 dataPacked05 false 21 = true :=
  numericM021 Numeric.ok_05_021_a4 Numeric.ok_05_021_a3 Numeric.ok_05_021_a2 Numeric.ok_05_021_a1
private theorem mean05_022 : tested data05 dataPacked05 false 22 = true :=
  numericM022 Numeric.ok_05_022_a4 Numeric.ok_05_022_a3 Numeric.ok_05_022_a2 Numeric.ok_05_022_a1
private theorem mean05_023 : tested data05 dataPacked05 false 23 = true :=
  numericM023 Numeric.ok_05_023_a4 Numeric.ok_05_023_a3 Numeric.ok_05_023_a2 Numeric.ok_05_023_a1

theorem spanM05V016 : Segment data05 dataPacked05 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean05_016)
  (single mean05_017))
  (join 18 1 1
  (single mean05_018)
  (single mean05_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean05_020)
  (single mean05_021))
  (join 22 1 1
  (single mean05_022)
  (single mean05_023))))

private theorem mean05_024 : tested data05 dataPacked05 false 24 = true :=
  numericM024 Numeric.ok_05_024_a4 Numeric.ok_05_024_a3 Numeric.ok_05_024_a2 Numeric.ok_05_024_a1
private theorem mean05_025 : tested data05 dataPacked05 false 25 = true :=
  numericM025 Numeric.ok_05_025_a4 Numeric.ok_05_025_a3 Numeric.ok_05_025_a2 Numeric.ok_05_025_a1
private theorem mean05_026 : tested data05 dataPacked05 false 26 = true :=
  numericM026 Numeric.ok_05_026_a4 Numeric.ok_05_026_a3 Numeric.ok_05_026_a2 Numeric.ok_05_026_a1
private theorem mean05_027 : tested data05 dataPacked05 false 27 = true :=
  numericM027 Numeric.ok_05_027_a4 Numeric.ok_05_027_a3 Numeric.ok_05_027_a2 Numeric.ok_05_027_a1
private theorem mean05_028 : tested data05 dataPacked05 false 28 = true :=
  numericM028 Numeric.ok_05_028_a4 Numeric.ok_05_028_a3 Numeric.ok_05_028_a2 Numeric.ok_05_028_a1
private theorem mean05_029 : tested data05 dataPacked05 false 29 = true :=
  numericM029 Numeric.ok_05_029_a4 Numeric.ok_05_029_a3 Numeric.ok_05_029_a2 Numeric.ok_05_029_a1
private theorem mean05_030 : tested data05 dataPacked05 false 30 = true :=
  numericM030 Numeric.ok_05_030_a4 Numeric.ok_05_030_a3 Numeric.ok_05_030_a2 Numeric.ok_05_030_a1
private theorem mean05_031 : tested data05 dataPacked05 false 31 = true :=
  numericM031 Numeric.ok_05_031_a4 Numeric.ok_05_031_a3 Numeric.ok_05_031_a2 Numeric.ok_05_031_a1

theorem spanM05V024 : Segment data05 dataPacked05 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean05_024)
  (single mean05_025))
  (join 26 1 1
  (single mean05_026)
  (single mean05_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean05_028)
  (single mean05_029))
  (join 30 1 1
  (single mean05_030)
  (single mean05_031))))

private theorem mean05_032 : tested data05 dataPacked05 false 32 = true :=
  numericM032 Numeric.ok_05_032_a4 Numeric.ok_05_032_a3 Numeric.ok_05_032_a2 Numeric.ok_05_032_a1
private theorem mean05_033 : tested data05 dataPacked05 false 33 = true :=
  numericM033 Numeric.ok_05_033_a4 Numeric.ok_05_033_a3 Numeric.ok_05_033_a2 Numeric.ok_05_033_a1
private theorem mean05_034 : tested data05 dataPacked05 false 34 = true :=
  numericM034 Numeric.ok_05_034_a4 Numeric.ok_05_034_a3 Numeric.ok_05_034_a2 Numeric.ok_05_034_a1
private theorem mean05_035 : tested data05 dataPacked05 false 35 = true :=
  numericM035 Numeric.ok_05_035_a4 Numeric.ok_05_035_a3 Numeric.ok_05_035_a2 Numeric.ok_05_035_a1
private theorem mean05_036 : tested data05 dataPacked05 false 36 = true :=
  numericM036 Numeric.ok_05_036_a4 Numeric.ok_05_036_a3 Numeric.ok_05_036_a2 Numeric.ok_05_036_a1
private theorem mean05_037 : tested data05 dataPacked05 false 37 = true :=
  numericM037 Numeric.ok_05_037_a4 Numeric.ok_05_037_a3 Numeric.ok_05_037_a2 Numeric.ok_05_037_a1
private theorem mean05_038 : tested data05 dataPacked05 false 38 = true :=
  numericM038 Numeric.ok_05_038_a4 Numeric.ok_05_038_a3 Numeric.ok_05_038_a2 Numeric.ok_05_038_a1
private theorem mean05_039 : tested data05 dataPacked05 false 39 = true :=
  numericM039 Numeric.ok_05_039_a4 Numeric.ok_05_039_a3 Numeric.ok_05_039_a2 Numeric.ok_05_039_a1

theorem spanM05V032 : Segment data05 dataPacked05 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean05_032)
  (single mean05_033))
  (join 34 1 1
  (single mean05_034)
  (single mean05_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean05_036)
  (single mean05_037))
  (join 38 1 1
  (single mean05_038)
  (single mean05_039))))

private theorem mean05_040 : tested data05 dataPacked05 false 40 = true :=
  numericM040 Numeric.ok_05_040_a4 Numeric.ok_05_040_a3 Numeric.ok_05_040_a2 Numeric.ok_05_040_a1
private theorem mean05_041 : tested data05 dataPacked05 false 41 = true :=
  numericM041 Numeric.ok_05_041_a4 Numeric.ok_05_041_a3 Numeric.ok_05_041_a2 Numeric.ok_05_041_a1
private theorem mean05_042 : tested data05 dataPacked05 false 42 = true :=
  numericM042 Numeric.ok_05_042_a4 Numeric.ok_05_042_a3 Numeric.ok_05_042_a2 Numeric.ok_05_042_a1
private theorem mean05_043 : tested data05 dataPacked05 false 43 = true :=
  numericM043 Numeric.ok_05_043_a4 Numeric.ok_05_043_a3 Numeric.ok_05_043_a2 Numeric.ok_05_043_a1
private theorem mean05_044 : tested data05 dataPacked05 false 44 = true :=
  numericM044 Numeric.ok_05_044_a4 Numeric.ok_05_044_a3 Numeric.ok_05_044_a2 Numeric.ok_05_044_a1
private theorem mean05_045 : tested data05 dataPacked05 false 45 = true :=
  numericM045 Numeric.ok_05_045_a4 Numeric.ok_05_045_a3 Numeric.ok_05_045_a2 Numeric.ok_05_045_a1
private theorem mean05_046 : tested data05 dataPacked05 false 46 = true :=
  numericM046 Numeric.ok_05_046_a4 Numeric.ok_05_046_a3 Numeric.ok_05_046_a2 Numeric.ok_05_046_a1
private theorem mean05_047 : tested data05 dataPacked05 false 47 = true :=
  numericM047 Numeric.ok_05_047_a4 Numeric.ok_05_047_a3 Numeric.ok_05_047_a2 Numeric.ok_05_047_a1

theorem spanM05V040 : Segment data05 dataPacked05 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean05_040)
  (single mean05_041))
  (join 42 1 1
  (single mean05_042)
  (single mean05_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean05_044)
  (single mean05_045))
  (join 46 1 1
  (single mean05_046)
  (single mean05_047))))

private theorem mean05_048 : tested data05 dataPacked05 false 48 = true :=
  numericM048 Numeric.ok_05_048_a4 Numeric.ok_05_048_a3 Numeric.ok_05_048_a2 Numeric.ok_05_048_a1
private theorem mean05_049 : tested data05 dataPacked05 false 49 = true :=
  numericM049 Numeric.ok_05_049_a4 Numeric.ok_05_049_a3 Numeric.ok_05_049_a2 Numeric.ok_05_049_a1
private theorem mean05_050 : tested data05 dataPacked05 false 50 = true :=
  numericM050 Numeric.ok_05_050_a4 Numeric.ok_05_050_a3 Numeric.ok_05_050_a2 Numeric.ok_05_050_a1
private theorem mean05_051 : tested data05 dataPacked05 false 51 = true :=
  numericM051 Numeric.ok_05_051_a4 Numeric.ok_05_051_a3 Numeric.ok_05_051_a2 Numeric.ok_05_051_a1
private theorem mean05_052 : tested data05 dataPacked05 false 52 = true :=
  numericM052 Numeric.ok_05_052_a4 Numeric.ok_05_052_a3 Numeric.ok_05_052_a2 Numeric.ok_05_052_a1
private theorem mean05_053 : tested data05 dataPacked05 false 53 = true :=
  numericM053 Numeric.ok_05_053_a4 Numeric.ok_05_053_a3 Numeric.ok_05_053_a2 Numeric.ok_05_053_a1
private theorem mean05_054 : tested data05 dataPacked05 false 54 = true :=
  numericM054 Numeric.ok_05_054_a4 Numeric.ok_05_054_a3 Numeric.ok_05_054_a2 Numeric.ok_05_054_a1
private theorem mean05_055 : tested data05 dataPacked05 false 55 = true :=
  numericM055 Numeric.ok_05_055_a4 Numeric.ok_05_055_a3 Numeric.ok_05_055_a2 Numeric.ok_05_055_a1

theorem spanM05V048 : Segment data05 dataPacked05 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean05_048)
  (single mean05_049))
  (join 50 1 1
  (single mean05_050)
  (single mean05_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean05_052)
  (single mean05_053))
  (join 54 1 1
  (single mean05_054)
  (single mean05_055))))

private theorem mean05_056 : tested data05 dataPacked05 false 56 = true :=
  numericM056 Numeric.ok_05_056_a4 Numeric.ok_05_056_a3 Numeric.ok_05_056_a2 Numeric.ok_05_056_a1
private theorem mean05_057 : tested data05 dataPacked05 false 57 = true :=
  numericM057 Numeric.ok_05_057_a4 Numeric.ok_05_057_a3 Numeric.ok_05_057_a2 Numeric.ok_05_057_a1
private theorem mean05_058 : tested data05 dataPacked05 false 58 = true :=
  numericM058 Numeric.ok_05_058_a4 Numeric.ok_05_058_a3 Numeric.ok_05_058_a2 Numeric.ok_05_058_a1
private theorem mean05_059 : tested data05 dataPacked05 false 59 = true :=
  numericM059 Numeric.ok_05_059_a4 Numeric.ok_05_059_a3 Numeric.ok_05_059_a2 Numeric.ok_05_059_a1
private theorem mean05_060 : tested data05 dataPacked05 false 60 = true :=
  numericM060 Numeric.ok_05_060_a4 Numeric.ok_05_060_a3 Numeric.ok_05_060_a2 Numeric.ok_05_060_a1
private theorem mean05_061 : tested data05 dataPacked05 false 61 = true :=
  numericM061 Numeric.ok_05_061_a4 Numeric.ok_05_061_a3 Numeric.ok_05_061_a2 Numeric.ok_05_061_a1
private theorem mean05_062 : tested data05 dataPacked05 false 62 = true :=
  numericM062 Numeric.ok_05_062_a4 Numeric.ok_05_062_a3 Numeric.ok_05_062_a2 Numeric.ok_05_062_a1
private theorem mean05_063 : tested data05 dataPacked05 false 63 = true :=
  numericM063 Numeric.ok_05_063_a4 Numeric.ok_05_063_a3 Numeric.ok_05_063_a2 Numeric.ok_05_063_a1

theorem spanM05V056 : Segment data05 dataPacked05 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean05_056)
  (single mean05_057))
  (join 58 1 1
  (single mean05_058)
  (single mean05_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean05_060)
  (single mean05_061))
  (join 62 1 1
  (single mean05_062)
  (single mean05_063))))

private theorem mean05_064 : tested data05 dataPacked05 false 64 = true :=
  numericM064 Numeric.ok_05_064_a4 Numeric.ok_05_064_a3 Numeric.ok_05_064_a2 Numeric.ok_05_064_a1
private theorem mean05_065 : tested data05 dataPacked05 false 65 = true :=
  numericM065 Numeric.ok_05_065_a4 Numeric.ok_05_065_a3 Numeric.ok_05_065_a2 Numeric.ok_05_065_a1
private theorem mean05_066 : tested data05 dataPacked05 false 66 = true :=
  numericM066 Numeric.ok_05_066_a4 Numeric.ok_05_066_a3 Numeric.ok_05_066_a2 Numeric.ok_05_066_a1
private theorem mean05_067 : tested data05 dataPacked05 false 67 = true :=
  numericM067 Numeric.ok_05_067_a4 Numeric.ok_05_067_a3 Numeric.ok_05_067_a2 Numeric.ok_05_067_a1
private theorem mean05_068 : tested data05 dataPacked05 false 68 = true :=
  numericM068 Numeric.ok_05_068_a4 Numeric.ok_05_068_a3 Numeric.ok_05_068_a2 Numeric.ok_05_068_a1
private theorem mean05_069 : tested data05 dataPacked05 false 69 = true :=
  numericM069 Numeric.ok_05_069_a4 Numeric.ok_05_069_a3 Numeric.ok_05_069_a2 Numeric.ok_05_069_a1
private theorem mean05_070 : tested data05 dataPacked05 false 70 = true :=
  numericM070 Numeric.ok_05_070_a4 Numeric.ok_05_070_a3 Numeric.ok_05_070_a2 Numeric.ok_05_070_a1
private theorem mean05_071 : tested data05 dataPacked05 false 71 = true :=
  numericM071 Numeric.ok_05_071_a4 Numeric.ok_05_071_a3 Numeric.ok_05_071_a2 Numeric.ok_05_071_a1

theorem spanM05V064 : Segment data05 dataPacked05 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean05_064)
  (single mean05_065))
  (join 66 1 1
  (single mean05_066)
  (single mean05_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean05_068)
  (single mean05_069))
  (join 70 1 1
  (single mean05_070)
  (single mean05_071))))

private theorem mean05_072 : tested data05 dataPacked05 false 72 = true :=
  numericM072 Numeric.ok_05_072_a4 Numeric.ok_05_072_a3 Numeric.ok_05_072_a2 Numeric.ok_05_072_a1
private theorem mean05_073 : tested data05 dataPacked05 false 73 = true :=
  numericM073 Numeric.ok_05_073_a4 Numeric.ok_05_073_a3 Numeric.ok_05_073_a2 Numeric.ok_05_073_a1
private theorem mean05_074 : tested data05 dataPacked05 false 74 = true :=
  numericM074 Numeric.ok_05_074_a4 Numeric.ok_05_074_a3 Numeric.ok_05_074_a2 Numeric.ok_05_074_a1
private theorem mean05_075 : tested data05 dataPacked05 false 75 = true :=
  numericM075 Numeric.ok_05_075_a4 Numeric.ok_05_075_a3 Numeric.ok_05_075_a2 Numeric.ok_05_075_a1
private theorem mean05_076 : tested data05 dataPacked05 false 76 = true :=
  numericM076 Numeric.ok_05_076_a4 Numeric.ok_05_076_a3 Numeric.ok_05_076_a2 Numeric.ok_05_076_a1
private theorem mean05_077 : tested data05 dataPacked05 false 77 = true :=
  numericM077 Numeric.ok_05_077_a4 Numeric.ok_05_077_a3 Numeric.ok_05_077_a2 Numeric.ok_05_077_a1
private theorem mean05_078 : tested data05 dataPacked05 false 78 = true :=
  numericM078 Numeric.ok_05_078_a4 Numeric.ok_05_078_a3 Numeric.ok_05_078_a2 Numeric.ok_05_078_a1
private theorem mean05_079 : tested data05 dataPacked05 false 79 = true :=
  numericM079 Numeric.ok_05_079_a4 Numeric.ok_05_079_a3 Numeric.ok_05_079_a2 Numeric.ok_05_079_a1

theorem spanM05V072 : Segment data05 dataPacked05 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean05_072)
  (single mean05_073))
  (join 74 1 1
  (single mean05_074)
  (single mean05_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean05_076)
  (single mean05_077))
  (join 78 1 1
  (single mean05_078)
  (single mean05_079))))

private theorem mean05_080 : tested data05 dataPacked05 false 80 = true :=
  numericM080 Numeric.ok_05_080_a4 Numeric.ok_05_080_a3 Numeric.ok_05_080_a2 Numeric.ok_05_080_a1
private theorem mean05_081 : tested data05 dataPacked05 false 81 = true :=
  numericM081 Numeric.ok_05_081_a4 Numeric.ok_05_081_a3 Numeric.ok_05_081_a2 Numeric.ok_05_081_a1
private theorem mean05_082 : tested data05 dataPacked05 false 82 = true :=
  numericM082 Numeric.ok_05_082_a4 Numeric.ok_05_082_a3 Numeric.ok_05_082_a2 Numeric.ok_05_082_a1
private theorem mean05_083 : tested data05 dataPacked05 false 83 = true :=
  numericM083 Numeric.ok_05_083_a4 Numeric.ok_05_083_a3 Numeric.ok_05_083_a2 Numeric.ok_05_083_a1
private theorem mean05_084 : tested data05 dataPacked05 false 84 = true :=
  numericM084 Numeric.ok_05_084_a4 Numeric.ok_05_084_a3 Numeric.ok_05_084_a2 Numeric.ok_05_084_a1
private theorem mean05_085 : tested data05 dataPacked05 false 85 = true :=
  numericM085 Numeric.ok_05_085_a4 Numeric.ok_05_085_a3 Numeric.ok_05_085_a2 Numeric.ok_05_085_a1
private theorem mean05_086 : tested data05 dataPacked05 false 86 = true :=
  numericM086 Numeric.ok_05_086_a4 Numeric.ok_05_086_a3 Numeric.ok_05_086_a2 Numeric.ok_05_086_a1
private theorem mean05_087 : tested data05 dataPacked05 false 87 = true :=
  numericM087 Numeric.ok_05_087_a4 Numeric.ok_05_087_a3 Numeric.ok_05_087_a2 Numeric.ok_05_087_a1

theorem spanM05V080 : Segment data05 dataPacked05 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean05_080)
  (single mean05_081))
  (join 82 1 1
  (single mean05_082)
  (single mean05_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean05_084)
  (single mean05_085))
  (join 86 1 1
  (single mean05_086)
  (single mean05_087))))

private theorem mean05_096 : tested data05 dataPacked05 false 96 = true :=
  numericM096 Numeric.ok_05_096_a4 Numeric.ok_05_096_a3 Numeric.ok_05_096_a2 Numeric.ok_05_096_a1
private theorem mean05_097 : tested data05 dataPacked05 false 97 = true :=
  numericM097 Numeric.ok_05_097_a4 Numeric.ok_05_097_a3 Numeric.ok_05_097_a2 Numeric.ok_05_097_a1
private theorem mean05_098 : tested data05 dataPacked05 false 98 = true :=
  numericM098 Numeric.ok_05_098_a4 Numeric.ok_05_098_a3 Numeric.ok_05_098_a2 Numeric.ok_05_098_a1
private theorem mean05_099 : tested data05 dataPacked05 false 99 = true :=
  numericM099 Numeric.ok_05_099_a4 Numeric.ok_05_099_a3 Numeric.ok_05_099_a2 Numeric.ok_05_099_a1
private theorem mean05_100 : tested data05 dataPacked05 false 100 = true :=
  numericM100 Numeric.ok_05_100_a4 Numeric.ok_05_100_a3 Numeric.ok_05_100_a2 Numeric.ok_05_100_b4 Numeric.ok_05_100_b3 Numeric.ok_05_100_b2
private theorem mean05_101 : tested data05 dataPacked05 false 101 = true :=
  numericM101 Numeric.ok_05_101_a4 Numeric.ok_05_101_a3 Numeric.ok_05_101_a2 Numeric.ok_05_101_b4 Numeric.ok_05_101_b3 Numeric.ok_05_101_b2
private theorem mean05_102 : tested data05 dataPacked05 false 102 = true :=
  numericM102 Numeric.ok_05_102_a4 Numeric.ok_05_102_a3 Numeric.ok_05_102_a2 Numeric.ok_05_102_b4 Numeric.ok_05_102_b3 Numeric.ok_05_102_b2
private theorem mean05_103 : tested data05 dataPacked05 false 103 = true :=
  numericM103 Numeric.ok_05_103_a4 Numeric.ok_05_103_a3 Numeric.ok_05_103_a2 Numeric.ok_05_103_b4 Numeric.ok_05_103_b3 Numeric.ok_05_103_b2

theorem spanM05V096 : Segment data05 dataPacked05 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean05_096)
  (single mean05_097))
  (join 98 1 1
  (single mean05_098)
  (single mean05_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean05_100)
  (single mean05_101))
  (join 102 1 1
  (single mean05_102)
  (single mean05_103))))

private theorem mean05_104 : tested data05 dataPacked05 false 104 = true :=
  numericM104 Numeric.ok_05_104_a4 Numeric.ok_05_104_a3 Numeric.ok_05_104_a2 Numeric.ok_05_104_b4 Numeric.ok_05_104_b3 Numeric.ok_05_104_b2
private theorem mean05_105 : tested data05 dataPacked05 false 105 = true :=
  numericM105 Numeric.ok_05_105_a4 Numeric.ok_05_105_a3 Numeric.ok_05_105_a2 Numeric.ok_05_105_b4 Numeric.ok_05_105_b3 Numeric.ok_05_105_b2
private theorem mean05_106 : tested data05 dataPacked05 false 106 = true :=
  numericM106 Numeric.ok_05_106_a4 Numeric.ok_05_106_a3 Numeric.ok_05_106_a2 Numeric.ok_05_106_b4 Numeric.ok_05_106_b3 Numeric.ok_05_106_b2
private theorem mean05_107 : tested data05 dataPacked05 false 107 = true :=
  numericM107 Numeric.ok_05_107_a4 Numeric.ok_05_107_a3 Numeric.ok_05_107_a2 Numeric.ok_05_107_b4 Numeric.ok_05_107_b3 Numeric.ok_05_107_b2
private theorem mean05_108 : tested data05 dataPacked05 false 108 = true :=
  numericM108 Numeric.ok_05_108_a4 Numeric.ok_05_108_a3 Numeric.ok_05_108_a2 Numeric.ok_05_108_b4 Numeric.ok_05_108_b3 Numeric.ok_05_108_b2
private theorem mean05_109 : tested data05 dataPacked05 false 109 = true :=
  numericM109 Numeric.ok_05_109_a4 Numeric.ok_05_109_a3 Numeric.ok_05_109_a2 Numeric.ok_05_109_b4 Numeric.ok_05_109_b3 Numeric.ok_05_109_b2
private theorem mean05_110 : tested data05 dataPacked05 false 110 = true :=
  numericM110 Numeric.ok_05_110_a4 Numeric.ok_05_110_a3 Numeric.ok_05_110_a2 Numeric.ok_05_110_b4 Numeric.ok_05_110_b3 Numeric.ok_05_110_b2
private theorem mean05_111 : tested data05 dataPacked05 false 111 = true :=
  numericM111 Numeric.ok_05_111_a4 Numeric.ok_05_111_a3 Numeric.ok_05_111_a2 Numeric.ok_05_111_b4 Numeric.ok_05_111_b3 Numeric.ok_05_111_b2

theorem spanM05V104 : Segment data05 dataPacked05 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean05_104)
  (single mean05_105))
  (join 106 1 1
  (single mean05_106)
  (single mean05_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean05_108)
  (single mean05_109))
  (join 110 1 1
  (single mean05_110)
  (single mean05_111))))

private theorem mean05_112 : tested data05 dataPacked05 false 112 = true :=
  numericM112 Numeric.ok_05_112_a4 Numeric.ok_05_112_a3 Numeric.ok_05_112_a2 Numeric.ok_05_112_b4 Numeric.ok_05_112_b3 Numeric.ok_05_112_b2
private theorem mean05_113 : tested data05 dataPacked05 false 113 = true :=
  numericM113 Numeric.ok_05_113_a4 Numeric.ok_05_113_a3 Numeric.ok_05_113_a2 Numeric.ok_05_113_b4 Numeric.ok_05_113_b3 Numeric.ok_05_113_b2
private theorem mean05_114 : tested data05 dataPacked05 false 114 = true :=
  numericM114 Numeric.ok_05_114_a4 Numeric.ok_05_114_a3 Numeric.ok_05_114_a2 Numeric.ok_05_114_b4 Numeric.ok_05_114_b3 Numeric.ok_05_114_b2
private theorem mean05_115 : tested data05 dataPacked05 false 115 = true :=
  numericM115 Numeric.ok_05_115_a4 Numeric.ok_05_115_a3 Numeric.ok_05_115_a2 Numeric.ok_05_115_b4 Numeric.ok_05_115_b3 Numeric.ok_05_115_b2
private theorem mean05_116 : tested data05 dataPacked05 false 116 = true :=
  numericM116 Numeric.ok_05_116_a4 Numeric.ok_05_116_a3 Numeric.ok_05_116_a2 Numeric.ok_05_116_b4 Numeric.ok_05_116_b3 Numeric.ok_05_116_b2
private theorem mean05_117 : tested data05 dataPacked05 false 117 = true :=
  numericM117 Numeric.ok_05_117_a4 Numeric.ok_05_117_a3 Numeric.ok_05_117_a2 Numeric.ok_05_117_b4 Numeric.ok_05_117_b3 Numeric.ok_05_117_b2
private theorem mean05_118 : tested data05 dataPacked05 false 118 = true :=
  numericM118 Numeric.ok_05_118_a4 Numeric.ok_05_118_a3 Numeric.ok_05_118_a2 Numeric.ok_05_118_b4 Numeric.ok_05_118_b3 Numeric.ok_05_118_b2
private theorem mean05_119 : tested data05 dataPacked05 false 119 = true :=
  numericM119 Numeric.ok_05_119_a4 Numeric.ok_05_119_a3 Numeric.ok_05_119_a2 Numeric.ok_05_119_b4 Numeric.ok_05_119_b3 Numeric.ok_05_119_b2

theorem spanM05V112 : Segment data05 dataPacked05 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean05_112)
  (single mean05_113))
  (join 114 1 1
  (single mean05_114)
  (single mean05_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean05_116)
  (single mean05_117))
  (join 118 1 1
  (single mean05_118)
  (single mean05_119))))

private theorem mean05_120 : tested data05 dataPacked05 false 120 = true :=
  numericM120 Numeric.ok_05_120_a4 Numeric.ok_05_120_a3 Numeric.ok_05_120_a2 Numeric.ok_05_120_b4 Numeric.ok_05_120_b3 Numeric.ok_05_120_b2
private theorem mean05_121 : tested data05 dataPacked05 false 121 = true :=
  numericM121 Numeric.ok_05_121_a4 Numeric.ok_05_121_a3 Numeric.ok_05_121_a2 Numeric.ok_05_121_b4 Numeric.ok_05_121_b3 Numeric.ok_05_121_b2
private theorem mean05_122 : tested data05 dataPacked05 false 122 = true :=
  numericM122 Numeric.ok_05_122_a4 Numeric.ok_05_122_a3 Numeric.ok_05_122_a2 Numeric.ok_05_122_b4 Numeric.ok_05_122_b3 Numeric.ok_05_122_b2
private theorem mean05_123 : tested data05 dataPacked05 false 123 = true :=
  numericM123 Numeric.ok_05_123_a4 Numeric.ok_05_123_a3 Numeric.ok_05_123_a2 Numeric.ok_05_123_b4 Numeric.ok_05_123_b3 Numeric.ok_05_123_b2
private theorem mean05_124 : tested data05 dataPacked05 false 124 = true :=
  numericM124 Numeric.ok_05_124_a4 Numeric.ok_05_124_a3 Numeric.ok_05_124_a2 Numeric.ok_05_124_b4 Numeric.ok_05_124_b3 Numeric.ok_05_124_b2
private theorem mean05_125 : tested data05 dataPacked05 false 125 = true :=
  numericM125 Numeric.ok_05_125_a4 Numeric.ok_05_125_a3 Numeric.ok_05_125_a2 Numeric.ok_05_125_b4 Numeric.ok_05_125_b3 Numeric.ok_05_125_b2
private theorem mean05_126 : tested data05 dataPacked05 false 126 = true :=
  numericM126 Numeric.ok_05_126_a4 Numeric.ok_05_126_a3 Numeric.ok_05_126_a2 Numeric.ok_05_126_b4 Numeric.ok_05_126_b3 Numeric.ok_05_126_b2
private theorem mean05_127 : tested data05 dataPacked05 false 127 = true :=
  numericM127 Numeric.ok_05_127_a4 Numeric.ok_05_127_a3 Numeric.ok_05_127_a2 Numeric.ok_05_127_b4 Numeric.ok_05_127_b3 Numeric.ok_05_127_b2

theorem spanM05V120 : Segment data05 dataPacked05 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean05_120)
  (single mean05_121))
  (join 122 1 1
  (single mean05_122)
  (single mean05_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean05_124)
  (single mean05_125))
  (join 126 1 1
  (single mean05_126)
  (single mean05_127))))

private theorem mean05_128 : tested data05 dataPacked05 false 128 = true :=
  numericM128 Numeric.ok_05_128_a4 Numeric.ok_05_128_a3 Numeric.ok_05_128_a2 Numeric.ok_05_128_b4 Numeric.ok_05_128_b3 Numeric.ok_05_128_b2
private theorem mean05_129 : tested data05 dataPacked05 false 129 = true :=
  numericM129 Numeric.ok_05_129_a4 Numeric.ok_05_129_a3 Numeric.ok_05_129_a2 Numeric.ok_05_129_b4 Numeric.ok_05_129_b3 Numeric.ok_05_129_b2
private theorem mean05_130 : tested data05 dataPacked05 false 130 = true :=
  numericM130 Numeric.ok_05_130_a4 Numeric.ok_05_130_a3 Numeric.ok_05_130_a2 Numeric.ok_05_130_b4 Numeric.ok_05_130_b3 Numeric.ok_05_130_b2
private theorem mean05_131 : tested data05 dataPacked05 false 131 = true :=
  numericM131 Numeric.ok_05_131_a4 Numeric.ok_05_131_a3 Numeric.ok_05_131_a2 Numeric.ok_05_131_b4 Numeric.ok_05_131_b3 Numeric.ok_05_131_b2
private theorem mean05_132 : tested data05 dataPacked05 false 132 = true :=
  numericM132 Numeric.ok_05_132_a4 Numeric.ok_05_132_a3 Numeric.ok_05_132_a2 Numeric.ok_05_132_b4 Numeric.ok_05_132_b3 Numeric.ok_05_132_b2
private theorem mean05_133 : tested data05 dataPacked05 false 133 = true :=
  numericM133 Numeric.ok_05_133_a4 Numeric.ok_05_133_a3 Numeric.ok_05_133_a2 Numeric.ok_05_133_b4 Numeric.ok_05_133_b3 Numeric.ok_05_133_b2
private theorem mean05_134 : tested data05 dataPacked05 false 134 = true :=
  numericM134 Numeric.ok_05_134_a4 Numeric.ok_05_134_a3 Numeric.ok_05_134_a2 Numeric.ok_05_134_b4 Numeric.ok_05_134_b3 Numeric.ok_05_134_b2
private theorem mean05_135 : tested data05 dataPacked05 false 135 = true :=
  numericM135 Numeric.ok_05_135_a4 Numeric.ok_05_135_a3 Numeric.ok_05_135_a2 Numeric.ok_05_135_b4 Numeric.ok_05_135_b3 Numeric.ok_05_135_b2

theorem spanM05V128 : Segment data05 dataPacked05 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean05_128)
  (single mean05_129))
  (join 130 1 1
  (single mean05_130)
  (single mean05_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean05_132)
  (single mean05_133))
  (join 134 1 1
  (single mean05_134)
  (single mean05_135))))

private theorem mean05_136 : tested data05 dataPacked05 false 136 = true :=
  numericM136 Numeric.ok_05_136_a4 Numeric.ok_05_136_a3 Numeric.ok_05_136_a2 Numeric.ok_05_136_b4 Numeric.ok_05_136_b3 Numeric.ok_05_136_b2
private theorem mean05_137 : tested data05 dataPacked05 false 137 = true :=
  numericM137 Numeric.ok_05_137_a4 Numeric.ok_05_137_a3 Numeric.ok_05_137_a2 Numeric.ok_05_137_b4 Numeric.ok_05_137_b3 Numeric.ok_05_137_b2
private theorem mean05_138 : tested data05 dataPacked05 false 138 = true :=
  numericM138 Numeric.ok_05_138_a4 Numeric.ok_05_138_a3 Numeric.ok_05_138_a2 Numeric.ok_05_138_b4 Numeric.ok_05_138_b3 Numeric.ok_05_138_b2
private theorem mean05_139 : tested data05 dataPacked05 false 139 = true :=
  numericM139 Numeric.ok_05_139_a4 Numeric.ok_05_139_a3 Numeric.ok_05_139_a2 Numeric.ok_05_139_b4 Numeric.ok_05_139_b3 Numeric.ok_05_139_b2
private theorem mean05_140 : tested data05 dataPacked05 false 140 = true :=
  numericM140 Numeric.ok_05_140_a4 Numeric.ok_05_140_a3 Numeric.ok_05_140_a2 Numeric.ok_05_140_b4 Numeric.ok_05_140_b3 Numeric.ok_05_140_b2

theorem spanM05V136 : Segment data05 dataPacked05 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean05_136)
  (single mean05_137))
  (join 138 1 2
  (single mean05_138)
  (join 139 1 1
  (single mean05_139)
  (single mean05_140))))


end Reservations.Exterior.CertKernel.Mixed
