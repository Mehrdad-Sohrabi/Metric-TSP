import Reservations.MixVerify10
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M10V000
import Reservations.NumericMix.M10V008
import Reservations.NumericMix.M10V016
import Reservations.NumericMix.M10V024
import Reservations.NumericMix.M10V032
import Reservations.NumericMix.M10V040
import Reservations.NumericMix.M10V048
import Reservations.NumericMix.M10V072
import Reservations.NumericMix.M10V080
import Reservations.NumericMix.M10V088
import Reservations.NumericMix.M10V104
import Reservations.NumericMix.M10V112
import Reservations.NumericMix.M10V120
import Reservations.NumericMix.M10V128
import Reservations.NumericMix.M10V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean10_000 : tested data10 dataPacked10 false 0 = true :=
  numericM000 Numeric.ok_10_000_a4 Numeric.ok_10_000_a3 Numeric.ok_10_000_a2 Numeric.ok_10_000_a1
private theorem mean10_001 : tested data10 dataPacked10 false 1 = true :=
  numericM001 Numeric.ok_10_001_a4 Numeric.ok_10_001_a3 Numeric.ok_10_001_a2 Numeric.ok_10_001_a1
private theorem mean10_002 : tested data10 dataPacked10 false 2 = true :=
  numericM002 Numeric.ok_10_002_a4 Numeric.ok_10_002_a3 Numeric.ok_10_002_a2 Numeric.ok_10_002_a1
private theorem mean10_003 : tested data10 dataPacked10 false 3 = true :=
  numericM003 Numeric.ok_10_003_a4 Numeric.ok_10_003_a3 Numeric.ok_10_003_a2 Numeric.ok_10_003_a1
private theorem mean10_004 : tested data10 dataPacked10 false 4 = true :=
  numericM004 Numeric.ok_10_004_a4 Numeric.ok_10_004_a3 Numeric.ok_10_004_a2 Numeric.ok_10_004_a1
private theorem mean10_005 : tested data10 dataPacked10 false 5 = true :=
  numericM005 Numeric.ok_10_005_a4 Numeric.ok_10_005_a3 Numeric.ok_10_005_a2 Numeric.ok_10_005_a1
private theorem mean10_006 : tested data10 dataPacked10 false 6 = true :=
  numericM006 Numeric.ok_10_006_a4 Numeric.ok_10_006_a3 Numeric.ok_10_006_a2 Numeric.ok_10_006_a1
private theorem mean10_007 : tested data10 dataPacked10 false 7 = true :=
  numericM007 Numeric.ok_10_007_a4 Numeric.ok_10_007_a3 Numeric.ok_10_007_a2 Numeric.ok_10_007_a1

theorem spanM10V000 : Segment data10 dataPacked10 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean10_000)
  (single mean10_001))
  (join 2 1 1
  (single mean10_002)
  (single mean10_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean10_004)
  (single mean10_005))
  (join 6 1 1
  (single mean10_006)
  (single mean10_007))))

private theorem mean10_008 : tested data10 dataPacked10 false 8 = true :=
  numericM008 Numeric.ok_10_008_a4 Numeric.ok_10_008_a3 Numeric.ok_10_008_a2 Numeric.ok_10_008_a1
private theorem mean10_009 : tested data10 dataPacked10 false 9 = true :=
  numericM009 Numeric.ok_10_009_a4 Numeric.ok_10_009_a3 Numeric.ok_10_009_a2 Numeric.ok_10_009_a1
private theorem mean10_010 : tested data10 dataPacked10 false 10 = true :=
  numericM010 Numeric.ok_10_010_a4 Numeric.ok_10_010_a3 Numeric.ok_10_010_a2 Numeric.ok_10_010_a1
private theorem mean10_011 : tested data10 dataPacked10 false 11 = true :=
  numericM011 Numeric.ok_10_011_a4 Numeric.ok_10_011_a3 Numeric.ok_10_011_a2 Numeric.ok_10_011_a1
private theorem mean10_012 : tested data10 dataPacked10 false 12 = true :=
  numericM012 Numeric.ok_10_012_a4 Numeric.ok_10_012_a3 Numeric.ok_10_012_a2 Numeric.ok_10_012_a1
private theorem mean10_013 : tested data10 dataPacked10 false 13 = true :=
  numericM013 Numeric.ok_10_013_a4 Numeric.ok_10_013_a3 Numeric.ok_10_013_a2 Numeric.ok_10_013_a1
private theorem mean10_014 : tested data10 dataPacked10 false 14 = true :=
  numericM014 Numeric.ok_10_014_a4 Numeric.ok_10_014_a3 Numeric.ok_10_014_a2 Numeric.ok_10_014_a1
private theorem mean10_015 : tested data10 dataPacked10 false 15 = true :=
  numericM015 Numeric.ok_10_015_a4 Numeric.ok_10_015_a3 Numeric.ok_10_015_a2 Numeric.ok_10_015_a1

theorem spanM10V008 : Segment data10 dataPacked10 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean10_008)
  (single mean10_009))
  (join 10 1 1
  (single mean10_010)
  (single mean10_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean10_012)
  (single mean10_013))
  (join 14 1 1
  (single mean10_014)
  (single mean10_015))))

private theorem mean10_016 : tested data10 dataPacked10 false 16 = true :=
  numericM016 Numeric.ok_10_016_a4 Numeric.ok_10_016_a3 Numeric.ok_10_016_a2 Numeric.ok_10_016_a1
private theorem mean10_017 : tested data10 dataPacked10 false 17 = true :=
  numericM017 Numeric.ok_10_017_a4 Numeric.ok_10_017_a3 Numeric.ok_10_017_a2 Numeric.ok_10_017_a1
private theorem mean10_018 : tested data10 dataPacked10 false 18 = true :=
  numericM018 Numeric.ok_10_018_a4 Numeric.ok_10_018_a3 Numeric.ok_10_018_a2 Numeric.ok_10_018_a1
private theorem mean10_019 : tested data10 dataPacked10 false 19 = true :=
  numericM019 Numeric.ok_10_019_a4 Numeric.ok_10_019_a3 Numeric.ok_10_019_a2 Numeric.ok_10_019_a1
private theorem mean10_020 : tested data10 dataPacked10 false 20 = true :=
  numericM020 Numeric.ok_10_020_a4 Numeric.ok_10_020_a3 Numeric.ok_10_020_a2 Numeric.ok_10_020_a1
private theorem mean10_021 : tested data10 dataPacked10 false 21 = true :=
  numericM021 Numeric.ok_10_021_a4 Numeric.ok_10_021_a3 Numeric.ok_10_021_a2 Numeric.ok_10_021_a1
private theorem mean10_022 : tested data10 dataPacked10 false 22 = true :=
  numericM022 Numeric.ok_10_022_a4 Numeric.ok_10_022_a3 Numeric.ok_10_022_a2 Numeric.ok_10_022_a1
private theorem mean10_023 : tested data10 dataPacked10 false 23 = true :=
  numericM023 Numeric.ok_10_023_a4 Numeric.ok_10_023_a3 Numeric.ok_10_023_a2 Numeric.ok_10_023_a1

theorem spanM10V016 : Segment data10 dataPacked10 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean10_016)
  (single mean10_017))
  (join 18 1 1
  (single mean10_018)
  (single mean10_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean10_020)
  (single mean10_021))
  (join 22 1 1
  (single mean10_022)
  (single mean10_023))))

private theorem mean10_024 : tested data10 dataPacked10 false 24 = true :=
  numericM024 Numeric.ok_10_024_a4 Numeric.ok_10_024_a3 Numeric.ok_10_024_a2 Numeric.ok_10_024_a1
private theorem mean10_025 : tested data10 dataPacked10 false 25 = true :=
  numericM025 Numeric.ok_10_025_a4 Numeric.ok_10_025_a3 Numeric.ok_10_025_a2 Numeric.ok_10_025_a1
private theorem mean10_026 : tested data10 dataPacked10 false 26 = true :=
  numericM026 Numeric.ok_10_026_a4 Numeric.ok_10_026_a3 Numeric.ok_10_026_a2 Numeric.ok_10_026_a1
private theorem mean10_027 : tested data10 dataPacked10 false 27 = true :=
  numericM027 Numeric.ok_10_027_a4 Numeric.ok_10_027_a3 Numeric.ok_10_027_a2 Numeric.ok_10_027_a1
private theorem mean10_028 : tested data10 dataPacked10 false 28 = true :=
  numericM028 Numeric.ok_10_028_a4 Numeric.ok_10_028_a3 Numeric.ok_10_028_a2 Numeric.ok_10_028_a1
private theorem mean10_029 : tested data10 dataPacked10 false 29 = true :=
  numericM029 Numeric.ok_10_029_a4 Numeric.ok_10_029_a3 Numeric.ok_10_029_a2 Numeric.ok_10_029_a1
private theorem mean10_030 : tested data10 dataPacked10 false 30 = true :=
  numericM030 Numeric.ok_10_030_a4 Numeric.ok_10_030_a3 Numeric.ok_10_030_a2 Numeric.ok_10_030_a1
private theorem mean10_031 : tested data10 dataPacked10 false 31 = true :=
  numericM031 Numeric.ok_10_031_a4 Numeric.ok_10_031_a3 Numeric.ok_10_031_a2 Numeric.ok_10_031_a1

theorem spanM10V024 : Segment data10 dataPacked10 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean10_024)
  (single mean10_025))
  (join 26 1 1
  (single mean10_026)
  (single mean10_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean10_028)
  (single mean10_029))
  (join 30 1 1
  (single mean10_030)
  (single mean10_031))))

private theorem mean10_032 : tested data10 dataPacked10 false 32 = true :=
  numericM032 Numeric.ok_10_032_a4 Numeric.ok_10_032_a3 Numeric.ok_10_032_a2 Numeric.ok_10_032_a1
private theorem mean10_033 : tested data10 dataPacked10 false 33 = true :=
  numericM033 Numeric.ok_10_033_a4 Numeric.ok_10_033_a3 Numeric.ok_10_033_a2 Numeric.ok_10_033_a1
private theorem mean10_034 : tested data10 dataPacked10 false 34 = true :=
  numericM034 Numeric.ok_10_034_a4 Numeric.ok_10_034_a3 Numeric.ok_10_034_a2 Numeric.ok_10_034_a1
private theorem mean10_035 : tested data10 dataPacked10 false 35 = true :=
  numericM035 Numeric.ok_10_035_a4 Numeric.ok_10_035_a3 Numeric.ok_10_035_a2 Numeric.ok_10_035_a1
private theorem mean10_036 : tested data10 dataPacked10 false 36 = true :=
  numericM036 Numeric.ok_10_036_a4 Numeric.ok_10_036_a3 Numeric.ok_10_036_a2 Numeric.ok_10_036_a1
private theorem mean10_037 : tested data10 dataPacked10 false 37 = true :=
  numericM037 Numeric.ok_10_037_a4 Numeric.ok_10_037_a3 Numeric.ok_10_037_a2 Numeric.ok_10_037_a1
private theorem mean10_038 : tested data10 dataPacked10 false 38 = true :=
  numericM038 Numeric.ok_10_038_a4 Numeric.ok_10_038_a3 Numeric.ok_10_038_a2 Numeric.ok_10_038_a1
private theorem mean10_039 : tested data10 dataPacked10 false 39 = true :=
  numericM039 Numeric.ok_10_039_a4 Numeric.ok_10_039_a3 Numeric.ok_10_039_a2 Numeric.ok_10_039_a1

theorem spanM10V032 : Segment data10 dataPacked10 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean10_032)
  (single mean10_033))
  (join 34 1 1
  (single mean10_034)
  (single mean10_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean10_036)
  (single mean10_037))
  (join 38 1 1
  (single mean10_038)
  (single mean10_039))))

private theorem mean10_040 : tested data10 dataPacked10 false 40 = true :=
  numericM040 Numeric.ok_10_040_a4 Numeric.ok_10_040_a3 Numeric.ok_10_040_a2 Numeric.ok_10_040_a1
private theorem mean10_041 : tested data10 dataPacked10 false 41 = true :=
  numericM041 Numeric.ok_10_041_a4 Numeric.ok_10_041_a3 Numeric.ok_10_041_a2 Numeric.ok_10_041_a1
private theorem mean10_042 : tested data10 dataPacked10 false 42 = true :=
  numericM042 Numeric.ok_10_042_a4 Numeric.ok_10_042_a3 Numeric.ok_10_042_a2 Numeric.ok_10_042_a1
private theorem mean10_043 : tested data10 dataPacked10 false 43 = true :=
  numericM043 Numeric.ok_10_043_a4 Numeric.ok_10_043_a3 Numeric.ok_10_043_a2 Numeric.ok_10_043_a1
private theorem mean10_044 : tested data10 dataPacked10 false 44 = true :=
  numericM044 Numeric.ok_10_044_a4 Numeric.ok_10_044_a3 Numeric.ok_10_044_a2 Numeric.ok_10_044_a1
private theorem mean10_045 : tested data10 dataPacked10 false 45 = true :=
  numericM045 Numeric.ok_10_045_a4 Numeric.ok_10_045_a3 Numeric.ok_10_045_a2 Numeric.ok_10_045_a1
private theorem mean10_046 : tested data10 dataPacked10 false 46 = true :=
  numericM046 Numeric.ok_10_046_a4 Numeric.ok_10_046_a3 Numeric.ok_10_046_a2 Numeric.ok_10_046_a1
private theorem mean10_047 : tested data10 dataPacked10 false 47 = true :=
  numericM047 Numeric.ok_10_047_a4 Numeric.ok_10_047_a3 Numeric.ok_10_047_a2 Numeric.ok_10_047_a1

theorem spanM10V040 : Segment data10 dataPacked10 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean10_040)
  (single mean10_041))
  (join 42 1 1
  (single mean10_042)
  (single mean10_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean10_044)
  (single mean10_045))
  (join 46 1 1
  (single mean10_046)
  (single mean10_047))))

private theorem mean10_048 : tested data10 dataPacked10 false 48 = true :=
  numericM048 Numeric.ok_10_048_a4 Numeric.ok_10_048_a3 Numeric.ok_10_048_a2 Numeric.ok_10_048_a1
private theorem mean10_049 : tested data10 dataPacked10 false 49 = true :=
  numericM049 Numeric.ok_10_049_a4 Numeric.ok_10_049_a3 Numeric.ok_10_049_a2 Numeric.ok_10_049_a1
private theorem mean10_050 : tested data10 dataPacked10 false 50 = true :=
  numericM050 Numeric.ok_10_050_a4 Numeric.ok_10_050_a3 Numeric.ok_10_050_a2 Numeric.ok_10_050_a1
private theorem mean10_051 : tested data10 dataPacked10 false 51 = true :=
  numericM051 Numeric.ok_10_051_a4 Numeric.ok_10_051_a3 Numeric.ok_10_051_a2 Numeric.ok_10_051_a1
private theorem mean10_052 : tested data10 dataPacked10 false 52 = true :=
  numericM052 Numeric.ok_10_052_a4 Numeric.ok_10_052_a3 Numeric.ok_10_052_a2 Numeric.ok_10_052_a1
private theorem mean10_053 : tested data10 dataPacked10 false 53 = true :=
  numericM053 Numeric.ok_10_053_a4 Numeric.ok_10_053_a3 Numeric.ok_10_053_a2 Numeric.ok_10_053_a1
private theorem mean10_054 : tested data10 dataPacked10 false 54 = true :=
  numericM054 Numeric.ok_10_054_a4 Numeric.ok_10_054_a3 Numeric.ok_10_054_a2 Numeric.ok_10_054_a1
private theorem mean10_055 : tested data10 dataPacked10 false 55 = true :=
  numericM055 Numeric.ok_10_055_a4 Numeric.ok_10_055_a3 Numeric.ok_10_055_a2 Numeric.ok_10_055_a1

theorem spanM10V048 : Segment data10 dataPacked10 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean10_048)
  (single mean10_049))
  (join 50 1 1
  (single mean10_050)
  (single mean10_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean10_052)
  (single mean10_053))
  (join 54 1 1
  (single mean10_054)
  (single mean10_055))))

private theorem mean10_072 : tested data10 dataPacked10 false 72 = true :=
  numericM072 Numeric.ok_10_072_a4 Numeric.ok_10_072_a3 Numeric.ok_10_072_a2 Numeric.ok_10_072_a1
private theorem mean10_073 : tested data10 dataPacked10 false 73 = true :=
  numericM073 Numeric.ok_10_073_a4 Numeric.ok_10_073_a3 Numeric.ok_10_073_a2 Numeric.ok_10_073_a1
private theorem mean10_074 : tested data10 dataPacked10 false 74 = true :=
  numericM074 Numeric.ok_10_074_a4 Numeric.ok_10_074_a3 Numeric.ok_10_074_a2 Numeric.ok_10_074_a1
private theorem mean10_075 : tested data10 dataPacked10 false 75 = true :=
  numericM075 Numeric.ok_10_075_a4 Numeric.ok_10_075_a3 Numeric.ok_10_075_a2 Numeric.ok_10_075_a1
private theorem mean10_076 : tested data10 dataPacked10 false 76 = true :=
  numericM076 Numeric.ok_10_076_a4 Numeric.ok_10_076_a3 Numeric.ok_10_076_a2 Numeric.ok_10_076_a1
private theorem mean10_077 : tested data10 dataPacked10 false 77 = true :=
  numericM077 Numeric.ok_10_077_a4 Numeric.ok_10_077_a3 Numeric.ok_10_077_a2 Numeric.ok_10_077_a1
private theorem mean10_078 : tested data10 dataPacked10 false 78 = true :=
  numericM078 Numeric.ok_10_078_a4 Numeric.ok_10_078_a3 Numeric.ok_10_078_a2 Numeric.ok_10_078_a1
private theorem mean10_079 : tested data10 dataPacked10 false 79 = true :=
  numericM079 Numeric.ok_10_079_a4 Numeric.ok_10_079_a3 Numeric.ok_10_079_a2 Numeric.ok_10_079_a1

theorem spanM10V072 : Segment data10 dataPacked10 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean10_072)
  (single mean10_073))
  (join 74 1 1
  (single mean10_074)
  (single mean10_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean10_076)
  (single mean10_077))
  (join 78 1 1
  (single mean10_078)
  (single mean10_079))))

private theorem mean10_080 : tested data10 dataPacked10 false 80 = true :=
  numericM080 Numeric.ok_10_080_a4 Numeric.ok_10_080_a3 Numeric.ok_10_080_a2 Numeric.ok_10_080_a1
private theorem mean10_081 : tested data10 dataPacked10 false 81 = true :=
  numericM081 Numeric.ok_10_081_a4 Numeric.ok_10_081_a3 Numeric.ok_10_081_a2 Numeric.ok_10_081_a1
private theorem mean10_082 : tested data10 dataPacked10 false 82 = true :=
  numericM082 Numeric.ok_10_082_a4 Numeric.ok_10_082_a3 Numeric.ok_10_082_a2 Numeric.ok_10_082_a1
private theorem mean10_083 : tested data10 dataPacked10 false 83 = true :=
  numericM083 Numeric.ok_10_083_a4 Numeric.ok_10_083_a3 Numeric.ok_10_083_a2 Numeric.ok_10_083_a1
private theorem mean10_084 : tested data10 dataPacked10 false 84 = true :=
  numericM084 Numeric.ok_10_084_a4 Numeric.ok_10_084_a3 Numeric.ok_10_084_a2 Numeric.ok_10_084_a1
private theorem mean10_085 : tested data10 dataPacked10 false 85 = true :=
  numericM085 Numeric.ok_10_085_a4 Numeric.ok_10_085_a3 Numeric.ok_10_085_a2 Numeric.ok_10_085_a1
private theorem mean10_086 : tested data10 dataPacked10 false 86 = true :=
  numericM086 Numeric.ok_10_086_a4 Numeric.ok_10_086_a3 Numeric.ok_10_086_a2 Numeric.ok_10_086_a1
private theorem mean10_087 : tested data10 dataPacked10 false 87 = true :=
  numericM087 Numeric.ok_10_087_a4 Numeric.ok_10_087_a3 Numeric.ok_10_087_a2 Numeric.ok_10_087_a1

theorem spanM10V080 : Segment data10 dataPacked10 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean10_080)
  (single mean10_081))
  (join 82 1 1
  (single mean10_082)
  (single mean10_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean10_084)
  (single mean10_085))
  (join 86 1 1
  (single mean10_086)
  (single mean10_087))))

private theorem mean10_088 : tested data10 dataPacked10 false 88 = true :=
  numericM088 Numeric.ok_10_088_a4 Numeric.ok_10_088_a3 Numeric.ok_10_088_a2 Numeric.ok_10_088_a1
private theorem mean10_089 : tested data10 dataPacked10 false 89 = true :=
  numericM089 Numeric.ok_10_089_a4 Numeric.ok_10_089_a3 Numeric.ok_10_089_a2 Numeric.ok_10_089_a1
private theorem mean10_090 : tested data10 dataPacked10 false 90 = true :=
  numericM090 Numeric.ok_10_090_a4 Numeric.ok_10_090_a3 Numeric.ok_10_090_a2 Numeric.ok_10_090_a1
private theorem mean10_091 : tested data10 dataPacked10 false 91 = true :=
  numericM091 Numeric.ok_10_091_a4 Numeric.ok_10_091_a3 Numeric.ok_10_091_a2 Numeric.ok_10_091_a1
private theorem mean10_092 : tested data10 dataPacked10 false 92 = true :=
  numericM092 Numeric.ok_10_092_a4 Numeric.ok_10_092_a3 Numeric.ok_10_092_a2 Numeric.ok_10_092_a1
private theorem mean10_093 : tested data10 dataPacked10 false 93 = true :=
  numericM093 Numeric.ok_10_093_a4 Numeric.ok_10_093_a3 Numeric.ok_10_093_a2 Numeric.ok_10_093_a1
private theorem mean10_094 : tested data10 dataPacked10 false 94 = true :=
  numericM094 Numeric.ok_10_094_a4 Numeric.ok_10_094_a3 Numeric.ok_10_094_a2 Numeric.ok_10_094_a1
private theorem mean10_095 : tested data10 dataPacked10 false 95 = true :=
  numericM095 Numeric.ok_10_095_a4 Numeric.ok_10_095_a3 Numeric.ok_10_095_a2 Numeric.ok_10_095_a1

theorem spanM10V088 : Segment data10 dataPacked10 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean10_088)
  (single mean10_089))
  (join 90 1 1
  (single mean10_090)
  (single mean10_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean10_092)
  (single mean10_093))
  (join 94 1 1
  (single mean10_094)
  (single mean10_095))))

private theorem mean10_104 : tested data10 dataPacked10 false 104 = true :=
  numericM104 Numeric.ok_10_104_a4 Numeric.ok_10_104_a3 Numeric.ok_10_104_a2 Numeric.ok_10_104_b4 Numeric.ok_10_104_b3 Numeric.ok_10_104_b2
private theorem mean10_105 : tested data10 dataPacked10 false 105 = true :=
  numericM105 Numeric.ok_10_105_a4 Numeric.ok_10_105_a3 Numeric.ok_10_105_a2 Numeric.ok_10_105_b4 Numeric.ok_10_105_b3 Numeric.ok_10_105_b2
private theorem mean10_106 : tested data10 dataPacked10 false 106 = true :=
  numericM106 Numeric.ok_10_106_a4 Numeric.ok_10_106_a3 Numeric.ok_10_106_a2 Numeric.ok_10_106_b4 Numeric.ok_10_106_b3 Numeric.ok_10_106_b2
private theorem mean10_107 : tested data10 dataPacked10 false 107 = true :=
  numericM107 Numeric.ok_10_107_a4 Numeric.ok_10_107_a3 Numeric.ok_10_107_a2 Numeric.ok_10_107_b4 Numeric.ok_10_107_b3 Numeric.ok_10_107_b2
private theorem mean10_108 : tested data10 dataPacked10 false 108 = true :=
  numericM108 Numeric.ok_10_108_a4 Numeric.ok_10_108_a3 Numeric.ok_10_108_a2 Numeric.ok_10_108_b4 Numeric.ok_10_108_b3 Numeric.ok_10_108_b2
private theorem mean10_109 : tested data10 dataPacked10 false 109 = true :=
  numericM109 Numeric.ok_10_109_a4 Numeric.ok_10_109_a3 Numeric.ok_10_109_a2 Numeric.ok_10_109_b4 Numeric.ok_10_109_b3 Numeric.ok_10_109_b2
private theorem mean10_110 : tested data10 dataPacked10 false 110 = true :=
  numericM110 Numeric.ok_10_110_a4 Numeric.ok_10_110_a3 Numeric.ok_10_110_a2 Numeric.ok_10_110_b4 Numeric.ok_10_110_b3 Numeric.ok_10_110_b2
private theorem mean10_111 : tested data10 dataPacked10 false 111 = true :=
  numericM111 Numeric.ok_10_111_a4 Numeric.ok_10_111_a3 Numeric.ok_10_111_a2 Numeric.ok_10_111_b4 Numeric.ok_10_111_b3 Numeric.ok_10_111_b2

theorem spanM10V104 : Segment data10 dataPacked10 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean10_104)
  (single mean10_105))
  (join 106 1 1
  (single mean10_106)
  (single mean10_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean10_108)
  (single mean10_109))
  (join 110 1 1
  (single mean10_110)
  (single mean10_111))))

private theorem mean10_112 : tested data10 dataPacked10 false 112 = true :=
  numericM112 Numeric.ok_10_112_a4 Numeric.ok_10_112_a3 Numeric.ok_10_112_a2 Numeric.ok_10_112_b4 Numeric.ok_10_112_b3 Numeric.ok_10_112_b2
private theorem mean10_113 : tested data10 dataPacked10 false 113 = true :=
  numericM113 Numeric.ok_10_113_a4 Numeric.ok_10_113_a3 Numeric.ok_10_113_a2 Numeric.ok_10_113_b4 Numeric.ok_10_113_b3 Numeric.ok_10_113_b2
private theorem mean10_114 : tested data10 dataPacked10 false 114 = true :=
  numericM114 Numeric.ok_10_114_a4 Numeric.ok_10_114_a3 Numeric.ok_10_114_a2 Numeric.ok_10_114_b4 Numeric.ok_10_114_b3 Numeric.ok_10_114_b2
private theorem mean10_115 : tested data10 dataPacked10 false 115 = true :=
  numericM115 Numeric.ok_10_115_a4 Numeric.ok_10_115_a3 Numeric.ok_10_115_a2 Numeric.ok_10_115_b4 Numeric.ok_10_115_b3 Numeric.ok_10_115_b2
private theorem mean10_116 : tested data10 dataPacked10 false 116 = true :=
  numericM116 Numeric.ok_10_116_a4 Numeric.ok_10_116_a3 Numeric.ok_10_116_a2 Numeric.ok_10_116_b4 Numeric.ok_10_116_b3 Numeric.ok_10_116_b2
private theorem mean10_117 : tested data10 dataPacked10 false 117 = true :=
  numericM117 Numeric.ok_10_117_a4 Numeric.ok_10_117_a3 Numeric.ok_10_117_a2 Numeric.ok_10_117_b4 Numeric.ok_10_117_b3 Numeric.ok_10_117_b2
private theorem mean10_118 : tested data10 dataPacked10 false 118 = true :=
  numericM118 Numeric.ok_10_118_a4 Numeric.ok_10_118_a3 Numeric.ok_10_118_a2 Numeric.ok_10_118_b4 Numeric.ok_10_118_b3 Numeric.ok_10_118_b2
private theorem mean10_119 : tested data10 dataPacked10 false 119 = true :=
  numericM119 Numeric.ok_10_119_a4 Numeric.ok_10_119_a3 Numeric.ok_10_119_a2 Numeric.ok_10_119_b4 Numeric.ok_10_119_b3 Numeric.ok_10_119_b2

theorem spanM10V112 : Segment data10 dataPacked10 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean10_112)
  (single mean10_113))
  (join 114 1 1
  (single mean10_114)
  (single mean10_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean10_116)
  (single mean10_117))
  (join 118 1 1
  (single mean10_118)
  (single mean10_119))))

private theorem mean10_120 : tested data10 dataPacked10 false 120 = true :=
  numericM120 Numeric.ok_10_120_a4 Numeric.ok_10_120_a3 Numeric.ok_10_120_a2 Numeric.ok_10_120_b4 Numeric.ok_10_120_b3 Numeric.ok_10_120_b2
private theorem mean10_121 : tested data10 dataPacked10 false 121 = true :=
  numericM121 Numeric.ok_10_121_a4 Numeric.ok_10_121_a3 Numeric.ok_10_121_a2 Numeric.ok_10_121_b4 Numeric.ok_10_121_b3 Numeric.ok_10_121_b2
private theorem mean10_122 : tested data10 dataPacked10 false 122 = true :=
  numericM122 Numeric.ok_10_122_a4 Numeric.ok_10_122_a3 Numeric.ok_10_122_a2 Numeric.ok_10_122_b4 Numeric.ok_10_122_b3 Numeric.ok_10_122_b2
private theorem mean10_123 : tested data10 dataPacked10 false 123 = true :=
  numericM123 Numeric.ok_10_123_a4 Numeric.ok_10_123_a3 Numeric.ok_10_123_a2 Numeric.ok_10_123_b4 Numeric.ok_10_123_b3 Numeric.ok_10_123_b2
private theorem mean10_124 : tested data10 dataPacked10 false 124 = true :=
  numericM124 Numeric.ok_10_124_a4 Numeric.ok_10_124_a3 Numeric.ok_10_124_a2 Numeric.ok_10_124_b4 Numeric.ok_10_124_b3 Numeric.ok_10_124_b2
private theorem mean10_125 : tested data10 dataPacked10 false 125 = true :=
  numericM125 Numeric.ok_10_125_a4 Numeric.ok_10_125_a3 Numeric.ok_10_125_a2 Numeric.ok_10_125_b4 Numeric.ok_10_125_b3 Numeric.ok_10_125_b2
private theorem mean10_126 : tested data10 dataPacked10 false 126 = true :=
  numericM126 Numeric.ok_10_126_a4 Numeric.ok_10_126_a3 Numeric.ok_10_126_a2 Numeric.ok_10_126_b4 Numeric.ok_10_126_b3 Numeric.ok_10_126_b2
private theorem mean10_127 : tested data10 dataPacked10 false 127 = true :=
  numericM127 Numeric.ok_10_127_a4 Numeric.ok_10_127_a3 Numeric.ok_10_127_a2 Numeric.ok_10_127_b4 Numeric.ok_10_127_b3 Numeric.ok_10_127_b2

theorem spanM10V120 : Segment data10 dataPacked10 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean10_120)
  (single mean10_121))
  (join 122 1 1
  (single mean10_122)
  (single mean10_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean10_124)
  (single mean10_125))
  (join 126 1 1
  (single mean10_126)
  (single mean10_127))))

private theorem mean10_128 : tested data10 dataPacked10 false 128 = true :=
  numericM128 Numeric.ok_10_128_a4 Numeric.ok_10_128_a3 Numeric.ok_10_128_a2 Numeric.ok_10_128_b4 Numeric.ok_10_128_b3 Numeric.ok_10_128_b2
private theorem mean10_129 : tested data10 dataPacked10 false 129 = true :=
  numericM129 Numeric.ok_10_129_a4 Numeric.ok_10_129_a3 Numeric.ok_10_129_a2 Numeric.ok_10_129_b4 Numeric.ok_10_129_b3 Numeric.ok_10_129_b2
private theorem mean10_130 : tested data10 dataPacked10 false 130 = true :=
  numericM130 Numeric.ok_10_130_a4 Numeric.ok_10_130_a3 Numeric.ok_10_130_a2 Numeric.ok_10_130_b4 Numeric.ok_10_130_b3 Numeric.ok_10_130_b2
private theorem mean10_131 : tested data10 dataPacked10 false 131 = true :=
  numericM131 Numeric.ok_10_131_a4 Numeric.ok_10_131_a3 Numeric.ok_10_131_a2 Numeric.ok_10_131_b4 Numeric.ok_10_131_b3 Numeric.ok_10_131_b2
private theorem mean10_132 : tested data10 dataPacked10 false 132 = true :=
  numericM132 Numeric.ok_10_132_a4 Numeric.ok_10_132_a3 Numeric.ok_10_132_a2 Numeric.ok_10_132_b4 Numeric.ok_10_132_b3 Numeric.ok_10_132_b2
private theorem mean10_133 : tested data10 dataPacked10 false 133 = true :=
  numericM133 Numeric.ok_10_133_a4 Numeric.ok_10_133_a3 Numeric.ok_10_133_a2 Numeric.ok_10_133_b4 Numeric.ok_10_133_b3 Numeric.ok_10_133_b2
private theorem mean10_134 : tested data10 dataPacked10 false 134 = true :=
  numericM134 Numeric.ok_10_134_a4 Numeric.ok_10_134_a3 Numeric.ok_10_134_a2 Numeric.ok_10_134_b4 Numeric.ok_10_134_b3 Numeric.ok_10_134_b2
private theorem mean10_135 : tested data10 dataPacked10 false 135 = true :=
  numericM135 Numeric.ok_10_135_a4 Numeric.ok_10_135_a3 Numeric.ok_10_135_a2 Numeric.ok_10_135_b4 Numeric.ok_10_135_b3 Numeric.ok_10_135_b2

theorem spanM10V128 : Segment data10 dataPacked10 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean10_128)
  (single mean10_129))
  (join 130 1 1
  (single mean10_130)
  (single mean10_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean10_132)
  (single mean10_133))
  (join 134 1 1
  (single mean10_134)
  (single mean10_135))))

private theorem mean10_136 : tested data10 dataPacked10 false 136 = true :=
  numericM136 Numeric.ok_10_136_a4 Numeric.ok_10_136_a3 Numeric.ok_10_136_a2 Numeric.ok_10_136_b4 Numeric.ok_10_136_b3 Numeric.ok_10_136_b2
private theorem mean10_137 : tested data10 dataPacked10 false 137 = true :=
  numericM137 Numeric.ok_10_137_a4 Numeric.ok_10_137_a3 Numeric.ok_10_137_a2 Numeric.ok_10_137_b4 Numeric.ok_10_137_b3 Numeric.ok_10_137_b2
private theorem mean10_138 : tested data10 dataPacked10 false 138 = true :=
  numericM138 Numeric.ok_10_138_a4 Numeric.ok_10_138_a3 Numeric.ok_10_138_a2 Numeric.ok_10_138_b4 Numeric.ok_10_138_b3 Numeric.ok_10_138_b2
private theorem mean10_139 : tested data10 dataPacked10 false 139 = true :=
  numericM139 Numeric.ok_10_139_a4 Numeric.ok_10_139_a3 Numeric.ok_10_139_a2 Numeric.ok_10_139_b4 Numeric.ok_10_139_b3 Numeric.ok_10_139_b2
private theorem mean10_140 : tested data10 dataPacked10 false 140 = true :=
  numericM140 Numeric.ok_10_140_a4 Numeric.ok_10_140_a3 Numeric.ok_10_140_a2 Numeric.ok_10_140_b4 Numeric.ok_10_140_b3 Numeric.ok_10_140_b2

theorem spanM10V136 : Segment data10 dataPacked10 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean10_136)
  (single mean10_137))
  (join 138 1 2
  (single mean10_138)
  (join 139 1 1
  (single mean10_139)
  (single mean10_140))))


end Reservations.Exterior.CertKernel.Mixed
