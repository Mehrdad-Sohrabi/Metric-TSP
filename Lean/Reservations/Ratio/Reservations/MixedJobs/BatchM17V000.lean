import Reservations.MixVerify17
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M17V000
import Reservations.NumericMix.M17V008
import Reservations.NumericMix.M17V016
import Reservations.NumericMix.M17V024
import Reservations.NumericMix.M17V032
import Reservations.NumericMix.M17V040
import Reservations.NumericMix.M17V072
import Reservations.NumericMix.M17V080
import Reservations.NumericMix.M17V112
import Reservations.NumericMix.M17V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean17_000 : tested data17 dataPacked17 false 0 = true :=
  numericM000 Numeric.ok_17_000_a4 Numeric.ok_17_000_a3 Numeric.ok_17_000_a2 Numeric.ok_17_000_a1
private theorem mean17_001 : tested data17 dataPacked17 false 1 = true :=
  numericM001 Numeric.ok_17_001_a4 Numeric.ok_17_001_a3 Numeric.ok_17_001_a2 Numeric.ok_17_001_a1
private theorem mean17_002 : tested data17 dataPacked17 false 2 = true :=
  numericM002 Numeric.ok_17_002_a4 Numeric.ok_17_002_a3 Numeric.ok_17_002_a2 Numeric.ok_17_002_a1
private theorem mean17_003 : tested data17 dataPacked17 false 3 = true :=
  numericM003 Numeric.ok_17_003_a4 Numeric.ok_17_003_a3 Numeric.ok_17_003_a2 Numeric.ok_17_003_a1
private theorem mean17_004 : tested data17 dataPacked17 false 4 = true :=
  numericM004 Numeric.ok_17_004_a4 Numeric.ok_17_004_a3 Numeric.ok_17_004_a2 Numeric.ok_17_004_a1
private theorem mean17_005 : tested data17 dataPacked17 false 5 = true :=
  numericM005 Numeric.ok_17_005_a4 Numeric.ok_17_005_a3 Numeric.ok_17_005_a2 Numeric.ok_17_005_a1
private theorem mean17_006 : tested data17 dataPacked17 false 6 = true :=
  numericM006 Numeric.ok_17_006_a4 Numeric.ok_17_006_a3 Numeric.ok_17_006_a2 Numeric.ok_17_006_a1
private theorem mean17_007 : tested data17 dataPacked17 false 7 = true :=
  numericM007 Numeric.ok_17_007_a4 Numeric.ok_17_007_a3 Numeric.ok_17_007_a2 Numeric.ok_17_007_a1

theorem spanM17V000 : Segment data17 dataPacked17 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean17_000)
  (single mean17_001))
  (join 2 1 1
  (single mean17_002)
  (single mean17_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean17_004)
  (single mean17_005))
  (join 6 1 1
  (single mean17_006)
  (single mean17_007))))

private theorem mean17_008 : tested data17 dataPacked17 false 8 = true :=
  numericM008 Numeric.ok_17_008_a4 Numeric.ok_17_008_a3 Numeric.ok_17_008_a2 Numeric.ok_17_008_a1
private theorem mean17_009 : tested data17 dataPacked17 false 9 = true :=
  numericM009 Numeric.ok_17_009_a4 Numeric.ok_17_009_a3 Numeric.ok_17_009_a2 Numeric.ok_17_009_a1
private theorem mean17_010 : tested data17 dataPacked17 false 10 = true :=
  numericM010 Numeric.ok_17_010_a4 Numeric.ok_17_010_a3 Numeric.ok_17_010_a2 Numeric.ok_17_010_a1
private theorem mean17_011 : tested data17 dataPacked17 false 11 = true :=
  numericM011 Numeric.ok_17_011_a4 Numeric.ok_17_011_a3 Numeric.ok_17_011_a2 Numeric.ok_17_011_a1
private theorem mean17_012 : tested data17 dataPacked17 false 12 = true :=
  numericM012 Numeric.ok_17_012_a4 Numeric.ok_17_012_a3 Numeric.ok_17_012_a2 Numeric.ok_17_012_a1
private theorem mean17_013 : tested data17 dataPacked17 false 13 = true :=
  numericM013 Numeric.ok_17_013_a4 Numeric.ok_17_013_a3 Numeric.ok_17_013_a2 Numeric.ok_17_013_a1
private theorem mean17_014 : tested data17 dataPacked17 false 14 = true :=
  numericM014 Numeric.ok_17_014_a4 Numeric.ok_17_014_a3 Numeric.ok_17_014_a2 Numeric.ok_17_014_a1
private theorem mean17_015 : tested data17 dataPacked17 false 15 = true :=
  numericM015 Numeric.ok_17_015_a4 Numeric.ok_17_015_a3 Numeric.ok_17_015_a2 Numeric.ok_17_015_a1

theorem spanM17V008 : Segment data17 dataPacked17 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean17_008)
  (single mean17_009))
  (join 10 1 1
  (single mean17_010)
  (single mean17_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean17_012)
  (single mean17_013))
  (join 14 1 1
  (single mean17_014)
  (single mean17_015))))

private theorem mean17_016 : tested data17 dataPacked17 false 16 = true :=
  numericM016 Numeric.ok_17_016_a4 Numeric.ok_17_016_a3 Numeric.ok_17_016_a2 Numeric.ok_17_016_a1
private theorem mean17_017 : tested data17 dataPacked17 false 17 = true :=
  numericM017 Numeric.ok_17_017_a4 Numeric.ok_17_017_a3 Numeric.ok_17_017_a2 Numeric.ok_17_017_a1
private theorem mean17_018 : tested data17 dataPacked17 false 18 = true :=
  numericM018 Numeric.ok_17_018_a4 Numeric.ok_17_018_a3 Numeric.ok_17_018_a2 Numeric.ok_17_018_a1
private theorem mean17_019 : tested data17 dataPacked17 false 19 = true :=
  numericM019 Numeric.ok_17_019_a4 Numeric.ok_17_019_a3 Numeric.ok_17_019_a2 Numeric.ok_17_019_a1
private theorem mean17_020 : tested data17 dataPacked17 false 20 = true :=
  numericM020 Numeric.ok_17_020_a4 Numeric.ok_17_020_a3 Numeric.ok_17_020_a2 Numeric.ok_17_020_a1
private theorem mean17_021 : tested data17 dataPacked17 false 21 = true :=
  numericM021 Numeric.ok_17_021_a4 Numeric.ok_17_021_a3 Numeric.ok_17_021_a2 Numeric.ok_17_021_a1
private theorem mean17_022 : tested data17 dataPacked17 false 22 = true :=
  numericM022 Numeric.ok_17_022_a4 Numeric.ok_17_022_a3 Numeric.ok_17_022_a2 Numeric.ok_17_022_a1
private theorem mean17_023 : tested data17 dataPacked17 false 23 = true :=
  numericM023 Numeric.ok_17_023_a4 Numeric.ok_17_023_a3 Numeric.ok_17_023_a2 Numeric.ok_17_023_a1

theorem spanM17V016 : Segment data17 dataPacked17 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean17_016)
  (single mean17_017))
  (join 18 1 1
  (single mean17_018)
  (single mean17_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean17_020)
  (single mean17_021))
  (join 22 1 1
  (single mean17_022)
  (single mean17_023))))

private theorem mean17_024 : tested data17 dataPacked17 false 24 = true :=
  numericM024 Numeric.ok_17_024_a4 Numeric.ok_17_024_a3 Numeric.ok_17_024_a2 Numeric.ok_17_024_a1
private theorem mean17_025 : tested data17 dataPacked17 false 25 = true :=
  numericM025 Numeric.ok_17_025_a4 Numeric.ok_17_025_a3 Numeric.ok_17_025_a2 Numeric.ok_17_025_a1
private theorem mean17_026 : tested data17 dataPacked17 false 26 = true :=
  numericM026 Numeric.ok_17_026_a4 Numeric.ok_17_026_a3 Numeric.ok_17_026_a2 Numeric.ok_17_026_a1
private theorem mean17_027 : tested data17 dataPacked17 false 27 = true :=
  numericM027 Numeric.ok_17_027_a4 Numeric.ok_17_027_a3 Numeric.ok_17_027_a2 Numeric.ok_17_027_a1
private theorem mean17_028 : tested data17 dataPacked17 false 28 = true :=
  numericM028 Numeric.ok_17_028_a4 Numeric.ok_17_028_a3 Numeric.ok_17_028_a2 Numeric.ok_17_028_a1
private theorem mean17_029 : tested data17 dataPacked17 false 29 = true :=
  numericM029 Numeric.ok_17_029_a4 Numeric.ok_17_029_a3 Numeric.ok_17_029_a2 Numeric.ok_17_029_a1
private theorem mean17_030 : tested data17 dataPacked17 false 30 = true :=
  numericM030 Numeric.ok_17_030_a4 Numeric.ok_17_030_a3 Numeric.ok_17_030_a2 Numeric.ok_17_030_a1
private theorem mean17_031 : tested data17 dataPacked17 false 31 = true :=
  numericM031 Numeric.ok_17_031_a4 Numeric.ok_17_031_a3 Numeric.ok_17_031_a2 Numeric.ok_17_031_a1

theorem spanM17V024 : Segment data17 dataPacked17 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean17_024)
  (single mean17_025))
  (join 26 1 1
  (single mean17_026)
  (single mean17_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean17_028)
  (single mean17_029))
  (join 30 1 1
  (single mean17_030)
  (single mean17_031))))

private theorem mean17_032 : tested data17 dataPacked17 false 32 = true :=
  numericM032 Numeric.ok_17_032_a4 Numeric.ok_17_032_a3 Numeric.ok_17_032_a2 Numeric.ok_17_032_a1
private theorem mean17_033 : tested data17 dataPacked17 false 33 = true :=
  numericM033 Numeric.ok_17_033_a4 Numeric.ok_17_033_a3 Numeric.ok_17_033_a2 Numeric.ok_17_033_a1
private theorem mean17_034 : tested data17 dataPacked17 false 34 = true :=
  numericM034 Numeric.ok_17_034_a4 Numeric.ok_17_034_a3 Numeric.ok_17_034_a2 Numeric.ok_17_034_a1
private theorem mean17_035 : tested data17 dataPacked17 false 35 = true :=
  numericM035 Numeric.ok_17_035_a4 Numeric.ok_17_035_a3 Numeric.ok_17_035_a2 Numeric.ok_17_035_a1
private theorem mean17_036 : tested data17 dataPacked17 false 36 = true :=
  numericM036 Numeric.ok_17_036_a4 Numeric.ok_17_036_a3 Numeric.ok_17_036_a2 Numeric.ok_17_036_a1
private theorem mean17_037 : tested data17 dataPacked17 false 37 = true :=
  numericM037 Numeric.ok_17_037_a4 Numeric.ok_17_037_a3 Numeric.ok_17_037_a2 Numeric.ok_17_037_a1
private theorem mean17_038 : tested data17 dataPacked17 false 38 = true :=
  numericM038 Numeric.ok_17_038_a4 Numeric.ok_17_038_a3 Numeric.ok_17_038_a2 Numeric.ok_17_038_a1
private theorem mean17_039 : tested data17 dataPacked17 false 39 = true :=
  numericM039 Numeric.ok_17_039_a4 Numeric.ok_17_039_a3 Numeric.ok_17_039_a2 Numeric.ok_17_039_a1

theorem spanM17V032 : Segment data17 dataPacked17 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean17_032)
  (single mean17_033))
  (join 34 1 1
  (single mean17_034)
  (single mean17_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean17_036)
  (single mean17_037))
  (join 38 1 1
  (single mean17_038)
  (single mean17_039))))

private theorem mean17_040 : tested data17 dataPacked17 false 40 = true :=
  numericM040 Numeric.ok_17_040_a4 Numeric.ok_17_040_a3 Numeric.ok_17_040_a2 Numeric.ok_17_040_a1
private theorem mean17_041 : tested data17 dataPacked17 false 41 = true :=
  numericM041 Numeric.ok_17_041_a4 Numeric.ok_17_041_a3 Numeric.ok_17_041_a2 Numeric.ok_17_041_a1
private theorem mean17_042 : tested data17 dataPacked17 false 42 = true :=
  numericM042 Numeric.ok_17_042_a4 Numeric.ok_17_042_a3 Numeric.ok_17_042_a2 Numeric.ok_17_042_a1
private theorem mean17_043 : tested data17 dataPacked17 false 43 = true :=
  numericM043 Numeric.ok_17_043_a4 Numeric.ok_17_043_a3 Numeric.ok_17_043_a2 Numeric.ok_17_043_a1
private theorem mean17_044 : tested data17 dataPacked17 false 44 = true :=
  numericM044 Numeric.ok_17_044_a4 Numeric.ok_17_044_a3 Numeric.ok_17_044_a2 Numeric.ok_17_044_a1
private theorem mean17_045 : tested data17 dataPacked17 false 45 = true :=
  numericM045 Numeric.ok_17_045_a4 Numeric.ok_17_045_a3 Numeric.ok_17_045_a2 Numeric.ok_17_045_a1
private theorem mean17_046 : tested data17 dataPacked17 false 46 = true :=
  numericM046 Numeric.ok_17_046_a4 Numeric.ok_17_046_a3 Numeric.ok_17_046_a2 Numeric.ok_17_046_a1
private theorem mean17_047 : tested data17 dataPacked17 false 47 = true :=
  numericM047 Numeric.ok_17_047_a4 Numeric.ok_17_047_a3 Numeric.ok_17_047_a2 Numeric.ok_17_047_a1

theorem spanM17V040 : Segment data17 dataPacked17 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean17_040)
  (single mean17_041))
  (join 42 1 1
  (single mean17_042)
  (single mean17_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean17_044)
  (single mean17_045))
  (join 46 1 1
  (single mean17_046)
  (single mean17_047))))

private theorem mean17_072 : tested data17 dataPacked17 false 72 = true :=
  numericM072 Numeric.ok_17_072_a4 Numeric.ok_17_072_a3 Numeric.ok_17_072_a2 Numeric.ok_17_072_a1
private theorem mean17_073 : tested data17 dataPacked17 false 73 = true :=
  numericM073 Numeric.ok_17_073_a4 Numeric.ok_17_073_a3 Numeric.ok_17_073_a2 Numeric.ok_17_073_a1
private theorem mean17_074 : tested data17 dataPacked17 false 74 = true :=
  numericM074 Numeric.ok_17_074_a4 Numeric.ok_17_074_a3 Numeric.ok_17_074_a2 Numeric.ok_17_074_a1
private theorem mean17_075 : tested data17 dataPacked17 false 75 = true :=
  numericM075 Numeric.ok_17_075_a4 Numeric.ok_17_075_a3 Numeric.ok_17_075_a2 Numeric.ok_17_075_a1
private theorem mean17_076 : tested data17 dataPacked17 false 76 = true :=
  numericM076 Numeric.ok_17_076_a4 Numeric.ok_17_076_a3 Numeric.ok_17_076_a2 Numeric.ok_17_076_a1
private theorem mean17_077 : tested data17 dataPacked17 false 77 = true :=
  numericM077 Numeric.ok_17_077_a4 Numeric.ok_17_077_a3 Numeric.ok_17_077_a2 Numeric.ok_17_077_a1
private theorem mean17_078 : tested data17 dataPacked17 false 78 = true :=
  numericM078 Numeric.ok_17_078_a4 Numeric.ok_17_078_a3 Numeric.ok_17_078_a2 Numeric.ok_17_078_a1
private theorem mean17_079 : tested data17 dataPacked17 false 79 = true :=
  numericM079 Numeric.ok_17_079_a4 Numeric.ok_17_079_a3 Numeric.ok_17_079_a2 Numeric.ok_17_079_a1

theorem spanM17V072 : Segment data17 dataPacked17 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean17_072)
  (single mean17_073))
  (join 74 1 1
  (single mean17_074)
  (single mean17_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean17_076)
  (single mean17_077))
  (join 78 1 1
  (single mean17_078)
  (single mean17_079))))

private theorem mean17_080 : tested data17 dataPacked17 false 80 = true :=
  numericM080 Numeric.ok_17_080_a4 Numeric.ok_17_080_a3 Numeric.ok_17_080_a2 Numeric.ok_17_080_a1
private theorem mean17_081 : tested data17 dataPacked17 false 81 = true :=
  numericM081 Numeric.ok_17_081_a4 Numeric.ok_17_081_a3 Numeric.ok_17_081_a2 Numeric.ok_17_081_a1
private theorem mean17_082 : tested data17 dataPacked17 false 82 = true :=
  numericM082 Numeric.ok_17_082_a4 Numeric.ok_17_082_a3 Numeric.ok_17_082_a2 Numeric.ok_17_082_a1
private theorem mean17_083 : tested data17 dataPacked17 false 83 = true :=
  numericM083 Numeric.ok_17_083_a4 Numeric.ok_17_083_a3 Numeric.ok_17_083_a2 Numeric.ok_17_083_a1
private theorem mean17_084 : tested data17 dataPacked17 false 84 = true :=
  numericM084 Numeric.ok_17_084_a4 Numeric.ok_17_084_a3 Numeric.ok_17_084_a2 Numeric.ok_17_084_a1
private theorem mean17_085 : tested data17 dataPacked17 false 85 = true :=
  numericM085 Numeric.ok_17_085_a4 Numeric.ok_17_085_a3 Numeric.ok_17_085_a2 Numeric.ok_17_085_a1
private theorem mean17_086 : tested data17 dataPacked17 false 86 = true :=
  numericM086 Numeric.ok_17_086_a4 Numeric.ok_17_086_a3 Numeric.ok_17_086_a2 Numeric.ok_17_086_a1
private theorem mean17_087 : tested data17 dataPacked17 false 87 = true :=
  numericM087 Numeric.ok_17_087_a4 Numeric.ok_17_087_a3 Numeric.ok_17_087_a2 Numeric.ok_17_087_a1

theorem spanM17V080 : Segment data17 dataPacked17 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean17_080)
  (single mean17_081))
  (join 82 1 1
  (single mean17_082)
  (single mean17_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean17_084)
  (single mean17_085))
  (join 86 1 1
  (single mean17_086)
  (single mean17_087))))

private theorem mean17_112 : tested data17 dataPacked17 false 112 = true :=
  numericM112 Numeric.ok_17_112_a4 Numeric.ok_17_112_a3 Numeric.ok_17_112_a2 Numeric.ok_17_112_b4 Numeric.ok_17_112_b3 Numeric.ok_17_112_b2
private theorem mean17_113 : tested data17 dataPacked17 false 113 = true :=
  numericM113 Numeric.ok_17_113_a4 Numeric.ok_17_113_a3 Numeric.ok_17_113_a2 Numeric.ok_17_113_b4 Numeric.ok_17_113_b3 Numeric.ok_17_113_b2
private theorem mean17_114 : tested data17 dataPacked17 false 114 = true :=
  numericM114 Numeric.ok_17_114_a4 Numeric.ok_17_114_a3 Numeric.ok_17_114_a2 Numeric.ok_17_114_b4 Numeric.ok_17_114_b3 Numeric.ok_17_114_b2
private theorem mean17_115 : tested data17 dataPacked17 false 115 = true :=
  numericM115 Numeric.ok_17_115_a4 Numeric.ok_17_115_a3 Numeric.ok_17_115_a2 Numeric.ok_17_115_b4 Numeric.ok_17_115_b3 Numeric.ok_17_115_b2
private theorem mean17_116 : tested data17 dataPacked17 false 116 = true :=
  numericM116 Numeric.ok_17_116_a4 Numeric.ok_17_116_a3 Numeric.ok_17_116_a2 Numeric.ok_17_116_b4 Numeric.ok_17_116_b3 Numeric.ok_17_116_b2
private theorem mean17_117 : tested data17 dataPacked17 false 117 = true :=
  numericM117 Numeric.ok_17_117_a4 Numeric.ok_17_117_a3 Numeric.ok_17_117_a2 Numeric.ok_17_117_b4 Numeric.ok_17_117_b3 Numeric.ok_17_117_b2
private theorem mean17_118 : tested data17 dataPacked17 false 118 = true :=
  numericM118 Numeric.ok_17_118_a4 Numeric.ok_17_118_a3 Numeric.ok_17_118_a2 Numeric.ok_17_118_b4 Numeric.ok_17_118_b3 Numeric.ok_17_118_b2
private theorem mean17_119 : tested data17 dataPacked17 false 119 = true :=
  numericM119 Numeric.ok_17_119_a4 Numeric.ok_17_119_a3 Numeric.ok_17_119_a2 Numeric.ok_17_119_b4 Numeric.ok_17_119_b3 Numeric.ok_17_119_b2

theorem spanM17V112 : Segment data17 dataPacked17 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean17_112)
  (single mean17_113))
  (join 114 1 1
  (single mean17_114)
  (single mean17_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean17_116)
  (single mean17_117))
  (join 118 1 1
  (single mean17_118)
  (single mean17_119))))

private theorem mean17_136 : tested data17 dataPacked17 false 136 = true :=
  numericM136 Numeric.ok_17_136_a4 Numeric.ok_17_136_a3 Numeric.ok_17_136_a2 Numeric.ok_17_136_b4 Numeric.ok_17_136_b3 Numeric.ok_17_136_b2
private theorem mean17_137 : tested data17 dataPacked17 false 137 = true :=
  numericM137 Numeric.ok_17_137_a4 Numeric.ok_17_137_a3 Numeric.ok_17_137_a2 Numeric.ok_17_137_b4 Numeric.ok_17_137_b3 Numeric.ok_17_137_b2
private theorem mean17_138 : tested data17 dataPacked17 false 138 = true :=
  numericM138 Numeric.ok_17_138_a4 Numeric.ok_17_138_a3 Numeric.ok_17_138_a2 Numeric.ok_17_138_b4 Numeric.ok_17_138_b3 Numeric.ok_17_138_b2
private theorem mean17_139 : tested data17 dataPacked17 false 139 = true :=
  numericM139 Numeric.ok_17_139_a4 Numeric.ok_17_139_a3 Numeric.ok_17_139_a2 Numeric.ok_17_139_b4 Numeric.ok_17_139_b3 Numeric.ok_17_139_b2
private theorem mean17_140 : tested data17 dataPacked17 false 140 = true :=
  numericM140 Numeric.ok_17_140_a4 Numeric.ok_17_140_a3 Numeric.ok_17_140_a2 Numeric.ok_17_140_b4 Numeric.ok_17_140_b3 Numeric.ok_17_140_b2

theorem spanM17V136 : Segment data17 dataPacked17 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean17_136)
  (single mean17_137))
  (join 138 1 2
  (single mean17_138)
  (join 139 1 1
  (single mean17_139)
  (single mean17_140))))


end Reservations.Exterior.CertKernel.Mixed
