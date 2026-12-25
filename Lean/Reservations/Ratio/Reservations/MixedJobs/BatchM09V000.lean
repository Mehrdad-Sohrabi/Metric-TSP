import Reservations.MixVerify09
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M09V000
import Reservations.NumericMix.M09V008
import Reservations.NumericMix.M09V016
import Reservations.NumericMix.M09V024
import Reservations.NumericMix.M09V032
import Reservations.NumericMix.M09V040
import Reservations.NumericMix.M09V072
import Reservations.NumericMix.M09V120
import Reservations.NumericMix.M09V128
import Reservations.NumericMix.M09V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean09_000 : tested data09 dataPacked09 false 0 = true :=
  numericM000 Numeric.ok_09_000_a4 Numeric.ok_09_000_a3 Numeric.ok_09_000_a2 Numeric.ok_09_000_a1
private theorem mean09_001 : tested data09 dataPacked09 false 1 = true :=
  numericM001 Numeric.ok_09_001_a4 Numeric.ok_09_001_a3 Numeric.ok_09_001_a2 Numeric.ok_09_001_a1
private theorem mean09_002 : tested data09 dataPacked09 false 2 = true :=
  numericM002 Numeric.ok_09_002_a4 Numeric.ok_09_002_a3 Numeric.ok_09_002_a2 Numeric.ok_09_002_a1
private theorem mean09_003 : tested data09 dataPacked09 false 3 = true :=
  numericM003 Numeric.ok_09_003_a4 Numeric.ok_09_003_a3 Numeric.ok_09_003_a2 Numeric.ok_09_003_a1
private theorem mean09_004 : tested data09 dataPacked09 false 4 = true :=
  numericM004 Numeric.ok_09_004_a4 Numeric.ok_09_004_a3 Numeric.ok_09_004_a2 Numeric.ok_09_004_a1
private theorem mean09_005 : tested data09 dataPacked09 false 5 = true :=
  numericM005 Numeric.ok_09_005_a4 Numeric.ok_09_005_a3 Numeric.ok_09_005_a2 Numeric.ok_09_005_a1
private theorem mean09_006 : tested data09 dataPacked09 false 6 = true :=
  numericM006 Numeric.ok_09_006_a4 Numeric.ok_09_006_a3 Numeric.ok_09_006_a2 Numeric.ok_09_006_a1
private theorem mean09_007 : tested data09 dataPacked09 false 7 = true :=
  numericM007 Numeric.ok_09_007_a4 Numeric.ok_09_007_a3 Numeric.ok_09_007_a2 Numeric.ok_09_007_a1

theorem spanM09V000 : Segment data09 dataPacked09 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean09_000)
  (single mean09_001))
  (join 2 1 1
  (single mean09_002)
  (single mean09_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean09_004)
  (single mean09_005))
  (join 6 1 1
  (single mean09_006)
  (single mean09_007))))

private theorem mean09_008 : tested data09 dataPacked09 false 8 = true :=
  numericM008 Numeric.ok_09_008_a4 Numeric.ok_09_008_a3 Numeric.ok_09_008_a2 Numeric.ok_09_008_a1
private theorem mean09_009 : tested data09 dataPacked09 false 9 = true :=
  numericM009 Numeric.ok_09_009_a4 Numeric.ok_09_009_a3 Numeric.ok_09_009_a2 Numeric.ok_09_009_a1
private theorem mean09_010 : tested data09 dataPacked09 false 10 = true :=
  numericM010 Numeric.ok_09_010_a4 Numeric.ok_09_010_a3 Numeric.ok_09_010_a2 Numeric.ok_09_010_a1
private theorem mean09_011 : tested data09 dataPacked09 false 11 = true :=
  numericM011 Numeric.ok_09_011_a4 Numeric.ok_09_011_a3 Numeric.ok_09_011_a2 Numeric.ok_09_011_a1
private theorem mean09_012 : tested data09 dataPacked09 false 12 = true :=
  numericM012 Numeric.ok_09_012_a4 Numeric.ok_09_012_a3 Numeric.ok_09_012_a2 Numeric.ok_09_012_a1
private theorem mean09_013 : tested data09 dataPacked09 false 13 = true :=
  numericM013 Numeric.ok_09_013_a4 Numeric.ok_09_013_a3 Numeric.ok_09_013_a2 Numeric.ok_09_013_a1
private theorem mean09_014 : tested data09 dataPacked09 false 14 = true :=
  numericM014 Numeric.ok_09_014_a4 Numeric.ok_09_014_a3 Numeric.ok_09_014_a2 Numeric.ok_09_014_a1
private theorem mean09_015 : tested data09 dataPacked09 false 15 = true :=
  numericM015 Numeric.ok_09_015_a4 Numeric.ok_09_015_a3 Numeric.ok_09_015_a2 Numeric.ok_09_015_a1

theorem spanM09V008 : Segment data09 dataPacked09 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean09_008)
  (single mean09_009))
  (join 10 1 1
  (single mean09_010)
  (single mean09_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean09_012)
  (single mean09_013))
  (join 14 1 1
  (single mean09_014)
  (single mean09_015))))

private theorem mean09_016 : tested data09 dataPacked09 false 16 = true :=
  numericM016 Numeric.ok_09_016_a4 Numeric.ok_09_016_a3 Numeric.ok_09_016_a2 Numeric.ok_09_016_a1
private theorem mean09_017 : tested data09 dataPacked09 false 17 = true :=
  numericM017 Numeric.ok_09_017_a4 Numeric.ok_09_017_a3 Numeric.ok_09_017_a2 Numeric.ok_09_017_a1
private theorem mean09_018 : tested data09 dataPacked09 false 18 = true :=
  numericM018 Numeric.ok_09_018_a4 Numeric.ok_09_018_a3 Numeric.ok_09_018_a2 Numeric.ok_09_018_a1
private theorem mean09_019 : tested data09 dataPacked09 false 19 = true :=
  numericM019 Numeric.ok_09_019_a4 Numeric.ok_09_019_a3 Numeric.ok_09_019_a2 Numeric.ok_09_019_a1
private theorem mean09_020 : tested data09 dataPacked09 false 20 = true :=
  numericM020 Numeric.ok_09_020_a4 Numeric.ok_09_020_a3 Numeric.ok_09_020_a2 Numeric.ok_09_020_a1
private theorem mean09_021 : tested data09 dataPacked09 false 21 = true :=
  numericM021 Numeric.ok_09_021_a4 Numeric.ok_09_021_a3 Numeric.ok_09_021_a2 Numeric.ok_09_021_a1
private theorem mean09_022 : tested data09 dataPacked09 false 22 = true :=
  numericM022 Numeric.ok_09_022_a4 Numeric.ok_09_022_a3 Numeric.ok_09_022_a2 Numeric.ok_09_022_a1
private theorem mean09_023 : tested data09 dataPacked09 false 23 = true :=
  numericM023 Numeric.ok_09_023_a4 Numeric.ok_09_023_a3 Numeric.ok_09_023_a2 Numeric.ok_09_023_a1

theorem spanM09V016 : Segment data09 dataPacked09 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean09_016)
  (single mean09_017))
  (join 18 1 1
  (single mean09_018)
  (single mean09_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean09_020)
  (single mean09_021))
  (join 22 1 1
  (single mean09_022)
  (single mean09_023))))

private theorem mean09_024 : tested data09 dataPacked09 false 24 = true :=
  numericM024 Numeric.ok_09_024_a4 Numeric.ok_09_024_a3 Numeric.ok_09_024_a2 Numeric.ok_09_024_a1
private theorem mean09_025 : tested data09 dataPacked09 false 25 = true :=
  numericM025 Numeric.ok_09_025_a4 Numeric.ok_09_025_a3 Numeric.ok_09_025_a2 Numeric.ok_09_025_a1
private theorem mean09_026 : tested data09 dataPacked09 false 26 = true :=
  numericM026 Numeric.ok_09_026_a4 Numeric.ok_09_026_a3 Numeric.ok_09_026_a2 Numeric.ok_09_026_a1
private theorem mean09_027 : tested data09 dataPacked09 false 27 = true :=
  numericM027 Numeric.ok_09_027_a4 Numeric.ok_09_027_a3 Numeric.ok_09_027_a2 Numeric.ok_09_027_a1
private theorem mean09_028 : tested data09 dataPacked09 false 28 = true :=
  numericM028 Numeric.ok_09_028_a4 Numeric.ok_09_028_a3 Numeric.ok_09_028_a2 Numeric.ok_09_028_a1
private theorem mean09_029 : tested data09 dataPacked09 false 29 = true :=
  numericM029 Numeric.ok_09_029_a4 Numeric.ok_09_029_a3 Numeric.ok_09_029_a2 Numeric.ok_09_029_a1
private theorem mean09_030 : tested data09 dataPacked09 false 30 = true :=
  numericM030 Numeric.ok_09_030_a4 Numeric.ok_09_030_a3 Numeric.ok_09_030_a2 Numeric.ok_09_030_a1
private theorem mean09_031 : tested data09 dataPacked09 false 31 = true :=
  numericM031 Numeric.ok_09_031_a4 Numeric.ok_09_031_a3 Numeric.ok_09_031_a2 Numeric.ok_09_031_a1

theorem spanM09V024 : Segment data09 dataPacked09 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean09_024)
  (single mean09_025))
  (join 26 1 1
  (single mean09_026)
  (single mean09_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean09_028)
  (single mean09_029))
  (join 30 1 1
  (single mean09_030)
  (single mean09_031))))

private theorem mean09_032 : tested data09 dataPacked09 false 32 = true :=
  numericM032 Numeric.ok_09_032_a4 Numeric.ok_09_032_a3 Numeric.ok_09_032_a2 Numeric.ok_09_032_a1
private theorem mean09_033 : tested data09 dataPacked09 false 33 = true :=
  numericM033 Numeric.ok_09_033_a4 Numeric.ok_09_033_a3 Numeric.ok_09_033_a2 Numeric.ok_09_033_a1
private theorem mean09_034 : tested data09 dataPacked09 false 34 = true :=
  numericM034 Numeric.ok_09_034_a4 Numeric.ok_09_034_a3 Numeric.ok_09_034_a2 Numeric.ok_09_034_a1
private theorem mean09_035 : tested data09 dataPacked09 false 35 = true :=
  numericM035 Numeric.ok_09_035_a4 Numeric.ok_09_035_a3 Numeric.ok_09_035_a2 Numeric.ok_09_035_a1
private theorem mean09_036 : tested data09 dataPacked09 false 36 = true :=
  numericM036 Numeric.ok_09_036_a4 Numeric.ok_09_036_a3 Numeric.ok_09_036_a2 Numeric.ok_09_036_a1
private theorem mean09_037 : tested data09 dataPacked09 false 37 = true :=
  numericM037 Numeric.ok_09_037_a4 Numeric.ok_09_037_a3 Numeric.ok_09_037_a2 Numeric.ok_09_037_a1
private theorem mean09_038 : tested data09 dataPacked09 false 38 = true :=
  numericM038 Numeric.ok_09_038_a4 Numeric.ok_09_038_a3 Numeric.ok_09_038_a2 Numeric.ok_09_038_a1
private theorem mean09_039 : tested data09 dataPacked09 false 39 = true :=
  numericM039 Numeric.ok_09_039_a4 Numeric.ok_09_039_a3 Numeric.ok_09_039_a2 Numeric.ok_09_039_a1

theorem spanM09V032 : Segment data09 dataPacked09 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean09_032)
  (single mean09_033))
  (join 34 1 1
  (single mean09_034)
  (single mean09_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean09_036)
  (single mean09_037))
  (join 38 1 1
  (single mean09_038)
  (single mean09_039))))

private theorem mean09_040 : tested data09 dataPacked09 false 40 = true :=
  numericM040 Numeric.ok_09_040_a4 Numeric.ok_09_040_a3 Numeric.ok_09_040_a2 Numeric.ok_09_040_a1
private theorem mean09_041 : tested data09 dataPacked09 false 41 = true :=
  numericM041 Numeric.ok_09_041_a4 Numeric.ok_09_041_a3 Numeric.ok_09_041_a2 Numeric.ok_09_041_a1
private theorem mean09_042 : tested data09 dataPacked09 false 42 = true :=
  numericM042 Numeric.ok_09_042_a4 Numeric.ok_09_042_a3 Numeric.ok_09_042_a2 Numeric.ok_09_042_a1
private theorem mean09_043 : tested data09 dataPacked09 false 43 = true :=
  numericM043 Numeric.ok_09_043_a4 Numeric.ok_09_043_a3 Numeric.ok_09_043_a2 Numeric.ok_09_043_a1
private theorem mean09_044 : tested data09 dataPacked09 false 44 = true :=
  numericM044 Numeric.ok_09_044_a4 Numeric.ok_09_044_a3 Numeric.ok_09_044_a2 Numeric.ok_09_044_a1
private theorem mean09_045 : tested data09 dataPacked09 false 45 = true :=
  numericM045 Numeric.ok_09_045_a4 Numeric.ok_09_045_a3 Numeric.ok_09_045_a2 Numeric.ok_09_045_a1
private theorem mean09_046 : tested data09 dataPacked09 false 46 = true :=
  numericM046 Numeric.ok_09_046_a4 Numeric.ok_09_046_a3 Numeric.ok_09_046_a2 Numeric.ok_09_046_a1
private theorem mean09_047 : tested data09 dataPacked09 false 47 = true :=
  numericM047 Numeric.ok_09_047_a4 Numeric.ok_09_047_a3 Numeric.ok_09_047_a2 Numeric.ok_09_047_a1

theorem spanM09V040 : Segment data09 dataPacked09 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean09_040)
  (single mean09_041))
  (join 42 1 1
  (single mean09_042)
  (single mean09_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean09_044)
  (single mean09_045))
  (join 46 1 1
  (single mean09_046)
  (single mean09_047))))

private theorem mean09_072 : tested data09 dataPacked09 false 72 = true :=
  numericM072 Numeric.ok_09_072_a4 Numeric.ok_09_072_a3 Numeric.ok_09_072_a2 Numeric.ok_09_072_a1
private theorem mean09_073 : tested data09 dataPacked09 false 73 = true :=
  numericM073 Numeric.ok_09_073_a4 Numeric.ok_09_073_a3 Numeric.ok_09_073_a2 Numeric.ok_09_073_a1
private theorem mean09_074 : tested data09 dataPacked09 false 74 = true :=
  numericM074 Numeric.ok_09_074_a4 Numeric.ok_09_074_a3 Numeric.ok_09_074_a2 Numeric.ok_09_074_a1
private theorem mean09_075 : tested data09 dataPacked09 false 75 = true :=
  numericM075 Numeric.ok_09_075_a4 Numeric.ok_09_075_a3 Numeric.ok_09_075_a2 Numeric.ok_09_075_a1
private theorem mean09_076 : tested data09 dataPacked09 false 76 = true :=
  numericM076 Numeric.ok_09_076_a4 Numeric.ok_09_076_a3 Numeric.ok_09_076_a2 Numeric.ok_09_076_a1
private theorem mean09_077 : tested data09 dataPacked09 false 77 = true :=
  numericM077 Numeric.ok_09_077_a4 Numeric.ok_09_077_a3 Numeric.ok_09_077_a2 Numeric.ok_09_077_a1
private theorem mean09_078 : tested data09 dataPacked09 false 78 = true :=
  numericM078 Numeric.ok_09_078_a4 Numeric.ok_09_078_a3 Numeric.ok_09_078_a2 Numeric.ok_09_078_a1
private theorem mean09_079 : tested data09 dataPacked09 false 79 = true :=
  numericM079 Numeric.ok_09_079_a4 Numeric.ok_09_079_a3 Numeric.ok_09_079_a2 Numeric.ok_09_079_a1

theorem spanM09V072 : Segment data09 dataPacked09 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean09_072)
  (single mean09_073))
  (join 74 1 1
  (single mean09_074)
  (single mean09_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean09_076)
  (single mean09_077))
  (join 78 1 1
  (single mean09_078)
  (single mean09_079))))

private theorem mean09_120 : tested data09 dataPacked09 false 120 = true :=
  numericM120 Numeric.ok_09_120_a4 Numeric.ok_09_120_a3 Numeric.ok_09_120_a2 Numeric.ok_09_120_b4 Numeric.ok_09_120_b3 Numeric.ok_09_120_b2
private theorem mean09_121 : tested data09 dataPacked09 false 121 = true :=
  numericM121 Numeric.ok_09_121_a4 Numeric.ok_09_121_a3 Numeric.ok_09_121_a2 Numeric.ok_09_121_b4 Numeric.ok_09_121_b3 Numeric.ok_09_121_b2
private theorem mean09_122 : tested data09 dataPacked09 false 122 = true :=
  numericM122 Numeric.ok_09_122_a4 Numeric.ok_09_122_a3 Numeric.ok_09_122_a2 Numeric.ok_09_122_b4 Numeric.ok_09_122_b3 Numeric.ok_09_122_b2
private theorem mean09_123 : tested data09 dataPacked09 false 123 = true :=
  numericM123 Numeric.ok_09_123_a4 Numeric.ok_09_123_a3 Numeric.ok_09_123_a2 Numeric.ok_09_123_b4 Numeric.ok_09_123_b3 Numeric.ok_09_123_b2
private theorem mean09_124 : tested data09 dataPacked09 false 124 = true :=
  numericM124 Numeric.ok_09_124_a4 Numeric.ok_09_124_a3 Numeric.ok_09_124_a2 Numeric.ok_09_124_b4 Numeric.ok_09_124_b3 Numeric.ok_09_124_b2
private theorem mean09_125 : tested data09 dataPacked09 false 125 = true :=
  numericM125 Numeric.ok_09_125_a4 Numeric.ok_09_125_a3 Numeric.ok_09_125_a2 Numeric.ok_09_125_b4 Numeric.ok_09_125_b3 Numeric.ok_09_125_b2
private theorem mean09_126 : tested data09 dataPacked09 false 126 = true :=
  numericM126 Numeric.ok_09_126_a4 Numeric.ok_09_126_a3 Numeric.ok_09_126_a2 Numeric.ok_09_126_b4 Numeric.ok_09_126_b3 Numeric.ok_09_126_b2
private theorem mean09_127 : tested data09 dataPacked09 false 127 = true :=
  numericM127 Numeric.ok_09_127_a4 Numeric.ok_09_127_a3 Numeric.ok_09_127_a2 Numeric.ok_09_127_b4 Numeric.ok_09_127_b3 Numeric.ok_09_127_b2

theorem spanM09V120 : Segment data09 dataPacked09 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean09_120)
  (single mean09_121))
  (join 122 1 1
  (single mean09_122)
  (single mean09_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean09_124)
  (single mean09_125))
  (join 126 1 1
  (single mean09_126)
  (single mean09_127))))

private theorem mean09_128 : tested data09 dataPacked09 false 128 = true :=
  numericM128 Numeric.ok_09_128_a4 Numeric.ok_09_128_a3 Numeric.ok_09_128_a2 Numeric.ok_09_128_b4 Numeric.ok_09_128_b3 Numeric.ok_09_128_b2
private theorem mean09_129 : tested data09 dataPacked09 false 129 = true :=
  numericM129 Numeric.ok_09_129_a4 Numeric.ok_09_129_a3 Numeric.ok_09_129_a2 Numeric.ok_09_129_b4 Numeric.ok_09_129_b3 Numeric.ok_09_129_b2
private theorem mean09_130 : tested data09 dataPacked09 false 130 = true :=
  numericM130 Numeric.ok_09_130_a4 Numeric.ok_09_130_a3 Numeric.ok_09_130_a2 Numeric.ok_09_130_b4 Numeric.ok_09_130_b3 Numeric.ok_09_130_b2
private theorem mean09_131 : tested data09 dataPacked09 false 131 = true :=
  numericM131 Numeric.ok_09_131_a4 Numeric.ok_09_131_a3 Numeric.ok_09_131_a2 Numeric.ok_09_131_b4 Numeric.ok_09_131_b3 Numeric.ok_09_131_b2
private theorem mean09_132 : tested data09 dataPacked09 false 132 = true :=
  numericM132 Numeric.ok_09_132_a4 Numeric.ok_09_132_a3 Numeric.ok_09_132_a2 Numeric.ok_09_132_b4 Numeric.ok_09_132_b3 Numeric.ok_09_132_b2
private theorem mean09_133 : tested data09 dataPacked09 false 133 = true :=
  numericM133 Numeric.ok_09_133_a4 Numeric.ok_09_133_a3 Numeric.ok_09_133_a2 Numeric.ok_09_133_b4 Numeric.ok_09_133_b3 Numeric.ok_09_133_b2
private theorem mean09_134 : tested data09 dataPacked09 false 134 = true :=
  numericM134 Numeric.ok_09_134_a4 Numeric.ok_09_134_a3 Numeric.ok_09_134_a2 Numeric.ok_09_134_b4 Numeric.ok_09_134_b3 Numeric.ok_09_134_b2
private theorem mean09_135 : tested data09 dataPacked09 false 135 = true :=
  numericM135 Numeric.ok_09_135_a4 Numeric.ok_09_135_a3 Numeric.ok_09_135_a2 Numeric.ok_09_135_b4 Numeric.ok_09_135_b3 Numeric.ok_09_135_b2

theorem spanM09V128 : Segment data09 dataPacked09 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean09_128)
  (single mean09_129))
  (join 130 1 1
  (single mean09_130)
  (single mean09_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean09_132)
  (single mean09_133))
  (join 134 1 1
  (single mean09_134)
  (single mean09_135))))

private theorem mean09_136 : tested data09 dataPacked09 false 136 = true :=
  numericM136 Numeric.ok_09_136_a4 Numeric.ok_09_136_a3 Numeric.ok_09_136_a2 Numeric.ok_09_136_b4 Numeric.ok_09_136_b3 Numeric.ok_09_136_b2
private theorem mean09_137 : tested data09 dataPacked09 false 137 = true :=
  numericM137 Numeric.ok_09_137_a4 Numeric.ok_09_137_a3 Numeric.ok_09_137_a2 Numeric.ok_09_137_b4 Numeric.ok_09_137_b3 Numeric.ok_09_137_b2
private theorem mean09_138 : tested data09 dataPacked09 false 138 = true :=
  numericM138 Numeric.ok_09_138_a4 Numeric.ok_09_138_a3 Numeric.ok_09_138_a2 Numeric.ok_09_138_b4 Numeric.ok_09_138_b3 Numeric.ok_09_138_b2
private theorem mean09_139 : tested data09 dataPacked09 false 139 = true :=
  numericM139 Numeric.ok_09_139_a4 Numeric.ok_09_139_a3 Numeric.ok_09_139_a2 Numeric.ok_09_139_b4 Numeric.ok_09_139_b3 Numeric.ok_09_139_b2
private theorem mean09_140 : tested data09 dataPacked09 false 140 = true :=
  numericM140 Numeric.ok_09_140_a4 Numeric.ok_09_140_a3 Numeric.ok_09_140_a2 Numeric.ok_09_140_b4 Numeric.ok_09_140_b3 Numeric.ok_09_140_b2

theorem spanM09V136 : Segment data09 dataPacked09 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean09_136)
  (single mean09_137))
  (join 138 1 2
  (single mean09_138)
  (join 139 1 1
  (single mean09_139)
  (single mean09_140))))


end Reservations.Exterior.CertKernel.Mixed
