import Reservations.MixVerify21
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M21V000
import Reservations.NumericMix.M21V008
import Reservations.NumericMix.M21V016
import Reservations.NumericMix.M21V024
import Reservations.NumericMix.M21V032
import Reservations.NumericMix.M21V040
import Reservations.NumericMix.M21V048
import Reservations.NumericMix.M21V112
import Reservations.NumericMix.M21V120
import Reservations.NumericMix.M21V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean21_000 : tested data21 dataPacked21 false 0 = true :=
  numericM000 Numeric.ok_21_000_a4 Numeric.ok_21_000_a3 Numeric.ok_21_000_a2 Numeric.ok_21_000_a1
private theorem mean21_001 : tested data21 dataPacked21 false 1 = true :=
  numericM001 Numeric.ok_21_001_a4 Numeric.ok_21_001_a3 Numeric.ok_21_001_a2 Numeric.ok_21_001_a1
private theorem mean21_002 : tested data21 dataPacked21 false 2 = true :=
  numericM002 Numeric.ok_21_002_a4 Numeric.ok_21_002_a3 Numeric.ok_21_002_a2 Numeric.ok_21_002_a1
private theorem mean21_003 : tested data21 dataPacked21 false 3 = true :=
  numericM003 Numeric.ok_21_003_a4 Numeric.ok_21_003_a3 Numeric.ok_21_003_a2 Numeric.ok_21_003_a1
private theorem mean21_004 : tested data21 dataPacked21 false 4 = true :=
  numericM004 Numeric.ok_21_004_a4 Numeric.ok_21_004_a3 Numeric.ok_21_004_a2 Numeric.ok_21_004_a1
private theorem mean21_005 : tested data21 dataPacked21 false 5 = true :=
  numericM005 Numeric.ok_21_005_a4 Numeric.ok_21_005_a3 Numeric.ok_21_005_a2 Numeric.ok_21_005_a1
private theorem mean21_006 : tested data21 dataPacked21 false 6 = true :=
  numericM006 Numeric.ok_21_006_a4 Numeric.ok_21_006_a3 Numeric.ok_21_006_a2 Numeric.ok_21_006_a1
private theorem mean21_007 : tested data21 dataPacked21 false 7 = true :=
  numericM007 Numeric.ok_21_007_a4 Numeric.ok_21_007_a3 Numeric.ok_21_007_a2 Numeric.ok_21_007_a1

theorem spanM21V000 : Segment data21 dataPacked21 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean21_000)
  (single mean21_001))
  (join 2 1 1
  (single mean21_002)
  (single mean21_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean21_004)
  (single mean21_005))
  (join 6 1 1
  (single mean21_006)
  (single mean21_007))))

private theorem mean21_008 : tested data21 dataPacked21 false 8 = true :=
  numericM008 Numeric.ok_21_008_a4 Numeric.ok_21_008_a3 Numeric.ok_21_008_a2 Numeric.ok_21_008_a1
private theorem mean21_009 : tested data21 dataPacked21 false 9 = true :=
  numericM009 Numeric.ok_21_009_a4 Numeric.ok_21_009_a3 Numeric.ok_21_009_a2 Numeric.ok_21_009_a1
private theorem mean21_010 : tested data21 dataPacked21 false 10 = true :=
  numericM010 Numeric.ok_21_010_a4 Numeric.ok_21_010_a3 Numeric.ok_21_010_a2 Numeric.ok_21_010_a1
private theorem mean21_011 : tested data21 dataPacked21 false 11 = true :=
  numericM011 Numeric.ok_21_011_a4 Numeric.ok_21_011_a3 Numeric.ok_21_011_a2 Numeric.ok_21_011_a1
private theorem mean21_012 : tested data21 dataPacked21 false 12 = true :=
  numericM012 Numeric.ok_21_012_a4 Numeric.ok_21_012_a3 Numeric.ok_21_012_a2 Numeric.ok_21_012_a1
private theorem mean21_013 : tested data21 dataPacked21 false 13 = true :=
  numericM013 Numeric.ok_21_013_a4 Numeric.ok_21_013_a3 Numeric.ok_21_013_a2 Numeric.ok_21_013_a1
private theorem mean21_014 : tested data21 dataPacked21 false 14 = true :=
  numericM014 Numeric.ok_21_014_a4 Numeric.ok_21_014_a3 Numeric.ok_21_014_a2 Numeric.ok_21_014_a1
private theorem mean21_015 : tested data21 dataPacked21 false 15 = true :=
  numericM015 Numeric.ok_21_015_a4 Numeric.ok_21_015_a3 Numeric.ok_21_015_a2 Numeric.ok_21_015_a1

theorem spanM21V008 : Segment data21 dataPacked21 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean21_008)
  (single mean21_009))
  (join 10 1 1
  (single mean21_010)
  (single mean21_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean21_012)
  (single mean21_013))
  (join 14 1 1
  (single mean21_014)
  (single mean21_015))))

private theorem mean21_016 : tested data21 dataPacked21 false 16 = true :=
  numericM016 Numeric.ok_21_016_a4 Numeric.ok_21_016_a3 Numeric.ok_21_016_a2 Numeric.ok_21_016_a1
private theorem mean21_017 : tested data21 dataPacked21 false 17 = true :=
  numericM017 Numeric.ok_21_017_a4 Numeric.ok_21_017_a3 Numeric.ok_21_017_a2 Numeric.ok_21_017_a1
private theorem mean21_018 : tested data21 dataPacked21 false 18 = true :=
  numericM018 Numeric.ok_21_018_a4 Numeric.ok_21_018_a3 Numeric.ok_21_018_a2 Numeric.ok_21_018_a1
private theorem mean21_019 : tested data21 dataPacked21 false 19 = true :=
  numericM019 Numeric.ok_21_019_a4 Numeric.ok_21_019_a3 Numeric.ok_21_019_a2 Numeric.ok_21_019_a1
private theorem mean21_020 : tested data21 dataPacked21 false 20 = true :=
  numericM020 Numeric.ok_21_020_a4 Numeric.ok_21_020_a3 Numeric.ok_21_020_a2 Numeric.ok_21_020_a1
private theorem mean21_021 : tested data21 dataPacked21 false 21 = true :=
  numericM021 Numeric.ok_21_021_a4 Numeric.ok_21_021_a3 Numeric.ok_21_021_a2 Numeric.ok_21_021_a1
private theorem mean21_022 : tested data21 dataPacked21 false 22 = true :=
  numericM022 Numeric.ok_21_022_a4 Numeric.ok_21_022_a3 Numeric.ok_21_022_a2 Numeric.ok_21_022_a1
private theorem mean21_023 : tested data21 dataPacked21 false 23 = true :=
  numericM023 Numeric.ok_21_023_a4 Numeric.ok_21_023_a3 Numeric.ok_21_023_a2 Numeric.ok_21_023_a1

theorem spanM21V016 : Segment data21 dataPacked21 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean21_016)
  (single mean21_017))
  (join 18 1 1
  (single mean21_018)
  (single mean21_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean21_020)
  (single mean21_021))
  (join 22 1 1
  (single mean21_022)
  (single mean21_023))))

private theorem mean21_024 : tested data21 dataPacked21 false 24 = true :=
  numericM024 Numeric.ok_21_024_a4 Numeric.ok_21_024_a3 Numeric.ok_21_024_a2 Numeric.ok_21_024_a1
private theorem mean21_025 : tested data21 dataPacked21 false 25 = true :=
  numericM025 Numeric.ok_21_025_a4 Numeric.ok_21_025_a3 Numeric.ok_21_025_a2 Numeric.ok_21_025_a1
private theorem mean21_026 : tested data21 dataPacked21 false 26 = true :=
  numericM026 Numeric.ok_21_026_a4 Numeric.ok_21_026_a3 Numeric.ok_21_026_a2 Numeric.ok_21_026_a1
private theorem mean21_027 : tested data21 dataPacked21 false 27 = true :=
  numericM027 Numeric.ok_21_027_a4 Numeric.ok_21_027_a3 Numeric.ok_21_027_a2 Numeric.ok_21_027_a1
private theorem mean21_028 : tested data21 dataPacked21 false 28 = true :=
  numericM028 Numeric.ok_21_028_a4 Numeric.ok_21_028_a3 Numeric.ok_21_028_a2 Numeric.ok_21_028_a1
private theorem mean21_029 : tested data21 dataPacked21 false 29 = true :=
  numericM029 Numeric.ok_21_029_a4 Numeric.ok_21_029_a3 Numeric.ok_21_029_a2 Numeric.ok_21_029_a1
private theorem mean21_030 : tested data21 dataPacked21 false 30 = true :=
  numericM030 Numeric.ok_21_030_a4 Numeric.ok_21_030_a3 Numeric.ok_21_030_a2 Numeric.ok_21_030_a1
private theorem mean21_031 : tested data21 dataPacked21 false 31 = true :=
  numericM031 Numeric.ok_21_031_a4 Numeric.ok_21_031_a3 Numeric.ok_21_031_a2 Numeric.ok_21_031_a1

theorem spanM21V024 : Segment data21 dataPacked21 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean21_024)
  (single mean21_025))
  (join 26 1 1
  (single mean21_026)
  (single mean21_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean21_028)
  (single mean21_029))
  (join 30 1 1
  (single mean21_030)
  (single mean21_031))))

private theorem mean21_032 : tested data21 dataPacked21 false 32 = true :=
  numericM032 Numeric.ok_21_032_a4 Numeric.ok_21_032_a3 Numeric.ok_21_032_a2 Numeric.ok_21_032_a1
private theorem mean21_033 : tested data21 dataPacked21 false 33 = true :=
  numericM033 Numeric.ok_21_033_a4 Numeric.ok_21_033_a3 Numeric.ok_21_033_a2 Numeric.ok_21_033_a1
private theorem mean21_034 : tested data21 dataPacked21 false 34 = true :=
  numericM034 Numeric.ok_21_034_a4 Numeric.ok_21_034_a3 Numeric.ok_21_034_a2 Numeric.ok_21_034_a1
private theorem mean21_035 : tested data21 dataPacked21 false 35 = true :=
  numericM035 Numeric.ok_21_035_a4 Numeric.ok_21_035_a3 Numeric.ok_21_035_a2 Numeric.ok_21_035_a1
private theorem mean21_036 : tested data21 dataPacked21 false 36 = true :=
  numericM036 Numeric.ok_21_036_a4 Numeric.ok_21_036_a3 Numeric.ok_21_036_a2 Numeric.ok_21_036_a1
private theorem mean21_037 : tested data21 dataPacked21 false 37 = true :=
  numericM037 Numeric.ok_21_037_a4 Numeric.ok_21_037_a3 Numeric.ok_21_037_a2 Numeric.ok_21_037_a1
private theorem mean21_038 : tested data21 dataPacked21 false 38 = true :=
  numericM038 Numeric.ok_21_038_a4 Numeric.ok_21_038_a3 Numeric.ok_21_038_a2 Numeric.ok_21_038_a1
private theorem mean21_039 : tested data21 dataPacked21 false 39 = true :=
  numericM039 Numeric.ok_21_039_a4 Numeric.ok_21_039_a3 Numeric.ok_21_039_a2 Numeric.ok_21_039_a1

theorem spanM21V032 : Segment data21 dataPacked21 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean21_032)
  (single mean21_033))
  (join 34 1 1
  (single mean21_034)
  (single mean21_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean21_036)
  (single mean21_037))
  (join 38 1 1
  (single mean21_038)
  (single mean21_039))))

private theorem mean21_040 : tested data21 dataPacked21 false 40 = true :=
  numericM040 Numeric.ok_21_040_a4 Numeric.ok_21_040_a3 Numeric.ok_21_040_a2 Numeric.ok_21_040_a1
private theorem mean21_041 : tested data21 dataPacked21 false 41 = true :=
  numericM041 Numeric.ok_21_041_a4 Numeric.ok_21_041_a3 Numeric.ok_21_041_a2 Numeric.ok_21_041_a1
private theorem mean21_042 : tested data21 dataPacked21 false 42 = true :=
  numericM042 Numeric.ok_21_042_a4 Numeric.ok_21_042_a3 Numeric.ok_21_042_a2 Numeric.ok_21_042_a1
private theorem mean21_043 : tested data21 dataPacked21 false 43 = true :=
  numericM043 Numeric.ok_21_043_a4 Numeric.ok_21_043_a3 Numeric.ok_21_043_a2 Numeric.ok_21_043_a1
private theorem mean21_044 : tested data21 dataPacked21 false 44 = true :=
  numericM044 Numeric.ok_21_044_a4 Numeric.ok_21_044_a3 Numeric.ok_21_044_a2 Numeric.ok_21_044_a1
private theorem mean21_045 : tested data21 dataPacked21 false 45 = true :=
  numericM045 Numeric.ok_21_045_a4 Numeric.ok_21_045_a3 Numeric.ok_21_045_a2 Numeric.ok_21_045_a1
private theorem mean21_046 : tested data21 dataPacked21 false 46 = true :=
  numericM046 Numeric.ok_21_046_a4 Numeric.ok_21_046_a3 Numeric.ok_21_046_a2 Numeric.ok_21_046_a1
private theorem mean21_047 : tested data21 dataPacked21 false 47 = true :=
  numericM047 Numeric.ok_21_047_a4 Numeric.ok_21_047_a3 Numeric.ok_21_047_a2 Numeric.ok_21_047_a1

theorem spanM21V040 : Segment data21 dataPacked21 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean21_040)
  (single mean21_041))
  (join 42 1 1
  (single mean21_042)
  (single mean21_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean21_044)
  (single mean21_045))
  (join 46 1 1
  (single mean21_046)
  (single mean21_047))))

private theorem mean21_048 : tested data21 dataPacked21 false 48 = true :=
  numericM048 Numeric.ok_21_048_a4 Numeric.ok_21_048_a3 Numeric.ok_21_048_a2 Numeric.ok_21_048_a1
private theorem mean21_049 : tested data21 dataPacked21 false 49 = true :=
  numericM049 Numeric.ok_21_049_a4 Numeric.ok_21_049_a3 Numeric.ok_21_049_a2 Numeric.ok_21_049_a1
private theorem mean21_050 : tested data21 dataPacked21 false 50 = true :=
  numericM050 Numeric.ok_21_050_a4 Numeric.ok_21_050_a3 Numeric.ok_21_050_a2 Numeric.ok_21_050_a1
private theorem mean21_051 : tested data21 dataPacked21 false 51 = true :=
  numericM051 Numeric.ok_21_051_a4 Numeric.ok_21_051_a3 Numeric.ok_21_051_a2 Numeric.ok_21_051_a1
private theorem mean21_052 : tested data21 dataPacked21 false 52 = true :=
  numericM052 Numeric.ok_21_052_a4 Numeric.ok_21_052_a3 Numeric.ok_21_052_a2 Numeric.ok_21_052_a1
private theorem mean21_053 : tested data21 dataPacked21 false 53 = true :=
  numericM053 Numeric.ok_21_053_a4 Numeric.ok_21_053_a3 Numeric.ok_21_053_a2 Numeric.ok_21_053_a1
private theorem mean21_054 : tested data21 dataPacked21 false 54 = true :=
  numericM054 Numeric.ok_21_054_a4 Numeric.ok_21_054_a3 Numeric.ok_21_054_a2 Numeric.ok_21_054_a1
private theorem mean21_055 : tested data21 dataPacked21 false 55 = true :=
  numericM055 Numeric.ok_21_055_a4 Numeric.ok_21_055_a3 Numeric.ok_21_055_a2 Numeric.ok_21_055_a1

theorem spanM21V048 : Segment data21 dataPacked21 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean21_048)
  (single mean21_049))
  (join 50 1 1
  (single mean21_050)
  (single mean21_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean21_052)
  (single mean21_053))
  (join 54 1 1
  (single mean21_054)
  (single mean21_055))))

private theorem mean21_112 : tested data21 dataPacked21 false 112 = true :=
  numericM112 Numeric.ok_21_112_a4 Numeric.ok_21_112_a3 Numeric.ok_21_112_a2 Numeric.ok_21_112_b4 Numeric.ok_21_112_b3 Numeric.ok_21_112_b2
private theorem mean21_113 : tested data21 dataPacked21 false 113 = true :=
  numericM113 Numeric.ok_21_113_a4 Numeric.ok_21_113_a3 Numeric.ok_21_113_a2 Numeric.ok_21_113_b4 Numeric.ok_21_113_b3 Numeric.ok_21_113_b2
private theorem mean21_114 : tested data21 dataPacked21 false 114 = true :=
  numericM114 Numeric.ok_21_114_a4 Numeric.ok_21_114_a3 Numeric.ok_21_114_a2 Numeric.ok_21_114_b4 Numeric.ok_21_114_b3 Numeric.ok_21_114_b2
private theorem mean21_115 : tested data21 dataPacked21 false 115 = true :=
  numericM115 Numeric.ok_21_115_a4 Numeric.ok_21_115_a3 Numeric.ok_21_115_a2 Numeric.ok_21_115_b4 Numeric.ok_21_115_b3 Numeric.ok_21_115_b2
private theorem mean21_116 : tested data21 dataPacked21 false 116 = true :=
  numericM116 Numeric.ok_21_116_a4 Numeric.ok_21_116_a3 Numeric.ok_21_116_a2 Numeric.ok_21_116_b4 Numeric.ok_21_116_b3 Numeric.ok_21_116_b2
private theorem mean21_117 : tested data21 dataPacked21 false 117 = true :=
  numericM117 Numeric.ok_21_117_a4 Numeric.ok_21_117_a3 Numeric.ok_21_117_a2 Numeric.ok_21_117_b4 Numeric.ok_21_117_b3 Numeric.ok_21_117_b2
private theorem mean21_118 : tested data21 dataPacked21 false 118 = true :=
  numericM118 Numeric.ok_21_118_a4 Numeric.ok_21_118_a3 Numeric.ok_21_118_a2 Numeric.ok_21_118_b4 Numeric.ok_21_118_b3 Numeric.ok_21_118_b2
private theorem mean21_119 : tested data21 dataPacked21 false 119 = true :=
  numericM119 Numeric.ok_21_119_a4 Numeric.ok_21_119_a3 Numeric.ok_21_119_a2 Numeric.ok_21_119_b4 Numeric.ok_21_119_b3 Numeric.ok_21_119_b2

theorem spanM21V112 : Segment data21 dataPacked21 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean21_112)
  (single mean21_113))
  (join 114 1 1
  (single mean21_114)
  (single mean21_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean21_116)
  (single mean21_117))
  (join 118 1 1
  (single mean21_118)
  (single mean21_119))))

private theorem mean21_120 : tested data21 dataPacked21 false 120 = true :=
  numericM120 Numeric.ok_21_120_a4 Numeric.ok_21_120_a3 Numeric.ok_21_120_a2 Numeric.ok_21_120_b4 Numeric.ok_21_120_b3 Numeric.ok_21_120_b2
private theorem mean21_121 : tested data21 dataPacked21 false 121 = true :=
  numericM121 Numeric.ok_21_121_a4 Numeric.ok_21_121_a3 Numeric.ok_21_121_a2 Numeric.ok_21_121_b4 Numeric.ok_21_121_b3 Numeric.ok_21_121_b2
private theorem mean21_122 : tested data21 dataPacked21 false 122 = true :=
  numericM122 Numeric.ok_21_122_a4 Numeric.ok_21_122_a3 Numeric.ok_21_122_a2 Numeric.ok_21_122_b4 Numeric.ok_21_122_b3 Numeric.ok_21_122_b2
private theorem mean21_123 : tested data21 dataPacked21 false 123 = true :=
  numericM123 Numeric.ok_21_123_a4 Numeric.ok_21_123_a3 Numeric.ok_21_123_a2 Numeric.ok_21_123_b4 Numeric.ok_21_123_b3 Numeric.ok_21_123_b2
private theorem mean21_124 : tested data21 dataPacked21 false 124 = true :=
  numericM124 Numeric.ok_21_124_a4 Numeric.ok_21_124_a3 Numeric.ok_21_124_a2 Numeric.ok_21_124_b4 Numeric.ok_21_124_b3 Numeric.ok_21_124_b2
private theorem mean21_125 : tested data21 dataPacked21 false 125 = true :=
  numericM125 Numeric.ok_21_125_a4 Numeric.ok_21_125_a3 Numeric.ok_21_125_a2 Numeric.ok_21_125_b4 Numeric.ok_21_125_b3 Numeric.ok_21_125_b2
private theorem mean21_126 : tested data21 dataPacked21 false 126 = true :=
  numericM126 Numeric.ok_21_126_a4 Numeric.ok_21_126_a3 Numeric.ok_21_126_a2 Numeric.ok_21_126_b4 Numeric.ok_21_126_b3 Numeric.ok_21_126_b2
private theorem mean21_127 : tested data21 dataPacked21 false 127 = true :=
  numericM127 Numeric.ok_21_127_a4 Numeric.ok_21_127_a3 Numeric.ok_21_127_a2 Numeric.ok_21_127_b4 Numeric.ok_21_127_b3 Numeric.ok_21_127_b2

theorem spanM21V120 : Segment data21 dataPacked21 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean21_120)
  (single mean21_121))
  (join 122 1 1
  (single mean21_122)
  (single mean21_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean21_124)
  (single mean21_125))
  (join 126 1 1
  (single mean21_126)
  (single mean21_127))))

private theorem mean21_136 : tested data21 dataPacked21 false 136 = true :=
  numericM136 Numeric.ok_21_136_a4 Numeric.ok_21_136_a3 Numeric.ok_21_136_a2 Numeric.ok_21_136_b4 Numeric.ok_21_136_b3 Numeric.ok_21_136_b2
private theorem mean21_137 : tested data21 dataPacked21 false 137 = true :=
  numericM137 Numeric.ok_21_137_a4 Numeric.ok_21_137_a3 Numeric.ok_21_137_a2 Numeric.ok_21_137_b4 Numeric.ok_21_137_b3 Numeric.ok_21_137_b2
private theorem mean21_138 : tested data21 dataPacked21 false 138 = true :=
  numericM138 Numeric.ok_21_138_a4 Numeric.ok_21_138_a3 Numeric.ok_21_138_a2 Numeric.ok_21_138_b4 Numeric.ok_21_138_b3 Numeric.ok_21_138_b2
private theorem mean21_139 : tested data21 dataPacked21 false 139 = true :=
  numericM139 Numeric.ok_21_139_a4 Numeric.ok_21_139_a3 Numeric.ok_21_139_a2 Numeric.ok_21_139_b4 Numeric.ok_21_139_b3 Numeric.ok_21_139_b2
private theorem mean21_140 : tested data21 dataPacked21 false 140 = true :=
  numericM140 Numeric.ok_21_140_a4 Numeric.ok_21_140_a3 Numeric.ok_21_140_a2 Numeric.ok_21_140_b4 Numeric.ok_21_140_b3 Numeric.ok_21_140_b2

theorem spanM21V136 : Segment data21 dataPacked21 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean21_136)
  (single mean21_137))
  (join 138 1 2
  (single mean21_138)
  (join 139 1 1
  (single mean21_139)
  (single mean21_140))))


end Reservations.Exterior.CertKernel.Mixed
