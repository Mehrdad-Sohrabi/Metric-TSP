import Reservations.MixVerify00
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M00V000
import Reservations.NumericMix.M00V016
import Reservations.NumericMix.M00V024
import Reservations.NumericMix.M00V032
import Reservations.NumericMix.M00V040
import Reservations.NumericMix.M00V096
import Reservations.NumericMix.M00V104
import Reservations.NumericMix.M00V112
import Reservations.NumericMix.M00V120
import Reservations.NumericMix.M00V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_000 : tested data00 dataPacked00 false 0 = true :=
  numericM000 Numeric.ok_00_000_a4 Numeric.ok_00_000_a3 Numeric.ok_00_000_a2 Numeric.ok_00_000_a1
private theorem mean00_001 : tested data00 dataPacked00 false 1 = true :=
  numericM001 Numeric.ok_00_001_a4 Numeric.ok_00_001_a3 Numeric.ok_00_001_a2 Numeric.ok_00_001_a1
private theorem mean00_002 : tested data00 dataPacked00 false 2 = true :=
  numericM002 Numeric.ok_00_002_a4 Numeric.ok_00_002_a3 Numeric.ok_00_002_a2 Numeric.ok_00_002_a1
private theorem mean00_003 : tested data00 dataPacked00 false 3 = true :=
  numericM003 Numeric.ok_00_003_a4 Numeric.ok_00_003_a3 Numeric.ok_00_003_a2 Numeric.ok_00_003_a1
private theorem mean00_004 : tested data00 dataPacked00 false 4 = true :=
  numericM004 Numeric.ok_00_004_a4 Numeric.ok_00_004_a3 Numeric.ok_00_004_a2 Numeric.ok_00_004_a1
private theorem mean00_005 : tested data00 dataPacked00 false 5 = true :=
  numericM005 Numeric.ok_00_005_a4 Numeric.ok_00_005_a3 Numeric.ok_00_005_a2 Numeric.ok_00_005_a1
private theorem mean00_006 : tested data00 dataPacked00 false 6 = true :=
  numericM006 Numeric.ok_00_006_a4 Numeric.ok_00_006_a3 Numeric.ok_00_006_a2 Numeric.ok_00_006_a1
private theorem mean00_007 : tested data00 dataPacked00 false 7 = true :=
  numericM007 Numeric.ok_00_007_a4 Numeric.ok_00_007_a3 Numeric.ok_00_007_a2 Numeric.ok_00_007_a1

theorem spanM00V000 : Segment data00 dataPacked00 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean00_000)
  (single mean00_001))
  (join 2 1 1
  (single mean00_002)
  (single mean00_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean00_004)
  (single mean00_005))
  (join 6 1 1
  (single mean00_006)
  (single mean00_007))))

private theorem mean00_016 : tested data00 dataPacked00 false 16 = true :=
  numericM016 Numeric.ok_00_016_a4 Numeric.ok_00_016_a3 Numeric.ok_00_016_a2 Numeric.ok_00_016_a1
private theorem mean00_017 : tested data00 dataPacked00 false 17 = true :=
  numericM017 Numeric.ok_00_017_a4 Numeric.ok_00_017_a3 Numeric.ok_00_017_a2 Numeric.ok_00_017_a1
private theorem mean00_018 : tested data00 dataPacked00 false 18 = true :=
  numericM018 Numeric.ok_00_018_a4 Numeric.ok_00_018_a3 Numeric.ok_00_018_a2 Numeric.ok_00_018_a1
private theorem mean00_019 : tested data00 dataPacked00 false 19 = true :=
  numericM019 Numeric.ok_00_019_a4 Numeric.ok_00_019_a3 Numeric.ok_00_019_a2 Numeric.ok_00_019_a1
private theorem mean00_020 : tested data00 dataPacked00 false 20 = true :=
  numericM020 Numeric.ok_00_020_a4 Numeric.ok_00_020_a3 Numeric.ok_00_020_a2 Numeric.ok_00_020_a1
private theorem mean00_021 : tested data00 dataPacked00 false 21 = true :=
  numericM021 Numeric.ok_00_021_a4 Numeric.ok_00_021_a3 Numeric.ok_00_021_a2 Numeric.ok_00_021_a1
private theorem mean00_022 : tested data00 dataPacked00 false 22 = true :=
  numericM022 Numeric.ok_00_022_a4 Numeric.ok_00_022_a3 Numeric.ok_00_022_a2 Numeric.ok_00_022_a1
private theorem mean00_023 : tested data00 dataPacked00 false 23 = true :=
  numericM023 Numeric.ok_00_023_a4 Numeric.ok_00_023_a3 Numeric.ok_00_023_a2 Numeric.ok_00_023_a1

theorem spanM00V016 : Segment data00 dataPacked00 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean00_016)
  (single mean00_017))
  (join 18 1 1
  (single mean00_018)
  (single mean00_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean00_020)
  (single mean00_021))
  (join 22 1 1
  (single mean00_022)
  (single mean00_023))))

private theorem mean00_024 : tested data00 dataPacked00 false 24 = true :=
  numericM024 Numeric.ok_00_024_a4 Numeric.ok_00_024_a3 Numeric.ok_00_024_a2 Numeric.ok_00_024_a1
private theorem mean00_025 : tested data00 dataPacked00 false 25 = true :=
  numericM025 Numeric.ok_00_025_a4 Numeric.ok_00_025_a3 Numeric.ok_00_025_a2 Numeric.ok_00_025_a1
private theorem mean00_026 : tested data00 dataPacked00 false 26 = true :=
  numericM026 Numeric.ok_00_026_a4 Numeric.ok_00_026_a3 Numeric.ok_00_026_a2 Numeric.ok_00_026_a1
private theorem mean00_027 : tested data00 dataPacked00 false 27 = true :=
  numericM027 Numeric.ok_00_027_a4 Numeric.ok_00_027_a3 Numeric.ok_00_027_a2 Numeric.ok_00_027_a1
private theorem mean00_028 : tested data00 dataPacked00 false 28 = true :=
  numericM028 Numeric.ok_00_028_a4 Numeric.ok_00_028_a3 Numeric.ok_00_028_a2 Numeric.ok_00_028_a1
private theorem mean00_029 : tested data00 dataPacked00 false 29 = true :=
  numericM029 Numeric.ok_00_029_a4 Numeric.ok_00_029_a3 Numeric.ok_00_029_a2 Numeric.ok_00_029_a1
private theorem mean00_030 : tested data00 dataPacked00 false 30 = true :=
  numericM030 Numeric.ok_00_030_a4 Numeric.ok_00_030_a3 Numeric.ok_00_030_a2 Numeric.ok_00_030_a1
private theorem mean00_031 : tested data00 dataPacked00 false 31 = true :=
  numericM031 Numeric.ok_00_031_a4 Numeric.ok_00_031_a3 Numeric.ok_00_031_a2 Numeric.ok_00_031_a1

theorem spanM00V024 : Segment data00 dataPacked00 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean00_024)
  (single mean00_025))
  (join 26 1 1
  (single mean00_026)
  (single mean00_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean00_028)
  (single mean00_029))
  (join 30 1 1
  (single mean00_030)
  (single mean00_031))))

private theorem mean00_032 : tested data00 dataPacked00 false 32 = true :=
  numericM032 Numeric.ok_00_032_a4 Numeric.ok_00_032_a3 Numeric.ok_00_032_a2 Numeric.ok_00_032_a1
private theorem mean00_033 : tested data00 dataPacked00 false 33 = true :=
  numericM033 Numeric.ok_00_033_a4 Numeric.ok_00_033_a3 Numeric.ok_00_033_a2 Numeric.ok_00_033_a1
private theorem mean00_034 : tested data00 dataPacked00 false 34 = true :=
  numericM034 Numeric.ok_00_034_a4 Numeric.ok_00_034_a3 Numeric.ok_00_034_a2 Numeric.ok_00_034_a1
private theorem mean00_035 : tested data00 dataPacked00 false 35 = true :=
  numericM035 Numeric.ok_00_035_a4 Numeric.ok_00_035_a3 Numeric.ok_00_035_a2 Numeric.ok_00_035_a1
private theorem mean00_036 : tested data00 dataPacked00 false 36 = true :=
  numericM036 Numeric.ok_00_036_a4 Numeric.ok_00_036_a3 Numeric.ok_00_036_a2 Numeric.ok_00_036_a1
private theorem mean00_037 : tested data00 dataPacked00 false 37 = true :=
  numericM037 Numeric.ok_00_037_a4 Numeric.ok_00_037_a3 Numeric.ok_00_037_a2 Numeric.ok_00_037_a1
private theorem mean00_038 : tested data00 dataPacked00 false 38 = true :=
  numericM038 Numeric.ok_00_038_a4 Numeric.ok_00_038_a3 Numeric.ok_00_038_a2 Numeric.ok_00_038_a1
private theorem mean00_039 : tested data00 dataPacked00 false 39 = true :=
  numericM039 Numeric.ok_00_039_a4 Numeric.ok_00_039_a3 Numeric.ok_00_039_a2 Numeric.ok_00_039_a1

theorem spanM00V032 : Segment data00 dataPacked00 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean00_032)
  (single mean00_033))
  (join 34 1 1
  (single mean00_034)
  (single mean00_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean00_036)
  (single mean00_037))
  (join 38 1 1
  (single mean00_038)
  (single mean00_039))))

private theorem mean00_040 : tested data00 dataPacked00 false 40 = true :=
  numericM040 Numeric.ok_00_040_a4 Numeric.ok_00_040_a3 Numeric.ok_00_040_a2 Numeric.ok_00_040_a1
private theorem mean00_041 : tested data00 dataPacked00 false 41 = true :=
  numericM041 Numeric.ok_00_041_a4 Numeric.ok_00_041_a3 Numeric.ok_00_041_a2 Numeric.ok_00_041_a1
private theorem mean00_042 : tested data00 dataPacked00 false 42 = true :=
  numericM042 Numeric.ok_00_042_a4 Numeric.ok_00_042_a3 Numeric.ok_00_042_a2 Numeric.ok_00_042_a1
private theorem mean00_043 : tested data00 dataPacked00 false 43 = true :=
  numericM043 Numeric.ok_00_043_a4 Numeric.ok_00_043_a3 Numeric.ok_00_043_a2 Numeric.ok_00_043_a1
private theorem mean00_044 : tested data00 dataPacked00 false 44 = true :=
  numericM044 Numeric.ok_00_044_a4 Numeric.ok_00_044_a3 Numeric.ok_00_044_a2 Numeric.ok_00_044_a1
private theorem mean00_045 : tested data00 dataPacked00 false 45 = true :=
  numericM045 Numeric.ok_00_045_a4 Numeric.ok_00_045_a3 Numeric.ok_00_045_a2 Numeric.ok_00_045_a1
private theorem mean00_046 : tested data00 dataPacked00 false 46 = true :=
  numericM046 Numeric.ok_00_046_a4 Numeric.ok_00_046_a3 Numeric.ok_00_046_a2 Numeric.ok_00_046_a1
private theorem mean00_047 : tested data00 dataPacked00 false 47 = true :=
  numericM047 Numeric.ok_00_047_a4 Numeric.ok_00_047_a3 Numeric.ok_00_047_a2 Numeric.ok_00_047_a1

theorem spanM00V040 : Segment data00 dataPacked00 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean00_040)
  (single mean00_041))
  (join 42 1 1
  (single mean00_042)
  (single mean00_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean00_044)
  (single mean00_045))
  (join 46 1 1
  (single mean00_046)
  (single mean00_047))))

private theorem mean00_096 : tested data00 dataPacked00 false 96 = true :=
  numericM096 Numeric.ok_00_096_a4 Numeric.ok_00_096_a3 Numeric.ok_00_096_a2 Numeric.ok_00_096_a1
private theorem mean00_097 : tested data00 dataPacked00 false 97 = true :=
  numericM097 Numeric.ok_00_097_a4 Numeric.ok_00_097_a3 Numeric.ok_00_097_a2 Numeric.ok_00_097_a1
private theorem mean00_098 : tested data00 dataPacked00 false 98 = true :=
  numericM098 Numeric.ok_00_098_a4 Numeric.ok_00_098_a3 Numeric.ok_00_098_a2 Numeric.ok_00_098_a1
private theorem mean00_099 : tested data00 dataPacked00 false 99 = true :=
  numericM099 Numeric.ok_00_099_a4 Numeric.ok_00_099_a3 Numeric.ok_00_099_a2 Numeric.ok_00_099_a1
private theorem mean00_100 : tested data00 dataPacked00 false 100 = true :=
  numericM100 Numeric.ok_00_100_a4 Numeric.ok_00_100_a3 Numeric.ok_00_100_a2 Numeric.ok_00_100_b4 Numeric.ok_00_100_b3 Numeric.ok_00_100_b2
private theorem mean00_101 : tested data00 dataPacked00 false 101 = true :=
  numericM101 Numeric.ok_00_101_a4 Numeric.ok_00_101_a3 Numeric.ok_00_101_a2 Numeric.ok_00_101_b4 Numeric.ok_00_101_b3 Numeric.ok_00_101_b2
private theorem mean00_102 : tested data00 dataPacked00 false 102 = true :=
  numericM102 Numeric.ok_00_102_a4 Numeric.ok_00_102_a3 Numeric.ok_00_102_a2 Numeric.ok_00_102_b4 Numeric.ok_00_102_b3 Numeric.ok_00_102_b2
private theorem mean00_103 : tested data00 dataPacked00 false 103 = true :=
  numericM103 Numeric.ok_00_103_a4 Numeric.ok_00_103_a3 Numeric.ok_00_103_a2 Numeric.ok_00_103_b4 Numeric.ok_00_103_b3 Numeric.ok_00_103_b2

theorem spanM00V096 : Segment data00 dataPacked00 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean00_096)
  (single mean00_097))
  (join 98 1 1
  (single mean00_098)
  (single mean00_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean00_100)
  (single mean00_101))
  (join 102 1 1
  (single mean00_102)
  (single mean00_103))))

private theorem mean00_104 : tested data00 dataPacked00 false 104 = true :=
  numericM104 Numeric.ok_00_104_a4 Numeric.ok_00_104_a3 Numeric.ok_00_104_a2 Numeric.ok_00_104_b4 Numeric.ok_00_104_b3 Numeric.ok_00_104_b2
private theorem mean00_105 : tested data00 dataPacked00 false 105 = true :=
  numericM105 Numeric.ok_00_105_a4 Numeric.ok_00_105_a3 Numeric.ok_00_105_a2 Numeric.ok_00_105_b4 Numeric.ok_00_105_b3 Numeric.ok_00_105_b2
private theorem mean00_106 : tested data00 dataPacked00 false 106 = true :=
  numericM106 Numeric.ok_00_106_a4 Numeric.ok_00_106_a3 Numeric.ok_00_106_a2 Numeric.ok_00_106_b4 Numeric.ok_00_106_b3 Numeric.ok_00_106_b2
private theorem mean00_107 : tested data00 dataPacked00 false 107 = true :=
  numericM107 Numeric.ok_00_107_a4 Numeric.ok_00_107_a3 Numeric.ok_00_107_a2 Numeric.ok_00_107_b4 Numeric.ok_00_107_b3 Numeric.ok_00_107_b2
private theorem mean00_108 : tested data00 dataPacked00 false 108 = true :=
  numericM108 Numeric.ok_00_108_a4 Numeric.ok_00_108_a3 Numeric.ok_00_108_a2 Numeric.ok_00_108_b4 Numeric.ok_00_108_b3 Numeric.ok_00_108_b2
private theorem mean00_109 : tested data00 dataPacked00 false 109 = true :=
  numericM109 Numeric.ok_00_109_a4 Numeric.ok_00_109_a3 Numeric.ok_00_109_a2 Numeric.ok_00_109_b4 Numeric.ok_00_109_b3 Numeric.ok_00_109_b2
private theorem mean00_110 : tested data00 dataPacked00 false 110 = true :=
  numericM110 Numeric.ok_00_110_a4 Numeric.ok_00_110_a3 Numeric.ok_00_110_a2 Numeric.ok_00_110_b4 Numeric.ok_00_110_b3 Numeric.ok_00_110_b2
private theorem mean00_111 : tested data00 dataPacked00 false 111 = true :=
  numericM111 Numeric.ok_00_111_a4 Numeric.ok_00_111_a3 Numeric.ok_00_111_a2 Numeric.ok_00_111_b4 Numeric.ok_00_111_b3 Numeric.ok_00_111_b2

theorem spanM00V104 : Segment data00 dataPacked00 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean00_104)
  (single mean00_105))
  (join 106 1 1
  (single mean00_106)
  (single mean00_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean00_108)
  (single mean00_109))
  (join 110 1 1
  (single mean00_110)
  (single mean00_111))))

private theorem mean00_112 : tested data00 dataPacked00 false 112 = true :=
  numericM112 Numeric.ok_00_112_a4 Numeric.ok_00_112_a3 Numeric.ok_00_112_a2 Numeric.ok_00_112_b4 Numeric.ok_00_112_b3 Numeric.ok_00_112_b2
private theorem mean00_113 : tested data00 dataPacked00 false 113 = true :=
  numericM113 Numeric.ok_00_113_a4 Numeric.ok_00_113_a3 Numeric.ok_00_113_a2 Numeric.ok_00_113_b4 Numeric.ok_00_113_b3 Numeric.ok_00_113_b2
private theorem mean00_114 : tested data00 dataPacked00 false 114 = true :=
  numericM114 Numeric.ok_00_114_a4 Numeric.ok_00_114_a3 Numeric.ok_00_114_a2 Numeric.ok_00_114_b4 Numeric.ok_00_114_b3 Numeric.ok_00_114_b2
private theorem mean00_115 : tested data00 dataPacked00 false 115 = true :=
  numericM115 Numeric.ok_00_115_a4 Numeric.ok_00_115_a3 Numeric.ok_00_115_a2 Numeric.ok_00_115_b4 Numeric.ok_00_115_b3 Numeric.ok_00_115_b2
private theorem mean00_116 : tested data00 dataPacked00 false 116 = true :=
  numericM116 Numeric.ok_00_116_a4 Numeric.ok_00_116_a3 Numeric.ok_00_116_a2 Numeric.ok_00_116_b4 Numeric.ok_00_116_b3 Numeric.ok_00_116_b2
private theorem mean00_117 : tested data00 dataPacked00 false 117 = true :=
  numericM117 Numeric.ok_00_117_a4 Numeric.ok_00_117_a3 Numeric.ok_00_117_a2 Numeric.ok_00_117_b4 Numeric.ok_00_117_b3 Numeric.ok_00_117_b2
private theorem mean00_118 : tested data00 dataPacked00 false 118 = true :=
  numericM118 Numeric.ok_00_118_a4 Numeric.ok_00_118_a3 Numeric.ok_00_118_a2 Numeric.ok_00_118_b4 Numeric.ok_00_118_b3 Numeric.ok_00_118_b2
private theorem mean00_119 : tested data00 dataPacked00 false 119 = true :=
  numericM119 Numeric.ok_00_119_a4 Numeric.ok_00_119_a3 Numeric.ok_00_119_a2 Numeric.ok_00_119_b4 Numeric.ok_00_119_b3 Numeric.ok_00_119_b2

theorem spanM00V112 : Segment data00 dataPacked00 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean00_112)
  (single mean00_113))
  (join 114 1 1
  (single mean00_114)
  (single mean00_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean00_116)
  (single mean00_117))
  (join 118 1 1
  (single mean00_118)
  (single mean00_119))))

private theorem mean00_120 : tested data00 dataPacked00 false 120 = true :=
  numericM120 Numeric.ok_00_120_a4 Numeric.ok_00_120_a3 Numeric.ok_00_120_a2 Numeric.ok_00_120_b4 Numeric.ok_00_120_b3 Numeric.ok_00_120_b2
private theorem mean00_121 : tested data00 dataPacked00 false 121 = true :=
  numericM121 Numeric.ok_00_121_a4 Numeric.ok_00_121_a3 Numeric.ok_00_121_a2 Numeric.ok_00_121_b4 Numeric.ok_00_121_b3 Numeric.ok_00_121_b2
private theorem mean00_122 : tested data00 dataPacked00 false 122 = true :=
  numericM122 Numeric.ok_00_122_a4 Numeric.ok_00_122_a3 Numeric.ok_00_122_a2 Numeric.ok_00_122_b4 Numeric.ok_00_122_b3 Numeric.ok_00_122_b2
private theorem mean00_123 : tested data00 dataPacked00 false 123 = true :=
  numericM123 Numeric.ok_00_123_a4 Numeric.ok_00_123_a3 Numeric.ok_00_123_a2 Numeric.ok_00_123_b4 Numeric.ok_00_123_b3 Numeric.ok_00_123_b2
private theorem mean00_124 : tested data00 dataPacked00 false 124 = true :=
  numericM124 Numeric.ok_00_124_a4 Numeric.ok_00_124_a3 Numeric.ok_00_124_a2 Numeric.ok_00_124_b4 Numeric.ok_00_124_b3 Numeric.ok_00_124_b2
private theorem mean00_125 : tested data00 dataPacked00 false 125 = true :=
  numericM125 Numeric.ok_00_125_a4 Numeric.ok_00_125_a3 Numeric.ok_00_125_a2 Numeric.ok_00_125_b4 Numeric.ok_00_125_b3 Numeric.ok_00_125_b2
private theorem mean00_126 : tested data00 dataPacked00 false 126 = true :=
  numericM126 Numeric.ok_00_126_a4 Numeric.ok_00_126_a3 Numeric.ok_00_126_a2 Numeric.ok_00_126_b4 Numeric.ok_00_126_b3 Numeric.ok_00_126_b2
private theorem mean00_127 : tested data00 dataPacked00 false 127 = true :=
  numericM127 Numeric.ok_00_127_a4 Numeric.ok_00_127_a3 Numeric.ok_00_127_a2 Numeric.ok_00_127_b4 Numeric.ok_00_127_b3 Numeric.ok_00_127_b2

theorem spanM00V120 : Segment data00 dataPacked00 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean00_120)
  (single mean00_121))
  (join 122 1 1
  (single mean00_122)
  (single mean00_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean00_124)
  (single mean00_125))
  (join 126 1 1
  (single mean00_126)
  (single mean00_127))))

private theorem mean00_128 : tested data00 dataPacked00 false 128 = true :=
  numericM128 Numeric.ok_00_128_a4 Numeric.ok_00_128_a3 Numeric.ok_00_128_a2 Numeric.ok_00_128_b4 Numeric.ok_00_128_b3 Numeric.ok_00_128_b2
private theorem mean00_129 : tested data00 dataPacked00 false 129 = true :=
  numericM129 Numeric.ok_00_129_a4 Numeric.ok_00_129_a3 Numeric.ok_00_129_a2 Numeric.ok_00_129_b4 Numeric.ok_00_129_b3 Numeric.ok_00_129_b2
private theorem mean00_130 : tested data00 dataPacked00 false 130 = true :=
  numericM130 Numeric.ok_00_130_a4 Numeric.ok_00_130_a3 Numeric.ok_00_130_a2 Numeric.ok_00_130_b4 Numeric.ok_00_130_b3 Numeric.ok_00_130_b2
private theorem mean00_131 : tested data00 dataPacked00 false 131 = true :=
  numericM131 Numeric.ok_00_131_a4 Numeric.ok_00_131_a3 Numeric.ok_00_131_a2 Numeric.ok_00_131_b4 Numeric.ok_00_131_b3 Numeric.ok_00_131_b2
private theorem mean00_132 : tested data00 dataPacked00 false 132 = true :=
  numericM132 Numeric.ok_00_132_a4 Numeric.ok_00_132_a3 Numeric.ok_00_132_a2 Numeric.ok_00_132_b4 Numeric.ok_00_132_b3 Numeric.ok_00_132_b2
private theorem mean00_133 : tested data00 dataPacked00 false 133 = true :=
  numericM133 Numeric.ok_00_133_a4 Numeric.ok_00_133_a3 Numeric.ok_00_133_a2 Numeric.ok_00_133_b4 Numeric.ok_00_133_b3 Numeric.ok_00_133_b2
private theorem mean00_134 : tested data00 dataPacked00 false 134 = true :=
  numericM134 Numeric.ok_00_134_a4 Numeric.ok_00_134_a3 Numeric.ok_00_134_a2 Numeric.ok_00_134_b4 Numeric.ok_00_134_b3 Numeric.ok_00_134_b2
private theorem mean00_135 : tested data00 dataPacked00 false 135 = true :=
  numericM135 Numeric.ok_00_135_a4 Numeric.ok_00_135_a3 Numeric.ok_00_135_a2 Numeric.ok_00_135_b4 Numeric.ok_00_135_b3 Numeric.ok_00_135_b2

theorem spanM00V128 : Segment data00 dataPacked00 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean00_128)
  (single mean00_129))
  (join 130 1 1
  (single mean00_130)
  (single mean00_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean00_132)
  (single mean00_133))
  (join 134 1 1
  (single mean00_134)
  (single mean00_135))))


end Reservations.Exterior.CertKernel.Mixed
