import Reservations.MixVerify15
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M15V016
import Reservations.NumericMix.M15V024
import Reservations.NumericMix.M15V032
import Reservations.NumericMix.M15V040
import Reservations.NumericMix.M15V048
import Reservations.NumericMix.M15V072
import Reservations.NumericMix.M15V104
import Reservations.NumericMix.M15V120
import Reservations.NumericMix.M15V128
import Reservations.NumericMix.M15V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean15_016 : tested data15 dataPacked15 false 16 = true :=
  numericM016 Numeric.ok_15_016_a4 Numeric.ok_15_016_a3 Numeric.ok_15_016_a2 Numeric.ok_15_016_a1
private theorem mean15_017 : tested data15 dataPacked15 false 17 = true :=
  numericM017 Numeric.ok_15_017_a4 Numeric.ok_15_017_a3 Numeric.ok_15_017_a2 Numeric.ok_15_017_a1
private theorem mean15_018 : tested data15 dataPacked15 false 18 = true :=
  numericM018 Numeric.ok_15_018_a4 Numeric.ok_15_018_a3 Numeric.ok_15_018_a2 Numeric.ok_15_018_a1
private theorem mean15_019 : tested data15 dataPacked15 false 19 = true :=
  numericM019 Numeric.ok_15_019_a4 Numeric.ok_15_019_a3 Numeric.ok_15_019_a2 Numeric.ok_15_019_a1
private theorem mean15_020 : tested data15 dataPacked15 false 20 = true :=
  numericM020 Numeric.ok_15_020_a4 Numeric.ok_15_020_a3 Numeric.ok_15_020_a2 Numeric.ok_15_020_a1
private theorem mean15_021 : tested data15 dataPacked15 false 21 = true :=
  numericM021 Numeric.ok_15_021_a4 Numeric.ok_15_021_a3 Numeric.ok_15_021_a2 Numeric.ok_15_021_a1
private theorem mean15_022 : tested data15 dataPacked15 false 22 = true :=
  numericM022 Numeric.ok_15_022_a4 Numeric.ok_15_022_a3 Numeric.ok_15_022_a2 Numeric.ok_15_022_a1
private theorem mean15_023 : tested data15 dataPacked15 false 23 = true :=
  numericM023 Numeric.ok_15_023_a4 Numeric.ok_15_023_a3 Numeric.ok_15_023_a2 Numeric.ok_15_023_a1

theorem spanM15V016 : Segment data15 dataPacked15 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean15_016)
  (single mean15_017))
  (join 18 1 1
  (single mean15_018)
  (single mean15_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean15_020)
  (single mean15_021))
  (join 22 1 1
  (single mean15_022)
  (single mean15_023))))

private theorem mean15_024 : tested data15 dataPacked15 false 24 = true :=
  numericM024 Numeric.ok_15_024_a4 Numeric.ok_15_024_a3 Numeric.ok_15_024_a2 Numeric.ok_15_024_a1
private theorem mean15_025 : tested data15 dataPacked15 false 25 = true :=
  numericM025 Numeric.ok_15_025_a4 Numeric.ok_15_025_a3 Numeric.ok_15_025_a2 Numeric.ok_15_025_a1
private theorem mean15_026 : tested data15 dataPacked15 false 26 = true :=
  numericM026 Numeric.ok_15_026_a4 Numeric.ok_15_026_a3 Numeric.ok_15_026_a2 Numeric.ok_15_026_a1
private theorem mean15_027 : tested data15 dataPacked15 false 27 = true :=
  numericM027 Numeric.ok_15_027_a4 Numeric.ok_15_027_a3 Numeric.ok_15_027_a2 Numeric.ok_15_027_a1
private theorem mean15_028 : tested data15 dataPacked15 false 28 = true :=
  numericM028 Numeric.ok_15_028_a4 Numeric.ok_15_028_a3 Numeric.ok_15_028_a2 Numeric.ok_15_028_a1
private theorem mean15_029 : tested data15 dataPacked15 false 29 = true :=
  numericM029 Numeric.ok_15_029_a4 Numeric.ok_15_029_a3 Numeric.ok_15_029_a2 Numeric.ok_15_029_a1
private theorem mean15_030 : tested data15 dataPacked15 false 30 = true :=
  numericM030 Numeric.ok_15_030_a4 Numeric.ok_15_030_a3 Numeric.ok_15_030_a2 Numeric.ok_15_030_a1
private theorem mean15_031 : tested data15 dataPacked15 false 31 = true :=
  numericM031 Numeric.ok_15_031_a4 Numeric.ok_15_031_a3 Numeric.ok_15_031_a2 Numeric.ok_15_031_a1

theorem spanM15V024 : Segment data15 dataPacked15 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean15_024)
  (single mean15_025))
  (join 26 1 1
  (single mean15_026)
  (single mean15_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean15_028)
  (single mean15_029))
  (join 30 1 1
  (single mean15_030)
  (single mean15_031))))

private theorem mean15_032 : tested data15 dataPacked15 false 32 = true :=
  numericM032 Numeric.ok_15_032_a4 Numeric.ok_15_032_a3 Numeric.ok_15_032_a2 Numeric.ok_15_032_a1
private theorem mean15_033 : tested data15 dataPacked15 false 33 = true :=
  numericM033 Numeric.ok_15_033_a4 Numeric.ok_15_033_a3 Numeric.ok_15_033_a2 Numeric.ok_15_033_a1
private theorem mean15_034 : tested data15 dataPacked15 false 34 = true :=
  numericM034 Numeric.ok_15_034_a4 Numeric.ok_15_034_a3 Numeric.ok_15_034_a2 Numeric.ok_15_034_a1
private theorem mean15_035 : tested data15 dataPacked15 false 35 = true :=
  numericM035 Numeric.ok_15_035_a4 Numeric.ok_15_035_a3 Numeric.ok_15_035_a2 Numeric.ok_15_035_a1
private theorem mean15_036 : tested data15 dataPacked15 false 36 = true :=
  numericM036 Numeric.ok_15_036_a4 Numeric.ok_15_036_a3 Numeric.ok_15_036_a2 Numeric.ok_15_036_a1
private theorem mean15_037 : tested data15 dataPacked15 false 37 = true :=
  numericM037 Numeric.ok_15_037_a4 Numeric.ok_15_037_a3 Numeric.ok_15_037_a2 Numeric.ok_15_037_a1
private theorem mean15_038 : tested data15 dataPacked15 false 38 = true :=
  numericM038 Numeric.ok_15_038_a4 Numeric.ok_15_038_a3 Numeric.ok_15_038_a2 Numeric.ok_15_038_a1
private theorem mean15_039 : tested data15 dataPacked15 false 39 = true :=
  numericM039 Numeric.ok_15_039_a4 Numeric.ok_15_039_a3 Numeric.ok_15_039_a2 Numeric.ok_15_039_a1

theorem spanM15V032 : Segment data15 dataPacked15 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean15_032)
  (single mean15_033))
  (join 34 1 1
  (single mean15_034)
  (single mean15_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean15_036)
  (single mean15_037))
  (join 38 1 1
  (single mean15_038)
  (single mean15_039))))

private theorem mean15_040 : tested data15 dataPacked15 false 40 = true :=
  numericM040 Numeric.ok_15_040_a4 Numeric.ok_15_040_a3 Numeric.ok_15_040_a2 Numeric.ok_15_040_a1
private theorem mean15_041 : tested data15 dataPacked15 false 41 = true :=
  numericM041 Numeric.ok_15_041_a4 Numeric.ok_15_041_a3 Numeric.ok_15_041_a2 Numeric.ok_15_041_a1
private theorem mean15_042 : tested data15 dataPacked15 false 42 = true :=
  numericM042 Numeric.ok_15_042_a4 Numeric.ok_15_042_a3 Numeric.ok_15_042_a2 Numeric.ok_15_042_a1
private theorem mean15_043 : tested data15 dataPacked15 false 43 = true :=
  numericM043 Numeric.ok_15_043_a4 Numeric.ok_15_043_a3 Numeric.ok_15_043_a2 Numeric.ok_15_043_a1
private theorem mean15_044 : tested data15 dataPacked15 false 44 = true :=
  numericM044 Numeric.ok_15_044_a4 Numeric.ok_15_044_a3 Numeric.ok_15_044_a2 Numeric.ok_15_044_a1
private theorem mean15_045 : tested data15 dataPacked15 false 45 = true :=
  numericM045 Numeric.ok_15_045_a4 Numeric.ok_15_045_a3 Numeric.ok_15_045_a2 Numeric.ok_15_045_a1
private theorem mean15_046 : tested data15 dataPacked15 false 46 = true :=
  numericM046 Numeric.ok_15_046_a4 Numeric.ok_15_046_a3 Numeric.ok_15_046_a2 Numeric.ok_15_046_a1
private theorem mean15_047 : tested data15 dataPacked15 false 47 = true :=
  numericM047 Numeric.ok_15_047_a4 Numeric.ok_15_047_a3 Numeric.ok_15_047_a2 Numeric.ok_15_047_a1

theorem spanM15V040 : Segment data15 dataPacked15 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean15_040)
  (single mean15_041))
  (join 42 1 1
  (single mean15_042)
  (single mean15_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean15_044)
  (single mean15_045))
  (join 46 1 1
  (single mean15_046)
  (single mean15_047))))

private theorem mean15_048 : tested data15 dataPacked15 false 48 = true :=
  numericM048 Numeric.ok_15_048_a4 Numeric.ok_15_048_a3 Numeric.ok_15_048_a2 Numeric.ok_15_048_a1
private theorem mean15_049 : tested data15 dataPacked15 false 49 = true :=
  numericM049 Numeric.ok_15_049_a4 Numeric.ok_15_049_a3 Numeric.ok_15_049_a2 Numeric.ok_15_049_a1
private theorem mean15_050 : tested data15 dataPacked15 false 50 = true :=
  numericM050 Numeric.ok_15_050_a4 Numeric.ok_15_050_a3 Numeric.ok_15_050_a2 Numeric.ok_15_050_a1
private theorem mean15_051 : tested data15 dataPacked15 false 51 = true :=
  numericM051 Numeric.ok_15_051_a4 Numeric.ok_15_051_a3 Numeric.ok_15_051_a2 Numeric.ok_15_051_a1
private theorem mean15_052 : tested data15 dataPacked15 false 52 = true :=
  numericM052 Numeric.ok_15_052_a4 Numeric.ok_15_052_a3 Numeric.ok_15_052_a2 Numeric.ok_15_052_a1
private theorem mean15_053 : tested data15 dataPacked15 false 53 = true :=
  numericM053 Numeric.ok_15_053_a4 Numeric.ok_15_053_a3 Numeric.ok_15_053_a2 Numeric.ok_15_053_a1
private theorem mean15_054 : tested data15 dataPacked15 false 54 = true :=
  numericM054 Numeric.ok_15_054_a4 Numeric.ok_15_054_a3 Numeric.ok_15_054_a2 Numeric.ok_15_054_a1
private theorem mean15_055 : tested data15 dataPacked15 false 55 = true :=
  numericM055 Numeric.ok_15_055_a4 Numeric.ok_15_055_a3 Numeric.ok_15_055_a2 Numeric.ok_15_055_a1

theorem spanM15V048 : Segment data15 dataPacked15 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean15_048)
  (single mean15_049))
  (join 50 1 1
  (single mean15_050)
  (single mean15_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean15_052)
  (single mean15_053))
  (join 54 1 1
  (single mean15_054)
  (single mean15_055))))

private theorem mean15_072 : tested data15 dataPacked15 false 72 = true :=
  numericM072 Numeric.ok_15_072_a4 Numeric.ok_15_072_a3 Numeric.ok_15_072_a2 Numeric.ok_15_072_a1
private theorem mean15_073 : tested data15 dataPacked15 false 73 = true :=
  numericM073 Numeric.ok_15_073_a4 Numeric.ok_15_073_a3 Numeric.ok_15_073_a2 Numeric.ok_15_073_a1
private theorem mean15_074 : tested data15 dataPacked15 false 74 = true :=
  numericM074 Numeric.ok_15_074_a4 Numeric.ok_15_074_a3 Numeric.ok_15_074_a2 Numeric.ok_15_074_a1
private theorem mean15_075 : tested data15 dataPacked15 false 75 = true :=
  numericM075 Numeric.ok_15_075_a4 Numeric.ok_15_075_a3 Numeric.ok_15_075_a2 Numeric.ok_15_075_a1
private theorem mean15_076 : tested data15 dataPacked15 false 76 = true :=
  numericM076 Numeric.ok_15_076_a4 Numeric.ok_15_076_a3 Numeric.ok_15_076_a2 Numeric.ok_15_076_a1
private theorem mean15_077 : tested data15 dataPacked15 false 77 = true :=
  numericM077 Numeric.ok_15_077_a4 Numeric.ok_15_077_a3 Numeric.ok_15_077_a2 Numeric.ok_15_077_a1
private theorem mean15_078 : tested data15 dataPacked15 false 78 = true :=
  numericM078 Numeric.ok_15_078_a4 Numeric.ok_15_078_a3 Numeric.ok_15_078_a2 Numeric.ok_15_078_a1
private theorem mean15_079 : tested data15 dataPacked15 false 79 = true :=
  numericM079 Numeric.ok_15_079_a4 Numeric.ok_15_079_a3 Numeric.ok_15_079_a2 Numeric.ok_15_079_a1

theorem spanM15V072 : Segment data15 dataPacked15 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean15_072)
  (single mean15_073))
  (join 74 1 1
  (single mean15_074)
  (single mean15_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean15_076)
  (single mean15_077))
  (join 78 1 1
  (single mean15_078)
  (single mean15_079))))

private theorem mean15_104 : tested data15 dataPacked15 false 104 = true :=
  numericM104 Numeric.ok_15_104_a4 Numeric.ok_15_104_a3 Numeric.ok_15_104_a2 Numeric.ok_15_104_b4 Numeric.ok_15_104_b3 Numeric.ok_15_104_b2
private theorem mean15_105 : tested data15 dataPacked15 false 105 = true :=
  numericM105 Numeric.ok_15_105_a4 Numeric.ok_15_105_a3 Numeric.ok_15_105_a2 Numeric.ok_15_105_b4 Numeric.ok_15_105_b3 Numeric.ok_15_105_b2
private theorem mean15_106 : tested data15 dataPacked15 false 106 = true :=
  numericM106 Numeric.ok_15_106_a4 Numeric.ok_15_106_a3 Numeric.ok_15_106_a2 Numeric.ok_15_106_b4 Numeric.ok_15_106_b3 Numeric.ok_15_106_b2
private theorem mean15_107 : tested data15 dataPacked15 false 107 = true :=
  numericM107 Numeric.ok_15_107_a4 Numeric.ok_15_107_a3 Numeric.ok_15_107_a2 Numeric.ok_15_107_b4 Numeric.ok_15_107_b3 Numeric.ok_15_107_b2
private theorem mean15_108 : tested data15 dataPacked15 false 108 = true :=
  numericM108 Numeric.ok_15_108_a4 Numeric.ok_15_108_a3 Numeric.ok_15_108_a2 Numeric.ok_15_108_b4 Numeric.ok_15_108_b3 Numeric.ok_15_108_b2
private theorem mean15_109 : tested data15 dataPacked15 false 109 = true :=
  numericM109 Numeric.ok_15_109_a4 Numeric.ok_15_109_a3 Numeric.ok_15_109_a2 Numeric.ok_15_109_b4 Numeric.ok_15_109_b3 Numeric.ok_15_109_b2
private theorem mean15_110 : tested data15 dataPacked15 false 110 = true :=
  numericM110 Numeric.ok_15_110_a4 Numeric.ok_15_110_a3 Numeric.ok_15_110_a2 Numeric.ok_15_110_b4 Numeric.ok_15_110_b3 Numeric.ok_15_110_b2
private theorem mean15_111 : tested data15 dataPacked15 false 111 = true :=
  numericM111 Numeric.ok_15_111_a4 Numeric.ok_15_111_a3 Numeric.ok_15_111_a2 Numeric.ok_15_111_b4 Numeric.ok_15_111_b3 Numeric.ok_15_111_b2

theorem spanM15V104 : Segment data15 dataPacked15 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean15_104)
  (single mean15_105))
  (join 106 1 1
  (single mean15_106)
  (single mean15_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean15_108)
  (single mean15_109))
  (join 110 1 1
  (single mean15_110)
  (single mean15_111))))

private theorem mean15_120 : tested data15 dataPacked15 false 120 = true :=
  numericM120 Numeric.ok_15_120_a4 Numeric.ok_15_120_a3 Numeric.ok_15_120_a2 Numeric.ok_15_120_b4 Numeric.ok_15_120_b3 Numeric.ok_15_120_b2
private theorem mean15_121 : tested data15 dataPacked15 false 121 = true :=
  numericM121 Numeric.ok_15_121_a4 Numeric.ok_15_121_a3 Numeric.ok_15_121_a2 Numeric.ok_15_121_b4 Numeric.ok_15_121_b3 Numeric.ok_15_121_b2
private theorem mean15_122 : tested data15 dataPacked15 false 122 = true :=
  numericM122 Numeric.ok_15_122_a4 Numeric.ok_15_122_a3 Numeric.ok_15_122_a2 Numeric.ok_15_122_b4 Numeric.ok_15_122_b3 Numeric.ok_15_122_b2
private theorem mean15_123 : tested data15 dataPacked15 false 123 = true :=
  numericM123 Numeric.ok_15_123_a4 Numeric.ok_15_123_a3 Numeric.ok_15_123_a2 Numeric.ok_15_123_b4 Numeric.ok_15_123_b3 Numeric.ok_15_123_b2
private theorem mean15_124 : tested data15 dataPacked15 false 124 = true :=
  numericM124 Numeric.ok_15_124_a4 Numeric.ok_15_124_a3 Numeric.ok_15_124_a2 Numeric.ok_15_124_b4 Numeric.ok_15_124_b3 Numeric.ok_15_124_b2
private theorem mean15_125 : tested data15 dataPacked15 false 125 = true :=
  numericM125 Numeric.ok_15_125_a4 Numeric.ok_15_125_a3 Numeric.ok_15_125_a2 Numeric.ok_15_125_b4 Numeric.ok_15_125_b3 Numeric.ok_15_125_b2
private theorem mean15_126 : tested data15 dataPacked15 false 126 = true :=
  numericM126 Numeric.ok_15_126_a4 Numeric.ok_15_126_a3 Numeric.ok_15_126_a2 Numeric.ok_15_126_b4 Numeric.ok_15_126_b3 Numeric.ok_15_126_b2
private theorem mean15_127 : tested data15 dataPacked15 false 127 = true :=
  numericM127 Numeric.ok_15_127_a4 Numeric.ok_15_127_a3 Numeric.ok_15_127_a2 Numeric.ok_15_127_b4 Numeric.ok_15_127_b3 Numeric.ok_15_127_b2

theorem spanM15V120 : Segment data15 dataPacked15 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean15_120)
  (single mean15_121))
  (join 122 1 1
  (single mean15_122)
  (single mean15_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean15_124)
  (single mean15_125))
  (join 126 1 1
  (single mean15_126)
  (single mean15_127))))

private theorem mean15_128 : tested data15 dataPacked15 false 128 = true :=
  numericM128 Numeric.ok_15_128_a4 Numeric.ok_15_128_a3 Numeric.ok_15_128_a2 Numeric.ok_15_128_b4 Numeric.ok_15_128_b3 Numeric.ok_15_128_b2
private theorem mean15_129 : tested data15 dataPacked15 false 129 = true :=
  numericM129 Numeric.ok_15_129_a4 Numeric.ok_15_129_a3 Numeric.ok_15_129_a2 Numeric.ok_15_129_b4 Numeric.ok_15_129_b3 Numeric.ok_15_129_b2
private theorem mean15_130 : tested data15 dataPacked15 false 130 = true :=
  numericM130 Numeric.ok_15_130_a4 Numeric.ok_15_130_a3 Numeric.ok_15_130_a2 Numeric.ok_15_130_b4 Numeric.ok_15_130_b3 Numeric.ok_15_130_b2
private theorem mean15_131 : tested data15 dataPacked15 false 131 = true :=
  numericM131 Numeric.ok_15_131_a4 Numeric.ok_15_131_a3 Numeric.ok_15_131_a2 Numeric.ok_15_131_b4 Numeric.ok_15_131_b3 Numeric.ok_15_131_b2
private theorem mean15_132 : tested data15 dataPacked15 false 132 = true :=
  numericM132 Numeric.ok_15_132_a4 Numeric.ok_15_132_a3 Numeric.ok_15_132_a2 Numeric.ok_15_132_b4 Numeric.ok_15_132_b3 Numeric.ok_15_132_b2
private theorem mean15_133 : tested data15 dataPacked15 false 133 = true :=
  numericM133 Numeric.ok_15_133_a4 Numeric.ok_15_133_a3 Numeric.ok_15_133_a2 Numeric.ok_15_133_b4 Numeric.ok_15_133_b3 Numeric.ok_15_133_b2
private theorem mean15_134 : tested data15 dataPacked15 false 134 = true :=
  numericM134 Numeric.ok_15_134_a4 Numeric.ok_15_134_a3 Numeric.ok_15_134_a2 Numeric.ok_15_134_b4 Numeric.ok_15_134_b3 Numeric.ok_15_134_b2
private theorem mean15_135 : tested data15 dataPacked15 false 135 = true :=
  numericM135 Numeric.ok_15_135_a4 Numeric.ok_15_135_a3 Numeric.ok_15_135_a2 Numeric.ok_15_135_b4 Numeric.ok_15_135_b3 Numeric.ok_15_135_b2

theorem spanM15V128 : Segment data15 dataPacked15 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean15_128)
  (single mean15_129))
  (join 130 1 1
  (single mean15_130)
  (single mean15_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean15_132)
  (single mean15_133))
  (join 134 1 1
  (single mean15_134)
  (single mean15_135))))

private theorem mean15_136 : tested data15 dataPacked15 false 136 = true :=
  numericM136 Numeric.ok_15_136_a4 Numeric.ok_15_136_a3 Numeric.ok_15_136_a2 Numeric.ok_15_136_b4 Numeric.ok_15_136_b3 Numeric.ok_15_136_b2
private theorem mean15_137 : tested data15 dataPacked15 false 137 = true :=
  numericM137 Numeric.ok_15_137_a4 Numeric.ok_15_137_a3 Numeric.ok_15_137_a2 Numeric.ok_15_137_b4 Numeric.ok_15_137_b3 Numeric.ok_15_137_b2
private theorem mean15_138 : tested data15 dataPacked15 false 138 = true :=
  numericM138 Numeric.ok_15_138_a4 Numeric.ok_15_138_a3 Numeric.ok_15_138_a2 Numeric.ok_15_138_b4 Numeric.ok_15_138_b3 Numeric.ok_15_138_b2
private theorem mean15_139 : tested data15 dataPacked15 false 139 = true :=
  numericM139 Numeric.ok_15_139_a4 Numeric.ok_15_139_a3 Numeric.ok_15_139_a2 Numeric.ok_15_139_b4 Numeric.ok_15_139_b3 Numeric.ok_15_139_b2
private theorem mean15_140 : tested data15 dataPacked15 false 140 = true :=
  numericM140 Numeric.ok_15_140_a4 Numeric.ok_15_140_a3 Numeric.ok_15_140_a2 Numeric.ok_15_140_b4 Numeric.ok_15_140_b3 Numeric.ok_15_140_b2

theorem spanM15V136 : Segment data15 dataPacked15 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean15_136)
  (single mean15_137))
  (join 138 1 2
  (single mean15_138)
  (join 139 1 1
  (single mean15_139)
  (single mean15_140))))


end Reservations.Exterior.CertKernel.Mixed
