import Reservations.MixVerify16
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M16V000
import Reservations.NumericMix.M16V008
import Reservations.NumericMix.M16V016
import Reservations.NumericMix.M16V024
import Reservations.NumericMix.M16V032
import Reservations.NumericMix.M16V040
import Reservations.NumericMix.M16V072
import Reservations.NumericMix.M16V104
import Reservations.NumericMix.M16V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean16_000 : tested data16 dataPacked16 false 0 = true :=
  numericM000 Numeric.ok_16_000_a4 Numeric.ok_16_000_a3 Numeric.ok_16_000_a2 Numeric.ok_16_000_a1
private theorem mean16_001 : tested data16 dataPacked16 false 1 = true :=
  numericM001 Numeric.ok_16_001_a4 Numeric.ok_16_001_a3 Numeric.ok_16_001_a2 Numeric.ok_16_001_a1
private theorem mean16_002 : tested data16 dataPacked16 false 2 = true :=
  numericM002 Numeric.ok_16_002_a4 Numeric.ok_16_002_a3 Numeric.ok_16_002_a2 Numeric.ok_16_002_a1
private theorem mean16_003 : tested data16 dataPacked16 false 3 = true :=
  numericM003 Numeric.ok_16_003_a4 Numeric.ok_16_003_a3 Numeric.ok_16_003_a2 Numeric.ok_16_003_a1
private theorem mean16_004 : tested data16 dataPacked16 false 4 = true :=
  numericM004 Numeric.ok_16_004_a4 Numeric.ok_16_004_a3 Numeric.ok_16_004_a2 Numeric.ok_16_004_a1
private theorem mean16_005 : tested data16 dataPacked16 false 5 = true :=
  numericM005 Numeric.ok_16_005_a4 Numeric.ok_16_005_a3 Numeric.ok_16_005_a2 Numeric.ok_16_005_a1
private theorem mean16_006 : tested data16 dataPacked16 false 6 = true :=
  numericM006 Numeric.ok_16_006_a4 Numeric.ok_16_006_a3 Numeric.ok_16_006_a2 Numeric.ok_16_006_a1
private theorem mean16_007 : tested data16 dataPacked16 false 7 = true :=
  numericM007 Numeric.ok_16_007_a4 Numeric.ok_16_007_a3 Numeric.ok_16_007_a2 Numeric.ok_16_007_a1

theorem spanM16V000 : Segment data16 dataPacked16 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean16_000)
  (single mean16_001))
  (join 2 1 1
  (single mean16_002)
  (single mean16_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean16_004)
  (single mean16_005))
  (join 6 1 1
  (single mean16_006)
  (single mean16_007))))

private theorem mean16_008 : tested data16 dataPacked16 false 8 = true :=
  numericM008 Numeric.ok_16_008_a4 Numeric.ok_16_008_a3 Numeric.ok_16_008_a2 Numeric.ok_16_008_a1
private theorem mean16_009 : tested data16 dataPacked16 false 9 = true :=
  numericM009 Numeric.ok_16_009_a4 Numeric.ok_16_009_a3 Numeric.ok_16_009_a2 Numeric.ok_16_009_a1
private theorem mean16_010 : tested data16 dataPacked16 false 10 = true :=
  numericM010 Numeric.ok_16_010_a4 Numeric.ok_16_010_a3 Numeric.ok_16_010_a2 Numeric.ok_16_010_a1
private theorem mean16_011 : tested data16 dataPacked16 false 11 = true :=
  numericM011 Numeric.ok_16_011_a4 Numeric.ok_16_011_a3 Numeric.ok_16_011_a2 Numeric.ok_16_011_a1
private theorem mean16_012 : tested data16 dataPacked16 false 12 = true :=
  numericM012 Numeric.ok_16_012_a4 Numeric.ok_16_012_a3 Numeric.ok_16_012_a2 Numeric.ok_16_012_a1
private theorem mean16_013 : tested data16 dataPacked16 false 13 = true :=
  numericM013 Numeric.ok_16_013_a4 Numeric.ok_16_013_a3 Numeric.ok_16_013_a2 Numeric.ok_16_013_a1
private theorem mean16_014 : tested data16 dataPacked16 false 14 = true :=
  numericM014 Numeric.ok_16_014_a4 Numeric.ok_16_014_a3 Numeric.ok_16_014_a2 Numeric.ok_16_014_a1
private theorem mean16_015 : tested data16 dataPacked16 false 15 = true :=
  numericM015 Numeric.ok_16_015_a4 Numeric.ok_16_015_a3 Numeric.ok_16_015_a2 Numeric.ok_16_015_a1

theorem spanM16V008 : Segment data16 dataPacked16 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean16_008)
  (single mean16_009))
  (join 10 1 1
  (single mean16_010)
  (single mean16_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean16_012)
  (single mean16_013))
  (join 14 1 1
  (single mean16_014)
  (single mean16_015))))

private theorem mean16_016 : tested data16 dataPacked16 false 16 = true :=
  numericM016 Numeric.ok_16_016_a4 Numeric.ok_16_016_a3 Numeric.ok_16_016_a2 Numeric.ok_16_016_a1
private theorem mean16_017 : tested data16 dataPacked16 false 17 = true :=
  numericM017 Numeric.ok_16_017_a4 Numeric.ok_16_017_a3 Numeric.ok_16_017_a2 Numeric.ok_16_017_a1
private theorem mean16_018 : tested data16 dataPacked16 false 18 = true :=
  numericM018 Numeric.ok_16_018_a4 Numeric.ok_16_018_a3 Numeric.ok_16_018_a2 Numeric.ok_16_018_a1
private theorem mean16_019 : tested data16 dataPacked16 false 19 = true :=
  numericM019 Numeric.ok_16_019_a4 Numeric.ok_16_019_a3 Numeric.ok_16_019_a2 Numeric.ok_16_019_a1
private theorem mean16_020 : tested data16 dataPacked16 false 20 = true :=
  numericM020 Numeric.ok_16_020_a4 Numeric.ok_16_020_a3 Numeric.ok_16_020_a2 Numeric.ok_16_020_a1
private theorem mean16_021 : tested data16 dataPacked16 false 21 = true :=
  numericM021 Numeric.ok_16_021_a4 Numeric.ok_16_021_a3 Numeric.ok_16_021_a2 Numeric.ok_16_021_a1
private theorem mean16_022 : tested data16 dataPacked16 false 22 = true :=
  numericM022 Numeric.ok_16_022_a4 Numeric.ok_16_022_a3 Numeric.ok_16_022_a2 Numeric.ok_16_022_a1
private theorem mean16_023 : tested data16 dataPacked16 false 23 = true :=
  numericM023 Numeric.ok_16_023_a4 Numeric.ok_16_023_a3 Numeric.ok_16_023_a2 Numeric.ok_16_023_a1

theorem spanM16V016 : Segment data16 dataPacked16 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean16_016)
  (single mean16_017))
  (join 18 1 1
  (single mean16_018)
  (single mean16_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean16_020)
  (single mean16_021))
  (join 22 1 1
  (single mean16_022)
  (single mean16_023))))

private theorem mean16_024 : tested data16 dataPacked16 false 24 = true :=
  numericM024 Numeric.ok_16_024_a4 Numeric.ok_16_024_a3 Numeric.ok_16_024_a2 Numeric.ok_16_024_a1
private theorem mean16_025 : tested data16 dataPacked16 false 25 = true :=
  numericM025 Numeric.ok_16_025_a4 Numeric.ok_16_025_a3 Numeric.ok_16_025_a2 Numeric.ok_16_025_a1
private theorem mean16_026 : tested data16 dataPacked16 false 26 = true :=
  numericM026 Numeric.ok_16_026_a4 Numeric.ok_16_026_a3 Numeric.ok_16_026_a2 Numeric.ok_16_026_a1
private theorem mean16_027 : tested data16 dataPacked16 false 27 = true :=
  numericM027 Numeric.ok_16_027_a4 Numeric.ok_16_027_a3 Numeric.ok_16_027_a2 Numeric.ok_16_027_a1
private theorem mean16_028 : tested data16 dataPacked16 false 28 = true :=
  numericM028 Numeric.ok_16_028_a4 Numeric.ok_16_028_a3 Numeric.ok_16_028_a2 Numeric.ok_16_028_a1
private theorem mean16_029 : tested data16 dataPacked16 false 29 = true :=
  numericM029 Numeric.ok_16_029_a4 Numeric.ok_16_029_a3 Numeric.ok_16_029_a2 Numeric.ok_16_029_a1
private theorem mean16_030 : tested data16 dataPacked16 false 30 = true :=
  numericM030 Numeric.ok_16_030_a4 Numeric.ok_16_030_a3 Numeric.ok_16_030_a2 Numeric.ok_16_030_a1
private theorem mean16_031 : tested data16 dataPacked16 false 31 = true :=
  numericM031 Numeric.ok_16_031_a4 Numeric.ok_16_031_a3 Numeric.ok_16_031_a2 Numeric.ok_16_031_a1

theorem spanM16V024 : Segment data16 dataPacked16 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean16_024)
  (single mean16_025))
  (join 26 1 1
  (single mean16_026)
  (single mean16_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean16_028)
  (single mean16_029))
  (join 30 1 1
  (single mean16_030)
  (single mean16_031))))

private theorem mean16_032 : tested data16 dataPacked16 false 32 = true :=
  numericM032 Numeric.ok_16_032_a4 Numeric.ok_16_032_a3 Numeric.ok_16_032_a2 Numeric.ok_16_032_a1
private theorem mean16_033 : tested data16 dataPacked16 false 33 = true :=
  numericM033 Numeric.ok_16_033_a4 Numeric.ok_16_033_a3 Numeric.ok_16_033_a2 Numeric.ok_16_033_a1
private theorem mean16_034 : tested data16 dataPacked16 false 34 = true :=
  numericM034 Numeric.ok_16_034_a4 Numeric.ok_16_034_a3 Numeric.ok_16_034_a2 Numeric.ok_16_034_a1
private theorem mean16_035 : tested data16 dataPacked16 false 35 = true :=
  numericM035 Numeric.ok_16_035_a4 Numeric.ok_16_035_a3 Numeric.ok_16_035_a2 Numeric.ok_16_035_a1
private theorem mean16_036 : tested data16 dataPacked16 false 36 = true :=
  numericM036 Numeric.ok_16_036_a4 Numeric.ok_16_036_a3 Numeric.ok_16_036_a2 Numeric.ok_16_036_a1
private theorem mean16_037 : tested data16 dataPacked16 false 37 = true :=
  numericM037 Numeric.ok_16_037_a4 Numeric.ok_16_037_a3 Numeric.ok_16_037_a2 Numeric.ok_16_037_a1
private theorem mean16_038 : tested data16 dataPacked16 false 38 = true :=
  numericM038 Numeric.ok_16_038_a4 Numeric.ok_16_038_a3 Numeric.ok_16_038_a2 Numeric.ok_16_038_a1
private theorem mean16_039 : tested data16 dataPacked16 false 39 = true :=
  numericM039 Numeric.ok_16_039_a4 Numeric.ok_16_039_a3 Numeric.ok_16_039_a2 Numeric.ok_16_039_a1

theorem spanM16V032 : Segment data16 dataPacked16 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean16_032)
  (single mean16_033))
  (join 34 1 1
  (single mean16_034)
  (single mean16_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean16_036)
  (single mean16_037))
  (join 38 1 1
  (single mean16_038)
  (single mean16_039))))

private theorem mean16_040 : tested data16 dataPacked16 false 40 = true :=
  numericM040 Numeric.ok_16_040_a4 Numeric.ok_16_040_a3 Numeric.ok_16_040_a2 Numeric.ok_16_040_a1
private theorem mean16_041 : tested data16 dataPacked16 false 41 = true :=
  numericM041 Numeric.ok_16_041_a4 Numeric.ok_16_041_a3 Numeric.ok_16_041_a2 Numeric.ok_16_041_a1
private theorem mean16_042 : tested data16 dataPacked16 false 42 = true :=
  numericM042 Numeric.ok_16_042_a4 Numeric.ok_16_042_a3 Numeric.ok_16_042_a2 Numeric.ok_16_042_a1
private theorem mean16_043 : tested data16 dataPacked16 false 43 = true :=
  numericM043 Numeric.ok_16_043_a4 Numeric.ok_16_043_a3 Numeric.ok_16_043_a2 Numeric.ok_16_043_a1
private theorem mean16_044 : tested data16 dataPacked16 false 44 = true :=
  numericM044 Numeric.ok_16_044_a4 Numeric.ok_16_044_a3 Numeric.ok_16_044_a2 Numeric.ok_16_044_a1
private theorem mean16_045 : tested data16 dataPacked16 false 45 = true :=
  numericM045 Numeric.ok_16_045_a4 Numeric.ok_16_045_a3 Numeric.ok_16_045_a2 Numeric.ok_16_045_a1
private theorem mean16_046 : tested data16 dataPacked16 false 46 = true :=
  numericM046 Numeric.ok_16_046_a4 Numeric.ok_16_046_a3 Numeric.ok_16_046_a2 Numeric.ok_16_046_a1
private theorem mean16_047 : tested data16 dataPacked16 false 47 = true :=
  numericM047 Numeric.ok_16_047_a4 Numeric.ok_16_047_a3 Numeric.ok_16_047_a2 Numeric.ok_16_047_a1

theorem spanM16V040 : Segment data16 dataPacked16 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean16_040)
  (single mean16_041))
  (join 42 1 1
  (single mean16_042)
  (single mean16_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean16_044)
  (single mean16_045))
  (join 46 1 1
  (single mean16_046)
  (single mean16_047))))

private theorem mean16_072 : tested data16 dataPacked16 false 72 = true :=
  numericM072 Numeric.ok_16_072_a4 Numeric.ok_16_072_a3 Numeric.ok_16_072_a2 Numeric.ok_16_072_a1
private theorem mean16_073 : tested data16 dataPacked16 false 73 = true :=
  numericM073 Numeric.ok_16_073_a4 Numeric.ok_16_073_a3 Numeric.ok_16_073_a2 Numeric.ok_16_073_a1
private theorem mean16_074 : tested data16 dataPacked16 false 74 = true :=
  numericM074 Numeric.ok_16_074_a4 Numeric.ok_16_074_a3 Numeric.ok_16_074_a2 Numeric.ok_16_074_a1
private theorem mean16_075 : tested data16 dataPacked16 false 75 = true :=
  numericM075 Numeric.ok_16_075_a4 Numeric.ok_16_075_a3 Numeric.ok_16_075_a2 Numeric.ok_16_075_a1
private theorem mean16_076 : tested data16 dataPacked16 false 76 = true :=
  numericM076 Numeric.ok_16_076_a4 Numeric.ok_16_076_a3 Numeric.ok_16_076_a2 Numeric.ok_16_076_a1
private theorem mean16_077 : tested data16 dataPacked16 false 77 = true :=
  numericM077 Numeric.ok_16_077_a4 Numeric.ok_16_077_a3 Numeric.ok_16_077_a2 Numeric.ok_16_077_a1
private theorem mean16_078 : tested data16 dataPacked16 false 78 = true :=
  numericM078 Numeric.ok_16_078_a4 Numeric.ok_16_078_a3 Numeric.ok_16_078_a2 Numeric.ok_16_078_a1
private theorem mean16_079 : tested data16 dataPacked16 false 79 = true :=
  numericM079 Numeric.ok_16_079_a4 Numeric.ok_16_079_a3 Numeric.ok_16_079_a2 Numeric.ok_16_079_a1

theorem spanM16V072 : Segment data16 dataPacked16 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean16_072)
  (single mean16_073))
  (join 74 1 1
  (single mean16_074)
  (single mean16_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean16_076)
  (single mean16_077))
  (join 78 1 1
  (single mean16_078)
  (single mean16_079))))

private theorem mean16_104 : tested data16 dataPacked16 true 104 = true :=
  numericS104 Numeric.ok_16_104_a4 Numeric.ok_16_104_a5 Numeric.ok_16_104_a3 Numeric.ok_16_104_a2 Numeric.ok_16_104_b4 Numeric.ok_16_104_b5 Numeric.ok_16_104_b3 Numeric.ok_16_104_b2
private theorem mean16_105 : tested data16 dataPacked16 true 105 = true :=
  numericS105 Numeric.ok_16_105_a4 Numeric.ok_16_105_a5 Numeric.ok_16_105_a3 Numeric.ok_16_105_a2 Numeric.ok_16_105_b4 Numeric.ok_16_105_b5 Numeric.ok_16_105_b3 Numeric.ok_16_105_b2
private theorem mean16_106 : tested data16 dataPacked16 true 106 = true :=
  numericS106 Numeric.ok_16_106_a4 Numeric.ok_16_106_a5 Numeric.ok_16_106_a3 Numeric.ok_16_106_a2 Numeric.ok_16_106_b4 Numeric.ok_16_106_b5 Numeric.ok_16_106_b3 Numeric.ok_16_106_b2
private theorem mean16_107 : tested data16 dataPacked16 true 107 = true :=
  numericS107 Numeric.ok_16_107_a4 Numeric.ok_16_107_a5 Numeric.ok_16_107_a3 Numeric.ok_16_107_a2 Numeric.ok_16_107_b4 Numeric.ok_16_107_b5 Numeric.ok_16_107_b3 Numeric.ok_16_107_b2
private theorem mean16_108 : tested data16 dataPacked16 true 108 = true :=
  numericS108 Numeric.ok_16_108_a4 Numeric.ok_16_108_a5 Numeric.ok_16_108_a3 Numeric.ok_16_108_a2 Numeric.ok_16_108_b4 Numeric.ok_16_108_b5 Numeric.ok_16_108_b3 Numeric.ok_16_108_b2
private theorem mean16_109 : tested data16 dataPacked16 true 109 = true :=
  numericS109 Numeric.ok_16_109_a4 Numeric.ok_16_109_a5 Numeric.ok_16_109_a3 Numeric.ok_16_109_a2 Numeric.ok_16_109_b4 Numeric.ok_16_109_b5 Numeric.ok_16_109_b3 Numeric.ok_16_109_b2
private theorem mean16_110 : tested data16 dataPacked16 true 110 = true :=
  numericS110 Numeric.ok_16_110_a4 Numeric.ok_16_110_a5 Numeric.ok_16_110_a3 Numeric.ok_16_110_a2 Numeric.ok_16_110_b4 Numeric.ok_16_110_b5 Numeric.ok_16_110_b3 Numeric.ok_16_110_b2
private theorem mean16_111 : tested data16 dataPacked16 true 111 = true :=
  numericS111 Numeric.ok_16_111_a4 Numeric.ok_16_111_a5 Numeric.ok_16_111_a3 Numeric.ok_16_111_a2 Numeric.ok_16_111_b4 Numeric.ok_16_111_b5 Numeric.ok_16_111_b3 Numeric.ok_16_111_b2

theorem spanM16V104 : Segment data16 dataPacked16 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean16_104)
  (single mean16_105))
  (join 106 1 1
  (single mean16_106)
  (single mean16_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean16_108)
  (single mean16_109))
  (join 110 1 1
  (single mean16_110)
  (single mean16_111))))

private theorem mean16_136 : tested data16 dataPacked16 false 136 = true :=
  numericM136 Numeric.ok_16_136_a4 Numeric.ok_16_136_a3 Numeric.ok_16_136_a2 Numeric.ok_16_136_b4 Numeric.ok_16_136_b3 Numeric.ok_16_136_b2
private theorem mean16_137 : tested data16 dataPacked16 false 137 = true :=
  numericM137 Numeric.ok_16_137_a4 Numeric.ok_16_137_a3 Numeric.ok_16_137_a2 Numeric.ok_16_137_b4 Numeric.ok_16_137_b3 Numeric.ok_16_137_b2
private theorem mean16_138 : tested data16 dataPacked16 false 138 = true :=
  numericM138 Numeric.ok_16_138_a4 Numeric.ok_16_138_a3 Numeric.ok_16_138_a2 Numeric.ok_16_138_b4 Numeric.ok_16_138_b3 Numeric.ok_16_138_b2
private theorem mean16_139 : tested data16 dataPacked16 false 139 = true :=
  numericM139 Numeric.ok_16_139_a4 Numeric.ok_16_139_a3 Numeric.ok_16_139_a2 Numeric.ok_16_139_b4 Numeric.ok_16_139_b3 Numeric.ok_16_139_b2
private theorem mean16_140 : tested data16 dataPacked16 false 140 = true :=
  numericM140 Numeric.ok_16_140_a4 Numeric.ok_16_140_a3 Numeric.ok_16_140_a2 Numeric.ok_16_140_b4 Numeric.ok_16_140_b3 Numeric.ok_16_140_b2

theorem spanM16V136 : Segment data16 dataPacked16 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean16_136)
  (single mean16_137))
  (join 138 1 2
  (single mean16_138)
  (join 139 1 1
  (single mean16_139)
  (single mean16_140))))


end Reservations.Exterior.CertKernel.Mixed
