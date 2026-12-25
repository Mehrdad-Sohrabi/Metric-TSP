import Reservations.MixVerify12
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M12V000
import Reservations.NumericMix.M12V008
import Reservations.NumericMix.M12V016
import Reservations.NumericMix.M12V024
import Reservations.NumericMix.M12V032
import Reservations.NumericMix.M12V040
import Reservations.NumericMix.M12V064
import Reservations.NumericMix.M12V072
import Reservations.NumericMix.M12V104
import Reservations.NumericMix.M12V112
import Reservations.NumericMix.M12V120
import Reservations.NumericMix.M12V128
import Reservations.NumericMix.M12V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean12_000 : tested data12 dataPacked12 false 0 = true :=
  numericM000 Numeric.ok_12_000_a4 Numeric.ok_12_000_a3 Numeric.ok_12_000_a2 Numeric.ok_12_000_a1
private theorem mean12_001 : tested data12 dataPacked12 false 1 = true :=
  numericM001 Numeric.ok_12_001_a4 Numeric.ok_12_001_a3 Numeric.ok_12_001_a2 Numeric.ok_12_001_a1
private theorem mean12_002 : tested data12 dataPacked12 false 2 = true :=
  numericM002 Numeric.ok_12_002_a4 Numeric.ok_12_002_a3 Numeric.ok_12_002_a2 Numeric.ok_12_002_a1
private theorem mean12_003 : tested data12 dataPacked12 false 3 = true :=
  numericM003 Numeric.ok_12_003_a4 Numeric.ok_12_003_a3 Numeric.ok_12_003_a2 Numeric.ok_12_003_a1
private theorem mean12_004 : tested data12 dataPacked12 false 4 = true :=
  numericM004 Numeric.ok_12_004_a4 Numeric.ok_12_004_a3 Numeric.ok_12_004_a2 Numeric.ok_12_004_a1
private theorem mean12_005 : tested data12 dataPacked12 false 5 = true :=
  numericM005 Numeric.ok_12_005_a4 Numeric.ok_12_005_a3 Numeric.ok_12_005_a2 Numeric.ok_12_005_a1
private theorem mean12_006 : tested data12 dataPacked12 false 6 = true :=
  numericM006 Numeric.ok_12_006_a4 Numeric.ok_12_006_a3 Numeric.ok_12_006_a2 Numeric.ok_12_006_a1
private theorem mean12_007 : tested data12 dataPacked12 false 7 = true :=
  numericM007 Numeric.ok_12_007_a4 Numeric.ok_12_007_a3 Numeric.ok_12_007_a2 Numeric.ok_12_007_a1

theorem spanM12V000 : Segment data12 dataPacked12 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean12_000)
  (single mean12_001))
  (join 2 1 1
  (single mean12_002)
  (single mean12_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean12_004)
  (single mean12_005))
  (join 6 1 1
  (single mean12_006)
  (single mean12_007))))

private theorem mean12_008 : tested data12 dataPacked12 false 8 = true :=
  numericM008 Numeric.ok_12_008_a4 Numeric.ok_12_008_a3 Numeric.ok_12_008_a2 Numeric.ok_12_008_a1
private theorem mean12_009 : tested data12 dataPacked12 false 9 = true :=
  numericM009 Numeric.ok_12_009_a4 Numeric.ok_12_009_a3 Numeric.ok_12_009_a2 Numeric.ok_12_009_a1
private theorem mean12_010 : tested data12 dataPacked12 false 10 = true :=
  numericM010 Numeric.ok_12_010_a4 Numeric.ok_12_010_a3 Numeric.ok_12_010_a2 Numeric.ok_12_010_a1
private theorem mean12_011 : tested data12 dataPacked12 false 11 = true :=
  numericM011 Numeric.ok_12_011_a4 Numeric.ok_12_011_a3 Numeric.ok_12_011_a2 Numeric.ok_12_011_a1
private theorem mean12_012 : tested data12 dataPacked12 false 12 = true :=
  numericM012 Numeric.ok_12_012_a4 Numeric.ok_12_012_a3 Numeric.ok_12_012_a2 Numeric.ok_12_012_a1
private theorem mean12_013 : tested data12 dataPacked12 false 13 = true :=
  numericM013 Numeric.ok_12_013_a4 Numeric.ok_12_013_a3 Numeric.ok_12_013_a2 Numeric.ok_12_013_a1
private theorem mean12_014 : tested data12 dataPacked12 false 14 = true :=
  numericM014 Numeric.ok_12_014_a4 Numeric.ok_12_014_a3 Numeric.ok_12_014_a2 Numeric.ok_12_014_a1
private theorem mean12_015 : tested data12 dataPacked12 false 15 = true :=
  numericM015 Numeric.ok_12_015_a4 Numeric.ok_12_015_a3 Numeric.ok_12_015_a2 Numeric.ok_12_015_a1

theorem spanM12V008 : Segment data12 dataPacked12 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean12_008)
  (single mean12_009))
  (join 10 1 1
  (single mean12_010)
  (single mean12_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean12_012)
  (single mean12_013))
  (join 14 1 1
  (single mean12_014)
  (single mean12_015))))

private theorem mean12_016 : tested data12 dataPacked12 false 16 = true :=
  numericM016 Numeric.ok_12_016_a4 Numeric.ok_12_016_a3 Numeric.ok_12_016_a2 Numeric.ok_12_016_a1
private theorem mean12_017 : tested data12 dataPacked12 false 17 = true :=
  numericM017 Numeric.ok_12_017_a4 Numeric.ok_12_017_a3 Numeric.ok_12_017_a2 Numeric.ok_12_017_a1
private theorem mean12_018 : tested data12 dataPacked12 false 18 = true :=
  numericM018 Numeric.ok_12_018_a4 Numeric.ok_12_018_a3 Numeric.ok_12_018_a2 Numeric.ok_12_018_a1
private theorem mean12_019 : tested data12 dataPacked12 false 19 = true :=
  numericM019 Numeric.ok_12_019_a4 Numeric.ok_12_019_a3 Numeric.ok_12_019_a2 Numeric.ok_12_019_a1
private theorem mean12_020 : tested data12 dataPacked12 false 20 = true :=
  numericM020 Numeric.ok_12_020_a4 Numeric.ok_12_020_a3 Numeric.ok_12_020_a2 Numeric.ok_12_020_a1
private theorem mean12_021 : tested data12 dataPacked12 false 21 = true :=
  numericM021 Numeric.ok_12_021_a4 Numeric.ok_12_021_a3 Numeric.ok_12_021_a2 Numeric.ok_12_021_a1
private theorem mean12_022 : tested data12 dataPacked12 false 22 = true :=
  numericM022 Numeric.ok_12_022_a4 Numeric.ok_12_022_a3 Numeric.ok_12_022_a2 Numeric.ok_12_022_a1
private theorem mean12_023 : tested data12 dataPacked12 false 23 = true :=
  numericM023 Numeric.ok_12_023_a4 Numeric.ok_12_023_a3 Numeric.ok_12_023_a2 Numeric.ok_12_023_a1

theorem spanM12V016 : Segment data12 dataPacked12 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean12_016)
  (single mean12_017))
  (join 18 1 1
  (single mean12_018)
  (single mean12_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean12_020)
  (single mean12_021))
  (join 22 1 1
  (single mean12_022)
  (single mean12_023))))

private theorem mean12_024 : tested data12 dataPacked12 false 24 = true :=
  numericM024 Numeric.ok_12_024_a4 Numeric.ok_12_024_a3 Numeric.ok_12_024_a2 Numeric.ok_12_024_a1
private theorem mean12_025 : tested data12 dataPacked12 false 25 = true :=
  numericM025 Numeric.ok_12_025_a4 Numeric.ok_12_025_a3 Numeric.ok_12_025_a2 Numeric.ok_12_025_a1
private theorem mean12_026 : tested data12 dataPacked12 false 26 = true :=
  numericM026 Numeric.ok_12_026_a4 Numeric.ok_12_026_a3 Numeric.ok_12_026_a2 Numeric.ok_12_026_a1
private theorem mean12_027 : tested data12 dataPacked12 false 27 = true :=
  numericM027 Numeric.ok_12_027_a4 Numeric.ok_12_027_a3 Numeric.ok_12_027_a2 Numeric.ok_12_027_a1
private theorem mean12_028 : tested data12 dataPacked12 false 28 = true :=
  numericM028 Numeric.ok_12_028_a4 Numeric.ok_12_028_a3 Numeric.ok_12_028_a2 Numeric.ok_12_028_a1
private theorem mean12_029 : tested data12 dataPacked12 false 29 = true :=
  numericM029 Numeric.ok_12_029_a4 Numeric.ok_12_029_a3 Numeric.ok_12_029_a2 Numeric.ok_12_029_a1
private theorem mean12_030 : tested data12 dataPacked12 false 30 = true :=
  numericM030 Numeric.ok_12_030_a4 Numeric.ok_12_030_a3 Numeric.ok_12_030_a2 Numeric.ok_12_030_a1
private theorem mean12_031 : tested data12 dataPacked12 false 31 = true :=
  numericM031 Numeric.ok_12_031_a4 Numeric.ok_12_031_a3 Numeric.ok_12_031_a2 Numeric.ok_12_031_a1

theorem spanM12V024 : Segment data12 dataPacked12 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean12_024)
  (single mean12_025))
  (join 26 1 1
  (single mean12_026)
  (single mean12_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean12_028)
  (single mean12_029))
  (join 30 1 1
  (single mean12_030)
  (single mean12_031))))

private theorem mean12_032 : tested data12 dataPacked12 false 32 = true :=
  numericM032 Numeric.ok_12_032_a4 Numeric.ok_12_032_a3 Numeric.ok_12_032_a2 Numeric.ok_12_032_a1
private theorem mean12_033 : tested data12 dataPacked12 false 33 = true :=
  numericM033 Numeric.ok_12_033_a4 Numeric.ok_12_033_a3 Numeric.ok_12_033_a2 Numeric.ok_12_033_a1
private theorem mean12_034 : tested data12 dataPacked12 false 34 = true :=
  numericM034 Numeric.ok_12_034_a4 Numeric.ok_12_034_a3 Numeric.ok_12_034_a2 Numeric.ok_12_034_a1
private theorem mean12_035 : tested data12 dataPacked12 false 35 = true :=
  numericM035 Numeric.ok_12_035_a4 Numeric.ok_12_035_a3 Numeric.ok_12_035_a2 Numeric.ok_12_035_a1
private theorem mean12_036 : tested data12 dataPacked12 false 36 = true :=
  numericM036 Numeric.ok_12_036_a4 Numeric.ok_12_036_a3 Numeric.ok_12_036_a2 Numeric.ok_12_036_a1
private theorem mean12_037 : tested data12 dataPacked12 false 37 = true :=
  numericM037 Numeric.ok_12_037_a4 Numeric.ok_12_037_a3 Numeric.ok_12_037_a2 Numeric.ok_12_037_a1
private theorem mean12_038 : tested data12 dataPacked12 false 38 = true :=
  numericM038 Numeric.ok_12_038_a4 Numeric.ok_12_038_a3 Numeric.ok_12_038_a2 Numeric.ok_12_038_a1
private theorem mean12_039 : tested data12 dataPacked12 false 39 = true :=
  numericM039 Numeric.ok_12_039_a4 Numeric.ok_12_039_a3 Numeric.ok_12_039_a2 Numeric.ok_12_039_a1

theorem spanM12V032 : Segment data12 dataPacked12 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean12_032)
  (single mean12_033))
  (join 34 1 1
  (single mean12_034)
  (single mean12_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean12_036)
  (single mean12_037))
  (join 38 1 1
  (single mean12_038)
  (single mean12_039))))

private theorem mean12_040 : tested data12 dataPacked12 false 40 = true :=
  numericM040 Numeric.ok_12_040_a4 Numeric.ok_12_040_a3 Numeric.ok_12_040_a2 Numeric.ok_12_040_a1
private theorem mean12_041 : tested data12 dataPacked12 false 41 = true :=
  numericM041 Numeric.ok_12_041_a4 Numeric.ok_12_041_a3 Numeric.ok_12_041_a2 Numeric.ok_12_041_a1
private theorem mean12_042 : tested data12 dataPacked12 false 42 = true :=
  numericM042 Numeric.ok_12_042_a4 Numeric.ok_12_042_a3 Numeric.ok_12_042_a2 Numeric.ok_12_042_a1
private theorem mean12_043 : tested data12 dataPacked12 false 43 = true :=
  numericM043 Numeric.ok_12_043_a4 Numeric.ok_12_043_a3 Numeric.ok_12_043_a2 Numeric.ok_12_043_a1
private theorem mean12_044 : tested data12 dataPacked12 false 44 = true :=
  numericM044 Numeric.ok_12_044_a4 Numeric.ok_12_044_a3 Numeric.ok_12_044_a2 Numeric.ok_12_044_a1
private theorem mean12_045 : tested data12 dataPacked12 false 45 = true :=
  numericM045 Numeric.ok_12_045_a4 Numeric.ok_12_045_a3 Numeric.ok_12_045_a2 Numeric.ok_12_045_a1
private theorem mean12_046 : tested data12 dataPacked12 false 46 = true :=
  numericM046 Numeric.ok_12_046_a4 Numeric.ok_12_046_a3 Numeric.ok_12_046_a2 Numeric.ok_12_046_a1
private theorem mean12_047 : tested data12 dataPacked12 false 47 = true :=
  numericM047 Numeric.ok_12_047_a4 Numeric.ok_12_047_a3 Numeric.ok_12_047_a2 Numeric.ok_12_047_a1

theorem spanM12V040 : Segment data12 dataPacked12 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean12_040)
  (single mean12_041))
  (join 42 1 1
  (single mean12_042)
  (single mean12_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean12_044)
  (single mean12_045))
  (join 46 1 1
  (single mean12_046)
  (single mean12_047))))

private theorem mean12_064 : tested data12 dataPacked12 false 64 = true :=
  numericM064 Numeric.ok_12_064_a4 Numeric.ok_12_064_a3 Numeric.ok_12_064_a2 Numeric.ok_12_064_a1
private theorem mean12_065 : tested data12 dataPacked12 false 65 = true :=
  numericM065 Numeric.ok_12_065_a4 Numeric.ok_12_065_a3 Numeric.ok_12_065_a2 Numeric.ok_12_065_a1
private theorem mean12_066 : tested data12 dataPacked12 false 66 = true :=
  numericM066 Numeric.ok_12_066_a4 Numeric.ok_12_066_a3 Numeric.ok_12_066_a2 Numeric.ok_12_066_a1
private theorem mean12_067 : tested data12 dataPacked12 false 67 = true :=
  numericM067 Numeric.ok_12_067_a4 Numeric.ok_12_067_a3 Numeric.ok_12_067_a2 Numeric.ok_12_067_a1
private theorem mean12_068 : tested data12 dataPacked12 false 68 = true :=
  numericM068 Numeric.ok_12_068_a4 Numeric.ok_12_068_a3 Numeric.ok_12_068_a2 Numeric.ok_12_068_a1
private theorem mean12_069 : tested data12 dataPacked12 false 69 = true :=
  numericM069 Numeric.ok_12_069_a4 Numeric.ok_12_069_a3 Numeric.ok_12_069_a2 Numeric.ok_12_069_a1
private theorem mean12_070 : tested data12 dataPacked12 false 70 = true :=
  numericM070 Numeric.ok_12_070_a4 Numeric.ok_12_070_a3 Numeric.ok_12_070_a2 Numeric.ok_12_070_a1
private theorem mean12_071 : tested data12 dataPacked12 false 71 = true :=
  numericM071 Numeric.ok_12_071_a4 Numeric.ok_12_071_a3 Numeric.ok_12_071_a2 Numeric.ok_12_071_a1

theorem spanM12V064 : Segment data12 dataPacked12 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean12_064)
  (single mean12_065))
  (join 66 1 1
  (single mean12_066)
  (single mean12_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean12_068)
  (single mean12_069))
  (join 70 1 1
  (single mean12_070)
  (single mean12_071))))

private theorem mean12_072 : tested data12 dataPacked12 false 72 = true :=
  numericM072 Numeric.ok_12_072_a4 Numeric.ok_12_072_a3 Numeric.ok_12_072_a2 Numeric.ok_12_072_a1
private theorem mean12_073 : tested data12 dataPacked12 false 73 = true :=
  numericM073 Numeric.ok_12_073_a4 Numeric.ok_12_073_a3 Numeric.ok_12_073_a2 Numeric.ok_12_073_a1
private theorem mean12_074 : tested data12 dataPacked12 false 74 = true :=
  numericM074 Numeric.ok_12_074_a4 Numeric.ok_12_074_a3 Numeric.ok_12_074_a2 Numeric.ok_12_074_a1
private theorem mean12_075 : tested data12 dataPacked12 false 75 = true :=
  numericM075 Numeric.ok_12_075_a4 Numeric.ok_12_075_a3 Numeric.ok_12_075_a2 Numeric.ok_12_075_a1
private theorem mean12_076 : tested data12 dataPacked12 false 76 = true :=
  numericM076 Numeric.ok_12_076_a4 Numeric.ok_12_076_a3 Numeric.ok_12_076_a2 Numeric.ok_12_076_a1
private theorem mean12_077 : tested data12 dataPacked12 false 77 = true :=
  numericM077 Numeric.ok_12_077_a4 Numeric.ok_12_077_a3 Numeric.ok_12_077_a2 Numeric.ok_12_077_a1
private theorem mean12_078 : tested data12 dataPacked12 false 78 = true :=
  numericM078 Numeric.ok_12_078_a4 Numeric.ok_12_078_a3 Numeric.ok_12_078_a2 Numeric.ok_12_078_a1
private theorem mean12_079 : tested data12 dataPacked12 false 79 = true :=
  numericM079 Numeric.ok_12_079_a4 Numeric.ok_12_079_a3 Numeric.ok_12_079_a2 Numeric.ok_12_079_a1

theorem spanM12V072 : Segment data12 dataPacked12 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean12_072)
  (single mean12_073))
  (join 74 1 1
  (single mean12_074)
  (single mean12_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean12_076)
  (single mean12_077))
  (join 78 1 1
  (single mean12_078)
  (single mean12_079))))

private theorem mean12_104 : tested data12 dataPacked12 false 104 = true :=
  numericM104 Numeric.ok_12_104_a4 Numeric.ok_12_104_a3 Numeric.ok_12_104_a2 Numeric.ok_12_104_b4 Numeric.ok_12_104_b3 Numeric.ok_12_104_b2
private theorem mean12_105 : tested data12 dataPacked12 false 105 = true :=
  numericM105 Numeric.ok_12_105_a4 Numeric.ok_12_105_a3 Numeric.ok_12_105_a2 Numeric.ok_12_105_b4 Numeric.ok_12_105_b3 Numeric.ok_12_105_b2
private theorem mean12_106 : tested data12 dataPacked12 false 106 = true :=
  numericM106 Numeric.ok_12_106_a4 Numeric.ok_12_106_a3 Numeric.ok_12_106_a2 Numeric.ok_12_106_b4 Numeric.ok_12_106_b3 Numeric.ok_12_106_b2
private theorem mean12_107 : tested data12 dataPacked12 false 107 = true :=
  numericM107 Numeric.ok_12_107_a4 Numeric.ok_12_107_a3 Numeric.ok_12_107_a2 Numeric.ok_12_107_b4 Numeric.ok_12_107_b3 Numeric.ok_12_107_b2
private theorem mean12_108 : tested data12 dataPacked12 false 108 = true :=
  numericM108 Numeric.ok_12_108_a4 Numeric.ok_12_108_a3 Numeric.ok_12_108_a2 Numeric.ok_12_108_b4 Numeric.ok_12_108_b3 Numeric.ok_12_108_b2
private theorem mean12_109 : tested data12 dataPacked12 false 109 = true :=
  numericM109 Numeric.ok_12_109_a4 Numeric.ok_12_109_a3 Numeric.ok_12_109_a2 Numeric.ok_12_109_b4 Numeric.ok_12_109_b3 Numeric.ok_12_109_b2
private theorem mean12_110 : tested data12 dataPacked12 false 110 = true :=
  numericM110 Numeric.ok_12_110_a4 Numeric.ok_12_110_a3 Numeric.ok_12_110_a2 Numeric.ok_12_110_b4 Numeric.ok_12_110_b3 Numeric.ok_12_110_b2
private theorem mean12_111 : tested data12 dataPacked12 false 111 = true :=
  numericM111 Numeric.ok_12_111_a4 Numeric.ok_12_111_a3 Numeric.ok_12_111_a2 Numeric.ok_12_111_b4 Numeric.ok_12_111_b3 Numeric.ok_12_111_b2

theorem spanM12V104 : Segment data12 dataPacked12 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean12_104)
  (single mean12_105))
  (join 106 1 1
  (single mean12_106)
  (single mean12_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean12_108)
  (single mean12_109))
  (join 110 1 1
  (single mean12_110)
  (single mean12_111))))

private theorem mean12_112 : tested data12 dataPacked12 false 112 = true :=
  numericM112 Numeric.ok_12_112_a4 Numeric.ok_12_112_a3 Numeric.ok_12_112_a2 Numeric.ok_12_112_b4 Numeric.ok_12_112_b3 Numeric.ok_12_112_b2
private theorem mean12_113 : tested data12 dataPacked12 false 113 = true :=
  numericM113 Numeric.ok_12_113_a4 Numeric.ok_12_113_a3 Numeric.ok_12_113_a2 Numeric.ok_12_113_b4 Numeric.ok_12_113_b3 Numeric.ok_12_113_b2
private theorem mean12_114 : tested data12 dataPacked12 false 114 = true :=
  numericM114 Numeric.ok_12_114_a4 Numeric.ok_12_114_a3 Numeric.ok_12_114_a2 Numeric.ok_12_114_b4 Numeric.ok_12_114_b3 Numeric.ok_12_114_b2
private theorem mean12_115 : tested data12 dataPacked12 false 115 = true :=
  numericM115 Numeric.ok_12_115_a4 Numeric.ok_12_115_a3 Numeric.ok_12_115_a2 Numeric.ok_12_115_b4 Numeric.ok_12_115_b3 Numeric.ok_12_115_b2
private theorem mean12_116 : tested data12 dataPacked12 false 116 = true :=
  numericM116 Numeric.ok_12_116_a4 Numeric.ok_12_116_a3 Numeric.ok_12_116_a2 Numeric.ok_12_116_b4 Numeric.ok_12_116_b3 Numeric.ok_12_116_b2
private theorem mean12_117 : tested data12 dataPacked12 false 117 = true :=
  numericM117 Numeric.ok_12_117_a4 Numeric.ok_12_117_a3 Numeric.ok_12_117_a2 Numeric.ok_12_117_b4 Numeric.ok_12_117_b3 Numeric.ok_12_117_b2
private theorem mean12_118 : tested data12 dataPacked12 false 118 = true :=
  numericM118 Numeric.ok_12_118_a4 Numeric.ok_12_118_a3 Numeric.ok_12_118_a2 Numeric.ok_12_118_b4 Numeric.ok_12_118_b3 Numeric.ok_12_118_b2
private theorem mean12_119 : tested data12 dataPacked12 false 119 = true :=
  numericM119 Numeric.ok_12_119_a4 Numeric.ok_12_119_a3 Numeric.ok_12_119_a2 Numeric.ok_12_119_b4 Numeric.ok_12_119_b3 Numeric.ok_12_119_b2

theorem spanM12V112 : Segment data12 dataPacked12 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean12_112)
  (single mean12_113))
  (join 114 1 1
  (single mean12_114)
  (single mean12_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean12_116)
  (single mean12_117))
  (join 118 1 1
  (single mean12_118)
  (single mean12_119))))

private theorem mean12_120 : tested data12 dataPacked12 false 120 = true :=
  numericM120 Numeric.ok_12_120_a4 Numeric.ok_12_120_a3 Numeric.ok_12_120_a2 Numeric.ok_12_120_b4 Numeric.ok_12_120_b3 Numeric.ok_12_120_b2
private theorem mean12_121 : tested data12 dataPacked12 false 121 = true :=
  numericM121 Numeric.ok_12_121_a4 Numeric.ok_12_121_a3 Numeric.ok_12_121_a2 Numeric.ok_12_121_b4 Numeric.ok_12_121_b3 Numeric.ok_12_121_b2
private theorem mean12_122 : tested data12 dataPacked12 false 122 = true :=
  numericM122 Numeric.ok_12_122_a4 Numeric.ok_12_122_a3 Numeric.ok_12_122_a2 Numeric.ok_12_122_b4 Numeric.ok_12_122_b3 Numeric.ok_12_122_b2
private theorem mean12_123 : tested data12 dataPacked12 false 123 = true :=
  numericM123 Numeric.ok_12_123_a4 Numeric.ok_12_123_a3 Numeric.ok_12_123_a2 Numeric.ok_12_123_b4 Numeric.ok_12_123_b3 Numeric.ok_12_123_b2
private theorem mean12_124 : tested data12 dataPacked12 false 124 = true :=
  numericM124 Numeric.ok_12_124_a4 Numeric.ok_12_124_a3 Numeric.ok_12_124_a2 Numeric.ok_12_124_b4 Numeric.ok_12_124_b3 Numeric.ok_12_124_b2
private theorem mean12_125 : tested data12 dataPacked12 false 125 = true :=
  numericM125 Numeric.ok_12_125_a4 Numeric.ok_12_125_a3 Numeric.ok_12_125_a2 Numeric.ok_12_125_b4 Numeric.ok_12_125_b3 Numeric.ok_12_125_b2
private theorem mean12_126 : tested data12 dataPacked12 false 126 = true :=
  numericM126 Numeric.ok_12_126_a4 Numeric.ok_12_126_a3 Numeric.ok_12_126_a2 Numeric.ok_12_126_b4 Numeric.ok_12_126_b3 Numeric.ok_12_126_b2
private theorem mean12_127 : tested data12 dataPacked12 false 127 = true :=
  numericM127 Numeric.ok_12_127_a4 Numeric.ok_12_127_a3 Numeric.ok_12_127_a2 Numeric.ok_12_127_b4 Numeric.ok_12_127_b3 Numeric.ok_12_127_b2

theorem spanM12V120 : Segment data12 dataPacked12 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean12_120)
  (single mean12_121))
  (join 122 1 1
  (single mean12_122)
  (single mean12_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean12_124)
  (single mean12_125))
  (join 126 1 1
  (single mean12_126)
  (single mean12_127))))

private theorem mean12_128 : tested data12 dataPacked12 false 128 = true :=
  numericM128 Numeric.ok_12_128_a4 Numeric.ok_12_128_a3 Numeric.ok_12_128_a2 Numeric.ok_12_128_b4 Numeric.ok_12_128_b3 Numeric.ok_12_128_b2
private theorem mean12_129 : tested data12 dataPacked12 false 129 = true :=
  numericM129 Numeric.ok_12_129_a4 Numeric.ok_12_129_a3 Numeric.ok_12_129_a2 Numeric.ok_12_129_b4 Numeric.ok_12_129_b3 Numeric.ok_12_129_b2
private theorem mean12_130 : tested data12 dataPacked12 false 130 = true :=
  numericM130 Numeric.ok_12_130_a4 Numeric.ok_12_130_a3 Numeric.ok_12_130_a2 Numeric.ok_12_130_b4 Numeric.ok_12_130_b3 Numeric.ok_12_130_b2
private theorem mean12_131 : tested data12 dataPacked12 false 131 = true :=
  numericM131 Numeric.ok_12_131_a4 Numeric.ok_12_131_a3 Numeric.ok_12_131_a2 Numeric.ok_12_131_b4 Numeric.ok_12_131_b3 Numeric.ok_12_131_b2
private theorem mean12_132 : tested data12 dataPacked12 false 132 = true :=
  numericM132 Numeric.ok_12_132_a4 Numeric.ok_12_132_a3 Numeric.ok_12_132_a2 Numeric.ok_12_132_b4 Numeric.ok_12_132_b3 Numeric.ok_12_132_b2
private theorem mean12_133 : tested data12 dataPacked12 false 133 = true :=
  numericM133 Numeric.ok_12_133_a4 Numeric.ok_12_133_a3 Numeric.ok_12_133_a2 Numeric.ok_12_133_b4 Numeric.ok_12_133_b3 Numeric.ok_12_133_b2
private theorem mean12_134 : tested data12 dataPacked12 false 134 = true :=
  numericM134 Numeric.ok_12_134_a4 Numeric.ok_12_134_a3 Numeric.ok_12_134_a2 Numeric.ok_12_134_b4 Numeric.ok_12_134_b3 Numeric.ok_12_134_b2
private theorem mean12_135 : tested data12 dataPacked12 false 135 = true :=
  numericM135 Numeric.ok_12_135_a4 Numeric.ok_12_135_a3 Numeric.ok_12_135_a2 Numeric.ok_12_135_b4 Numeric.ok_12_135_b3 Numeric.ok_12_135_b2

theorem spanM12V128 : Segment data12 dataPacked12 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean12_128)
  (single mean12_129))
  (join 130 1 1
  (single mean12_130)
  (single mean12_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean12_132)
  (single mean12_133))
  (join 134 1 1
  (single mean12_134)
  (single mean12_135))))

private theorem mean12_136 : tested data12 dataPacked12 false 136 = true :=
  numericM136 Numeric.ok_12_136_a4 Numeric.ok_12_136_a3 Numeric.ok_12_136_a2 Numeric.ok_12_136_b4 Numeric.ok_12_136_b3 Numeric.ok_12_136_b2
private theorem mean12_137 : tested data12 dataPacked12 false 137 = true :=
  numericM137 Numeric.ok_12_137_a4 Numeric.ok_12_137_a3 Numeric.ok_12_137_a2 Numeric.ok_12_137_b4 Numeric.ok_12_137_b3 Numeric.ok_12_137_b2
private theorem mean12_138 : tested data12 dataPacked12 false 138 = true :=
  numericM138 Numeric.ok_12_138_a4 Numeric.ok_12_138_a3 Numeric.ok_12_138_a2 Numeric.ok_12_138_b4 Numeric.ok_12_138_b3 Numeric.ok_12_138_b2
private theorem mean12_139 : tested data12 dataPacked12 false 139 = true :=
  numericM139 Numeric.ok_12_139_a4 Numeric.ok_12_139_a3 Numeric.ok_12_139_a2 Numeric.ok_12_139_b4 Numeric.ok_12_139_b3 Numeric.ok_12_139_b2
private theorem mean12_140 : tested data12 dataPacked12 false 140 = true :=
  numericM140 Numeric.ok_12_140_a4 Numeric.ok_12_140_a3 Numeric.ok_12_140_a2 Numeric.ok_12_140_b4 Numeric.ok_12_140_b3 Numeric.ok_12_140_b2

theorem spanM12V136 : Segment data12 dataPacked12 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean12_136)
  (single mean12_137))
  (join 138 1 2
  (single mean12_138)
  (join 139 1 1
  (single mean12_139)
  (single mean12_140))))


end Reservations.Exterior.CertKernel.Mixed
