import Reservations.MixVerify08
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M08V000
import Reservations.NumericMix.M08V008
import Reservations.NumericMix.M08V016
import Reservations.NumericMix.M08V024
import Reservations.NumericMix.M08V032
import Reservations.NumericMix.M08V040
import Reservations.NumericMix.M08V048
import Reservations.NumericMix.M08V104
import Reservations.NumericMix.M08V112
import Reservations.NumericMix.M08V120
import Reservations.NumericMix.M08V128
import Reservations.NumericMix.M08V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean08_000 : tested data08 dataPacked08 false 0 = true :=
  numericM000 Numeric.ok_08_000_a4 Numeric.ok_08_000_a3 Numeric.ok_08_000_a2 Numeric.ok_08_000_a1
private theorem mean08_001 : tested data08 dataPacked08 false 1 = true :=
  numericM001 Numeric.ok_08_001_a4 Numeric.ok_08_001_a3 Numeric.ok_08_001_a2 Numeric.ok_08_001_a1
private theorem mean08_002 : tested data08 dataPacked08 false 2 = true :=
  numericM002 Numeric.ok_08_002_a4 Numeric.ok_08_002_a3 Numeric.ok_08_002_a2 Numeric.ok_08_002_a1
private theorem mean08_003 : tested data08 dataPacked08 false 3 = true :=
  numericM003 Numeric.ok_08_003_a4 Numeric.ok_08_003_a3 Numeric.ok_08_003_a2 Numeric.ok_08_003_a1
private theorem mean08_004 : tested data08 dataPacked08 false 4 = true :=
  numericM004 Numeric.ok_08_004_a4 Numeric.ok_08_004_a3 Numeric.ok_08_004_a2 Numeric.ok_08_004_a1
private theorem mean08_005 : tested data08 dataPacked08 false 5 = true :=
  numericM005 Numeric.ok_08_005_a4 Numeric.ok_08_005_a3 Numeric.ok_08_005_a2 Numeric.ok_08_005_a1
private theorem mean08_006 : tested data08 dataPacked08 false 6 = true :=
  numericM006 Numeric.ok_08_006_a4 Numeric.ok_08_006_a3 Numeric.ok_08_006_a2 Numeric.ok_08_006_a1
private theorem mean08_007 : tested data08 dataPacked08 false 7 = true :=
  numericM007 Numeric.ok_08_007_a4 Numeric.ok_08_007_a3 Numeric.ok_08_007_a2 Numeric.ok_08_007_a1

theorem spanM08V000 : Segment data08 dataPacked08 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean08_000)
  (single mean08_001))
  (join 2 1 1
  (single mean08_002)
  (single mean08_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean08_004)
  (single mean08_005))
  (join 6 1 1
  (single mean08_006)
  (single mean08_007))))

private theorem mean08_008 : tested data08 dataPacked08 false 8 = true :=
  numericM008 Numeric.ok_08_008_a4 Numeric.ok_08_008_a3 Numeric.ok_08_008_a2 Numeric.ok_08_008_a1
private theorem mean08_009 : tested data08 dataPacked08 false 9 = true :=
  numericM009 Numeric.ok_08_009_a4 Numeric.ok_08_009_a3 Numeric.ok_08_009_a2 Numeric.ok_08_009_a1
private theorem mean08_010 : tested data08 dataPacked08 false 10 = true :=
  numericM010 Numeric.ok_08_010_a4 Numeric.ok_08_010_a3 Numeric.ok_08_010_a2 Numeric.ok_08_010_a1
private theorem mean08_011 : tested data08 dataPacked08 false 11 = true :=
  numericM011 Numeric.ok_08_011_a4 Numeric.ok_08_011_a3 Numeric.ok_08_011_a2 Numeric.ok_08_011_a1
private theorem mean08_012 : tested data08 dataPacked08 false 12 = true :=
  numericM012 Numeric.ok_08_012_a4 Numeric.ok_08_012_a3 Numeric.ok_08_012_a2 Numeric.ok_08_012_a1
private theorem mean08_013 : tested data08 dataPacked08 false 13 = true :=
  numericM013 Numeric.ok_08_013_a4 Numeric.ok_08_013_a3 Numeric.ok_08_013_a2 Numeric.ok_08_013_a1
private theorem mean08_014 : tested data08 dataPacked08 false 14 = true :=
  numericM014 Numeric.ok_08_014_a4 Numeric.ok_08_014_a3 Numeric.ok_08_014_a2 Numeric.ok_08_014_a1
private theorem mean08_015 : tested data08 dataPacked08 false 15 = true :=
  numericM015 Numeric.ok_08_015_a4 Numeric.ok_08_015_a3 Numeric.ok_08_015_a2 Numeric.ok_08_015_a1

theorem spanM08V008 : Segment data08 dataPacked08 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean08_008)
  (single mean08_009))
  (join 10 1 1
  (single mean08_010)
  (single mean08_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean08_012)
  (single mean08_013))
  (join 14 1 1
  (single mean08_014)
  (single mean08_015))))

private theorem mean08_016 : tested data08 dataPacked08 false 16 = true :=
  numericM016 Numeric.ok_08_016_a4 Numeric.ok_08_016_a3 Numeric.ok_08_016_a2 Numeric.ok_08_016_a1
private theorem mean08_017 : tested data08 dataPacked08 false 17 = true :=
  numericM017 Numeric.ok_08_017_a4 Numeric.ok_08_017_a3 Numeric.ok_08_017_a2 Numeric.ok_08_017_a1
private theorem mean08_018 : tested data08 dataPacked08 false 18 = true :=
  numericM018 Numeric.ok_08_018_a4 Numeric.ok_08_018_a3 Numeric.ok_08_018_a2 Numeric.ok_08_018_a1
private theorem mean08_019 : tested data08 dataPacked08 false 19 = true :=
  numericM019 Numeric.ok_08_019_a4 Numeric.ok_08_019_a3 Numeric.ok_08_019_a2 Numeric.ok_08_019_a1
private theorem mean08_020 : tested data08 dataPacked08 false 20 = true :=
  numericM020 Numeric.ok_08_020_a4 Numeric.ok_08_020_a3 Numeric.ok_08_020_a2 Numeric.ok_08_020_a1
private theorem mean08_021 : tested data08 dataPacked08 false 21 = true :=
  numericM021 Numeric.ok_08_021_a4 Numeric.ok_08_021_a3 Numeric.ok_08_021_a2 Numeric.ok_08_021_a1
private theorem mean08_022 : tested data08 dataPacked08 false 22 = true :=
  numericM022 Numeric.ok_08_022_a4 Numeric.ok_08_022_a3 Numeric.ok_08_022_a2 Numeric.ok_08_022_a1
private theorem mean08_023 : tested data08 dataPacked08 false 23 = true :=
  numericM023 Numeric.ok_08_023_a4 Numeric.ok_08_023_a3 Numeric.ok_08_023_a2 Numeric.ok_08_023_a1

theorem spanM08V016 : Segment data08 dataPacked08 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean08_016)
  (single mean08_017))
  (join 18 1 1
  (single mean08_018)
  (single mean08_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean08_020)
  (single mean08_021))
  (join 22 1 1
  (single mean08_022)
  (single mean08_023))))

private theorem mean08_024 : tested data08 dataPacked08 false 24 = true :=
  numericM024 Numeric.ok_08_024_a4 Numeric.ok_08_024_a3 Numeric.ok_08_024_a2 Numeric.ok_08_024_a1
private theorem mean08_025 : tested data08 dataPacked08 false 25 = true :=
  numericM025 Numeric.ok_08_025_a4 Numeric.ok_08_025_a3 Numeric.ok_08_025_a2 Numeric.ok_08_025_a1
private theorem mean08_026 : tested data08 dataPacked08 false 26 = true :=
  numericM026 Numeric.ok_08_026_a4 Numeric.ok_08_026_a3 Numeric.ok_08_026_a2 Numeric.ok_08_026_a1
private theorem mean08_027 : tested data08 dataPacked08 false 27 = true :=
  numericM027 Numeric.ok_08_027_a4 Numeric.ok_08_027_a3 Numeric.ok_08_027_a2 Numeric.ok_08_027_a1
private theorem mean08_028 : tested data08 dataPacked08 false 28 = true :=
  numericM028 Numeric.ok_08_028_a4 Numeric.ok_08_028_a3 Numeric.ok_08_028_a2 Numeric.ok_08_028_a1
private theorem mean08_029 : tested data08 dataPacked08 false 29 = true :=
  numericM029 Numeric.ok_08_029_a4 Numeric.ok_08_029_a3 Numeric.ok_08_029_a2 Numeric.ok_08_029_a1
private theorem mean08_030 : tested data08 dataPacked08 false 30 = true :=
  numericM030 Numeric.ok_08_030_a4 Numeric.ok_08_030_a3 Numeric.ok_08_030_a2 Numeric.ok_08_030_a1
private theorem mean08_031 : tested data08 dataPacked08 false 31 = true :=
  numericM031 Numeric.ok_08_031_a4 Numeric.ok_08_031_a3 Numeric.ok_08_031_a2 Numeric.ok_08_031_a1

theorem spanM08V024 : Segment data08 dataPacked08 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean08_024)
  (single mean08_025))
  (join 26 1 1
  (single mean08_026)
  (single mean08_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean08_028)
  (single mean08_029))
  (join 30 1 1
  (single mean08_030)
  (single mean08_031))))

private theorem mean08_032 : tested data08 dataPacked08 false 32 = true :=
  numericM032 Numeric.ok_08_032_a4 Numeric.ok_08_032_a3 Numeric.ok_08_032_a2 Numeric.ok_08_032_a1
private theorem mean08_033 : tested data08 dataPacked08 false 33 = true :=
  numericM033 Numeric.ok_08_033_a4 Numeric.ok_08_033_a3 Numeric.ok_08_033_a2 Numeric.ok_08_033_a1
private theorem mean08_034 : tested data08 dataPacked08 false 34 = true :=
  numericM034 Numeric.ok_08_034_a4 Numeric.ok_08_034_a3 Numeric.ok_08_034_a2 Numeric.ok_08_034_a1
private theorem mean08_035 : tested data08 dataPacked08 false 35 = true :=
  numericM035 Numeric.ok_08_035_a4 Numeric.ok_08_035_a3 Numeric.ok_08_035_a2 Numeric.ok_08_035_a1
private theorem mean08_036 : tested data08 dataPacked08 false 36 = true :=
  numericM036 Numeric.ok_08_036_a4 Numeric.ok_08_036_a3 Numeric.ok_08_036_a2 Numeric.ok_08_036_a1
private theorem mean08_037 : tested data08 dataPacked08 false 37 = true :=
  numericM037 Numeric.ok_08_037_a4 Numeric.ok_08_037_a3 Numeric.ok_08_037_a2 Numeric.ok_08_037_a1
private theorem mean08_038 : tested data08 dataPacked08 false 38 = true :=
  numericM038 Numeric.ok_08_038_a4 Numeric.ok_08_038_a3 Numeric.ok_08_038_a2 Numeric.ok_08_038_a1
private theorem mean08_039 : tested data08 dataPacked08 false 39 = true :=
  numericM039 Numeric.ok_08_039_a4 Numeric.ok_08_039_a3 Numeric.ok_08_039_a2 Numeric.ok_08_039_a1

theorem spanM08V032 : Segment data08 dataPacked08 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean08_032)
  (single mean08_033))
  (join 34 1 1
  (single mean08_034)
  (single mean08_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean08_036)
  (single mean08_037))
  (join 38 1 1
  (single mean08_038)
  (single mean08_039))))

private theorem mean08_040 : tested data08 dataPacked08 false 40 = true :=
  numericM040 Numeric.ok_08_040_a4 Numeric.ok_08_040_a3 Numeric.ok_08_040_a2 Numeric.ok_08_040_a1
private theorem mean08_041 : tested data08 dataPacked08 false 41 = true :=
  numericM041 Numeric.ok_08_041_a4 Numeric.ok_08_041_a3 Numeric.ok_08_041_a2 Numeric.ok_08_041_a1
private theorem mean08_042 : tested data08 dataPacked08 false 42 = true :=
  numericM042 Numeric.ok_08_042_a4 Numeric.ok_08_042_a3 Numeric.ok_08_042_a2 Numeric.ok_08_042_a1
private theorem mean08_043 : tested data08 dataPacked08 false 43 = true :=
  numericM043 Numeric.ok_08_043_a4 Numeric.ok_08_043_a3 Numeric.ok_08_043_a2 Numeric.ok_08_043_a1
private theorem mean08_044 : tested data08 dataPacked08 false 44 = true :=
  numericM044 Numeric.ok_08_044_a4 Numeric.ok_08_044_a3 Numeric.ok_08_044_a2 Numeric.ok_08_044_a1
private theorem mean08_045 : tested data08 dataPacked08 false 45 = true :=
  numericM045 Numeric.ok_08_045_a4 Numeric.ok_08_045_a3 Numeric.ok_08_045_a2 Numeric.ok_08_045_a1
private theorem mean08_046 : tested data08 dataPacked08 false 46 = true :=
  numericM046 Numeric.ok_08_046_a4 Numeric.ok_08_046_a3 Numeric.ok_08_046_a2 Numeric.ok_08_046_a1
private theorem mean08_047 : tested data08 dataPacked08 false 47 = true :=
  numericM047 Numeric.ok_08_047_a4 Numeric.ok_08_047_a3 Numeric.ok_08_047_a2 Numeric.ok_08_047_a1

theorem spanM08V040 : Segment data08 dataPacked08 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean08_040)
  (single mean08_041))
  (join 42 1 1
  (single mean08_042)
  (single mean08_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean08_044)
  (single mean08_045))
  (join 46 1 1
  (single mean08_046)
  (single mean08_047))))

private theorem mean08_048 : tested data08 dataPacked08 false 48 = true :=
  numericM048 Numeric.ok_08_048_a4 Numeric.ok_08_048_a3 Numeric.ok_08_048_a2 Numeric.ok_08_048_a1
private theorem mean08_049 : tested data08 dataPacked08 false 49 = true :=
  numericM049 Numeric.ok_08_049_a4 Numeric.ok_08_049_a3 Numeric.ok_08_049_a2 Numeric.ok_08_049_a1
private theorem mean08_050 : tested data08 dataPacked08 false 50 = true :=
  numericM050 Numeric.ok_08_050_a4 Numeric.ok_08_050_a3 Numeric.ok_08_050_a2 Numeric.ok_08_050_a1
private theorem mean08_051 : tested data08 dataPacked08 false 51 = true :=
  numericM051 Numeric.ok_08_051_a4 Numeric.ok_08_051_a3 Numeric.ok_08_051_a2 Numeric.ok_08_051_a1
private theorem mean08_052 : tested data08 dataPacked08 false 52 = true :=
  numericM052 Numeric.ok_08_052_a4 Numeric.ok_08_052_a3 Numeric.ok_08_052_a2 Numeric.ok_08_052_a1
private theorem mean08_053 : tested data08 dataPacked08 false 53 = true :=
  numericM053 Numeric.ok_08_053_a4 Numeric.ok_08_053_a3 Numeric.ok_08_053_a2 Numeric.ok_08_053_a1
private theorem mean08_054 : tested data08 dataPacked08 false 54 = true :=
  numericM054 Numeric.ok_08_054_a4 Numeric.ok_08_054_a3 Numeric.ok_08_054_a2 Numeric.ok_08_054_a1
private theorem mean08_055 : tested data08 dataPacked08 false 55 = true :=
  numericM055 Numeric.ok_08_055_a4 Numeric.ok_08_055_a3 Numeric.ok_08_055_a2 Numeric.ok_08_055_a1

theorem spanM08V048 : Segment data08 dataPacked08 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean08_048)
  (single mean08_049))
  (join 50 1 1
  (single mean08_050)
  (single mean08_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean08_052)
  (single mean08_053))
  (join 54 1 1
  (single mean08_054)
  (single mean08_055))))

private theorem mean08_104 : tested data08 dataPacked08 false 104 = true :=
  numericM104 Numeric.ok_08_104_a4 Numeric.ok_08_104_a3 Numeric.ok_08_104_a2 Numeric.ok_08_104_b4 Numeric.ok_08_104_b3 Numeric.ok_08_104_b2
private theorem mean08_105 : tested data08 dataPacked08 false 105 = true :=
  numericM105 Numeric.ok_08_105_a4 Numeric.ok_08_105_a3 Numeric.ok_08_105_a2 Numeric.ok_08_105_b4 Numeric.ok_08_105_b3 Numeric.ok_08_105_b2
private theorem mean08_106 : tested data08 dataPacked08 false 106 = true :=
  numericM106 Numeric.ok_08_106_a4 Numeric.ok_08_106_a3 Numeric.ok_08_106_a2 Numeric.ok_08_106_b4 Numeric.ok_08_106_b3 Numeric.ok_08_106_b2
private theorem mean08_107 : tested data08 dataPacked08 false 107 = true :=
  numericM107 Numeric.ok_08_107_a4 Numeric.ok_08_107_a3 Numeric.ok_08_107_a2 Numeric.ok_08_107_b4 Numeric.ok_08_107_b3 Numeric.ok_08_107_b2
private theorem mean08_108 : tested data08 dataPacked08 false 108 = true :=
  numericM108 Numeric.ok_08_108_a4 Numeric.ok_08_108_a3 Numeric.ok_08_108_a2 Numeric.ok_08_108_b4 Numeric.ok_08_108_b3 Numeric.ok_08_108_b2
private theorem mean08_109 : tested data08 dataPacked08 false 109 = true :=
  numericM109 Numeric.ok_08_109_a4 Numeric.ok_08_109_a3 Numeric.ok_08_109_a2 Numeric.ok_08_109_b4 Numeric.ok_08_109_b3 Numeric.ok_08_109_b2
private theorem mean08_110 : tested data08 dataPacked08 false 110 = true :=
  numericM110 Numeric.ok_08_110_a4 Numeric.ok_08_110_a3 Numeric.ok_08_110_a2 Numeric.ok_08_110_b4 Numeric.ok_08_110_b3 Numeric.ok_08_110_b2
private theorem mean08_111 : tested data08 dataPacked08 false 111 = true :=
  numericM111 Numeric.ok_08_111_a4 Numeric.ok_08_111_a3 Numeric.ok_08_111_a2 Numeric.ok_08_111_b4 Numeric.ok_08_111_b3 Numeric.ok_08_111_b2

theorem spanM08V104 : Segment data08 dataPacked08 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean08_104)
  (single mean08_105))
  (join 106 1 1
  (single mean08_106)
  (single mean08_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean08_108)
  (single mean08_109))
  (join 110 1 1
  (single mean08_110)
  (single mean08_111))))

private theorem mean08_112 : tested data08 dataPacked08 false 112 = true :=
  numericM112 Numeric.ok_08_112_a4 Numeric.ok_08_112_a3 Numeric.ok_08_112_a2 Numeric.ok_08_112_b4 Numeric.ok_08_112_b3 Numeric.ok_08_112_b2
private theorem mean08_113 : tested data08 dataPacked08 false 113 = true :=
  numericM113 Numeric.ok_08_113_a4 Numeric.ok_08_113_a3 Numeric.ok_08_113_a2 Numeric.ok_08_113_b4 Numeric.ok_08_113_b3 Numeric.ok_08_113_b2
private theorem mean08_114 : tested data08 dataPacked08 false 114 = true :=
  numericM114 Numeric.ok_08_114_a4 Numeric.ok_08_114_a3 Numeric.ok_08_114_a2 Numeric.ok_08_114_b4 Numeric.ok_08_114_b3 Numeric.ok_08_114_b2
private theorem mean08_115 : tested data08 dataPacked08 false 115 = true :=
  numericM115 Numeric.ok_08_115_a4 Numeric.ok_08_115_a3 Numeric.ok_08_115_a2 Numeric.ok_08_115_b4 Numeric.ok_08_115_b3 Numeric.ok_08_115_b2
private theorem mean08_116 : tested data08 dataPacked08 false 116 = true :=
  numericM116 Numeric.ok_08_116_a4 Numeric.ok_08_116_a3 Numeric.ok_08_116_a2 Numeric.ok_08_116_b4 Numeric.ok_08_116_b3 Numeric.ok_08_116_b2
private theorem mean08_117 : tested data08 dataPacked08 false 117 = true :=
  numericM117 Numeric.ok_08_117_a4 Numeric.ok_08_117_a3 Numeric.ok_08_117_a2 Numeric.ok_08_117_b4 Numeric.ok_08_117_b3 Numeric.ok_08_117_b2
private theorem mean08_118 : tested data08 dataPacked08 false 118 = true :=
  numericM118 Numeric.ok_08_118_a4 Numeric.ok_08_118_a3 Numeric.ok_08_118_a2 Numeric.ok_08_118_b4 Numeric.ok_08_118_b3 Numeric.ok_08_118_b2
private theorem mean08_119 : tested data08 dataPacked08 false 119 = true :=
  numericM119 Numeric.ok_08_119_a4 Numeric.ok_08_119_a3 Numeric.ok_08_119_a2 Numeric.ok_08_119_b4 Numeric.ok_08_119_b3 Numeric.ok_08_119_b2

theorem spanM08V112 : Segment data08 dataPacked08 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean08_112)
  (single mean08_113))
  (join 114 1 1
  (single mean08_114)
  (single mean08_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean08_116)
  (single mean08_117))
  (join 118 1 1
  (single mean08_118)
  (single mean08_119))))

private theorem mean08_120 : tested data08 dataPacked08 false 120 = true :=
  numericM120 Numeric.ok_08_120_a4 Numeric.ok_08_120_a3 Numeric.ok_08_120_a2 Numeric.ok_08_120_b4 Numeric.ok_08_120_b3 Numeric.ok_08_120_b2
private theorem mean08_121 : tested data08 dataPacked08 false 121 = true :=
  numericM121 Numeric.ok_08_121_a4 Numeric.ok_08_121_a3 Numeric.ok_08_121_a2 Numeric.ok_08_121_b4 Numeric.ok_08_121_b3 Numeric.ok_08_121_b2
private theorem mean08_122 : tested data08 dataPacked08 false 122 = true :=
  numericM122 Numeric.ok_08_122_a4 Numeric.ok_08_122_a3 Numeric.ok_08_122_a2 Numeric.ok_08_122_b4 Numeric.ok_08_122_b3 Numeric.ok_08_122_b2
private theorem mean08_123 : tested data08 dataPacked08 false 123 = true :=
  numericM123 Numeric.ok_08_123_a4 Numeric.ok_08_123_a3 Numeric.ok_08_123_a2 Numeric.ok_08_123_b4 Numeric.ok_08_123_b3 Numeric.ok_08_123_b2
private theorem mean08_124 : tested data08 dataPacked08 false 124 = true :=
  numericM124 Numeric.ok_08_124_a4 Numeric.ok_08_124_a3 Numeric.ok_08_124_a2 Numeric.ok_08_124_b4 Numeric.ok_08_124_b3 Numeric.ok_08_124_b2
private theorem mean08_125 : tested data08 dataPacked08 false 125 = true :=
  numericM125 Numeric.ok_08_125_a4 Numeric.ok_08_125_a3 Numeric.ok_08_125_a2 Numeric.ok_08_125_b4 Numeric.ok_08_125_b3 Numeric.ok_08_125_b2
private theorem mean08_126 : tested data08 dataPacked08 false 126 = true :=
  numericM126 Numeric.ok_08_126_a4 Numeric.ok_08_126_a3 Numeric.ok_08_126_a2 Numeric.ok_08_126_b4 Numeric.ok_08_126_b3 Numeric.ok_08_126_b2
private theorem mean08_127 : tested data08 dataPacked08 false 127 = true :=
  numericM127 Numeric.ok_08_127_a4 Numeric.ok_08_127_a3 Numeric.ok_08_127_a2 Numeric.ok_08_127_b4 Numeric.ok_08_127_b3 Numeric.ok_08_127_b2

theorem spanM08V120 : Segment data08 dataPacked08 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean08_120)
  (single mean08_121))
  (join 122 1 1
  (single mean08_122)
  (single mean08_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean08_124)
  (single mean08_125))
  (join 126 1 1
  (single mean08_126)
  (single mean08_127))))

private theorem mean08_128 : tested data08 dataPacked08 false 128 = true :=
  numericM128 Numeric.ok_08_128_a4 Numeric.ok_08_128_a3 Numeric.ok_08_128_a2 Numeric.ok_08_128_b4 Numeric.ok_08_128_b3 Numeric.ok_08_128_b2
private theorem mean08_129 : tested data08 dataPacked08 false 129 = true :=
  numericM129 Numeric.ok_08_129_a4 Numeric.ok_08_129_a3 Numeric.ok_08_129_a2 Numeric.ok_08_129_b4 Numeric.ok_08_129_b3 Numeric.ok_08_129_b2
private theorem mean08_130 : tested data08 dataPacked08 false 130 = true :=
  numericM130 Numeric.ok_08_130_a4 Numeric.ok_08_130_a3 Numeric.ok_08_130_a2 Numeric.ok_08_130_b4 Numeric.ok_08_130_b3 Numeric.ok_08_130_b2
private theorem mean08_131 : tested data08 dataPacked08 false 131 = true :=
  numericM131 Numeric.ok_08_131_a4 Numeric.ok_08_131_a3 Numeric.ok_08_131_a2 Numeric.ok_08_131_b4 Numeric.ok_08_131_b3 Numeric.ok_08_131_b2
private theorem mean08_132 : tested data08 dataPacked08 false 132 = true :=
  numericM132 Numeric.ok_08_132_a4 Numeric.ok_08_132_a3 Numeric.ok_08_132_a2 Numeric.ok_08_132_b4 Numeric.ok_08_132_b3 Numeric.ok_08_132_b2
private theorem mean08_133 : tested data08 dataPacked08 false 133 = true :=
  numericM133 Numeric.ok_08_133_a4 Numeric.ok_08_133_a3 Numeric.ok_08_133_a2 Numeric.ok_08_133_b4 Numeric.ok_08_133_b3 Numeric.ok_08_133_b2
private theorem mean08_134 : tested data08 dataPacked08 false 134 = true :=
  numericM134 Numeric.ok_08_134_a4 Numeric.ok_08_134_a3 Numeric.ok_08_134_a2 Numeric.ok_08_134_b4 Numeric.ok_08_134_b3 Numeric.ok_08_134_b2
private theorem mean08_135 : tested data08 dataPacked08 false 135 = true :=
  numericM135 Numeric.ok_08_135_a4 Numeric.ok_08_135_a3 Numeric.ok_08_135_a2 Numeric.ok_08_135_b4 Numeric.ok_08_135_b3 Numeric.ok_08_135_b2

theorem spanM08V128 : Segment data08 dataPacked08 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean08_128)
  (single mean08_129))
  (join 130 1 1
  (single mean08_130)
  (single mean08_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean08_132)
  (single mean08_133))
  (join 134 1 1
  (single mean08_134)
  (single mean08_135))))

private theorem mean08_136 : tested data08 dataPacked08 false 136 = true :=
  numericM136 Numeric.ok_08_136_a4 Numeric.ok_08_136_a3 Numeric.ok_08_136_a2 Numeric.ok_08_136_b4 Numeric.ok_08_136_b3 Numeric.ok_08_136_b2
private theorem mean08_137 : tested data08 dataPacked08 false 137 = true :=
  numericM137 Numeric.ok_08_137_a4 Numeric.ok_08_137_a3 Numeric.ok_08_137_a2 Numeric.ok_08_137_b4 Numeric.ok_08_137_b3 Numeric.ok_08_137_b2
private theorem mean08_138 : tested data08 dataPacked08 false 138 = true :=
  numericM138 Numeric.ok_08_138_a4 Numeric.ok_08_138_a3 Numeric.ok_08_138_a2 Numeric.ok_08_138_b4 Numeric.ok_08_138_b3 Numeric.ok_08_138_b2
private theorem mean08_139 : tested data08 dataPacked08 false 139 = true :=
  numericM139 Numeric.ok_08_139_a4 Numeric.ok_08_139_a3 Numeric.ok_08_139_a2 Numeric.ok_08_139_b4 Numeric.ok_08_139_b3 Numeric.ok_08_139_b2
private theorem mean08_140 : tested data08 dataPacked08 false 140 = true :=
  numericM140 Numeric.ok_08_140_a4 Numeric.ok_08_140_a3 Numeric.ok_08_140_a2 Numeric.ok_08_140_b4 Numeric.ok_08_140_b3 Numeric.ok_08_140_b2

theorem spanM08V136 : Segment data08 dataPacked08 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean08_136)
  (single mean08_137))
  (join 138 1 2
  (single mean08_138)
  (join 139 1 1
  (single mean08_139)
  (single mean08_140))))


end Reservations.Exterior.CertKernel.Mixed
