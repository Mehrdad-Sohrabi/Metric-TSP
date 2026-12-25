import Reservations.MixVerify19
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M19V000
import Reservations.NumericMix.M19V008
import Reservations.NumericMix.M19V032
import Reservations.NumericMix.M19V040
import Reservations.NumericMix.M19V048
import Reservations.NumericMix.M19V056
import Reservations.NumericMix.M19V080
import Reservations.NumericMix.M19V088
import Reservations.NumericMix.M19V096
import Reservations.NumericMix.M19V104
import Reservations.NumericMix.M19V112
import Reservations.NumericMix.M19V120
import Reservations.NumericMix.M19V128
import Reservations.NumericMix.M19V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean19_000 : tested data19 dataPacked19 false 0 = true :=
  numericM000 Numeric.ok_19_000_a4 Numeric.ok_19_000_a3 Numeric.ok_19_000_a2 Numeric.ok_19_000_a1
private theorem mean19_001 : tested data19 dataPacked19 false 1 = true :=
  numericM001 Numeric.ok_19_001_a4 Numeric.ok_19_001_a3 Numeric.ok_19_001_a2 Numeric.ok_19_001_a1
private theorem mean19_002 : tested data19 dataPacked19 false 2 = true :=
  numericM002 Numeric.ok_19_002_a4 Numeric.ok_19_002_a3 Numeric.ok_19_002_a2 Numeric.ok_19_002_a1
private theorem mean19_003 : tested data19 dataPacked19 false 3 = true :=
  numericM003 Numeric.ok_19_003_a4 Numeric.ok_19_003_a3 Numeric.ok_19_003_a2 Numeric.ok_19_003_a1
private theorem mean19_004 : tested data19 dataPacked19 false 4 = true :=
  numericM004 Numeric.ok_19_004_a4 Numeric.ok_19_004_a3 Numeric.ok_19_004_a2 Numeric.ok_19_004_a1
private theorem mean19_005 : tested data19 dataPacked19 false 5 = true :=
  numericM005 Numeric.ok_19_005_a4 Numeric.ok_19_005_a3 Numeric.ok_19_005_a2 Numeric.ok_19_005_a1
private theorem mean19_006 : tested data19 dataPacked19 false 6 = true :=
  numericM006 Numeric.ok_19_006_a4 Numeric.ok_19_006_a3 Numeric.ok_19_006_a2 Numeric.ok_19_006_a1
private theorem mean19_007 : tested data19 dataPacked19 false 7 = true :=
  numericM007 Numeric.ok_19_007_a4 Numeric.ok_19_007_a3 Numeric.ok_19_007_a2 Numeric.ok_19_007_a1

theorem spanM19V000 : Segment data19 dataPacked19 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean19_000)
  (single mean19_001))
  (join 2 1 1
  (single mean19_002)
  (single mean19_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean19_004)
  (single mean19_005))
  (join 6 1 1
  (single mean19_006)
  (single mean19_007))))

private theorem mean19_008 : tested data19 dataPacked19 false 8 = true :=
  numericM008 Numeric.ok_19_008_a4 Numeric.ok_19_008_a3 Numeric.ok_19_008_a2 Numeric.ok_19_008_a1
private theorem mean19_009 : tested data19 dataPacked19 false 9 = true :=
  numericM009 Numeric.ok_19_009_a4 Numeric.ok_19_009_a3 Numeric.ok_19_009_a2 Numeric.ok_19_009_a1
private theorem mean19_010 : tested data19 dataPacked19 false 10 = true :=
  numericM010 Numeric.ok_19_010_a4 Numeric.ok_19_010_a3 Numeric.ok_19_010_a2 Numeric.ok_19_010_a1
private theorem mean19_011 : tested data19 dataPacked19 false 11 = true :=
  numericM011 Numeric.ok_19_011_a4 Numeric.ok_19_011_a3 Numeric.ok_19_011_a2 Numeric.ok_19_011_a1
private theorem mean19_012 : tested data19 dataPacked19 false 12 = true :=
  numericM012 Numeric.ok_19_012_a4 Numeric.ok_19_012_a3 Numeric.ok_19_012_a2 Numeric.ok_19_012_a1
private theorem mean19_013 : tested data19 dataPacked19 false 13 = true :=
  numericM013 Numeric.ok_19_013_a4 Numeric.ok_19_013_a3 Numeric.ok_19_013_a2 Numeric.ok_19_013_a1
private theorem mean19_014 : tested data19 dataPacked19 false 14 = true :=
  numericM014 Numeric.ok_19_014_a4 Numeric.ok_19_014_a3 Numeric.ok_19_014_a2 Numeric.ok_19_014_a1
private theorem mean19_015 : tested data19 dataPacked19 false 15 = true :=
  numericM015 Numeric.ok_19_015_a4 Numeric.ok_19_015_a3 Numeric.ok_19_015_a2 Numeric.ok_19_015_a1

theorem spanM19V008 : Segment data19 dataPacked19 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean19_008)
  (single mean19_009))
  (join 10 1 1
  (single mean19_010)
  (single mean19_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean19_012)
  (single mean19_013))
  (join 14 1 1
  (single mean19_014)
  (single mean19_015))))

private theorem mean19_032 : tested data19 dataPacked19 false 32 = true :=
  numericM032 Numeric.ok_19_032_a4 Numeric.ok_19_032_a3 Numeric.ok_19_032_a2 Numeric.ok_19_032_a1
private theorem mean19_033 : tested data19 dataPacked19 false 33 = true :=
  numericM033 Numeric.ok_19_033_a4 Numeric.ok_19_033_a3 Numeric.ok_19_033_a2 Numeric.ok_19_033_a1
private theorem mean19_034 : tested data19 dataPacked19 false 34 = true :=
  numericM034 Numeric.ok_19_034_a4 Numeric.ok_19_034_a3 Numeric.ok_19_034_a2 Numeric.ok_19_034_a1
private theorem mean19_035 : tested data19 dataPacked19 false 35 = true :=
  numericM035 Numeric.ok_19_035_a4 Numeric.ok_19_035_a3 Numeric.ok_19_035_a2 Numeric.ok_19_035_a1
private theorem mean19_036 : tested data19 dataPacked19 false 36 = true :=
  numericM036 Numeric.ok_19_036_a4 Numeric.ok_19_036_a3 Numeric.ok_19_036_a2 Numeric.ok_19_036_a1
private theorem mean19_037 : tested data19 dataPacked19 false 37 = true :=
  numericM037 Numeric.ok_19_037_a4 Numeric.ok_19_037_a3 Numeric.ok_19_037_a2 Numeric.ok_19_037_a1
private theorem mean19_038 : tested data19 dataPacked19 false 38 = true :=
  numericM038 Numeric.ok_19_038_a4 Numeric.ok_19_038_a3 Numeric.ok_19_038_a2 Numeric.ok_19_038_a1
private theorem mean19_039 : tested data19 dataPacked19 false 39 = true :=
  numericM039 Numeric.ok_19_039_a4 Numeric.ok_19_039_a3 Numeric.ok_19_039_a2 Numeric.ok_19_039_a1

theorem spanM19V032 : Segment data19 dataPacked19 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean19_032)
  (single mean19_033))
  (join 34 1 1
  (single mean19_034)
  (single mean19_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean19_036)
  (single mean19_037))
  (join 38 1 1
  (single mean19_038)
  (single mean19_039))))

private theorem mean19_040 : tested data19 dataPacked19 false 40 = true :=
  numericM040 Numeric.ok_19_040_a4 Numeric.ok_19_040_a3 Numeric.ok_19_040_a2 Numeric.ok_19_040_a1
private theorem mean19_041 : tested data19 dataPacked19 false 41 = true :=
  numericM041 Numeric.ok_19_041_a4 Numeric.ok_19_041_a3 Numeric.ok_19_041_a2 Numeric.ok_19_041_a1
private theorem mean19_042 : tested data19 dataPacked19 false 42 = true :=
  numericM042 Numeric.ok_19_042_a4 Numeric.ok_19_042_a3 Numeric.ok_19_042_a2 Numeric.ok_19_042_a1
private theorem mean19_043 : tested data19 dataPacked19 false 43 = true :=
  numericM043 Numeric.ok_19_043_a4 Numeric.ok_19_043_a3 Numeric.ok_19_043_a2 Numeric.ok_19_043_a1
private theorem mean19_044 : tested data19 dataPacked19 false 44 = true :=
  numericM044 Numeric.ok_19_044_a4 Numeric.ok_19_044_a3 Numeric.ok_19_044_a2 Numeric.ok_19_044_a1
private theorem mean19_045 : tested data19 dataPacked19 false 45 = true :=
  numericM045 Numeric.ok_19_045_a4 Numeric.ok_19_045_a3 Numeric.ok_19_045_a2 Numeric.ok_19_045_a1
private theorem mean19_046 : tested data19 dataPacked19 false 46 = true :=
  numericM046 Numeric.ok_19_046_a4 Numeric.ok_19_046_a3 Numeric.ok_19_046_a2 Numeric.ok_19_046_a1
private theorem mean19_047 : tested data19 dataPacked19 false 47 = true :=
  numericM047 Numeric.ok_19_047_a4 Numeric.ok_19_047_a3 Numeric.ok_19_047_a2 Numeric.ok_19_047_a1

theorem spanM19V040 : Segment data19 dataPacked19 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean19_040)
  (single mean19_041))
  (join 42 1 1
  (single mean19_042)
  (single mean19_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean19_044)
  (single mean19_045))
  (join 46 1 1
  (single mean19_046)
  (single mean19_047))))

private theorem mean19_048 : tested data19 dataPacked19 false 48 = true :=
  numericM048 Numeric.ok_19_048_a4 Numeric.ok_19_048_a3 Numeric.ok_19_048_a2 Numeric.ok_19_048_a1
private theorem mean19_049 : tested data19 dataPacked19 false 49 = true :=
  numericM049 Numeric.ok_19_049_a4 Numeric.ok_19_049_a3 Numeric.ok_19_049_a2 Numeric.ok_19_049_a1
private theorem mean19_050 : tested data19 dataPacked19 false 50 = true :=
  numericM050 Numeric.ok_19_050_a4 Numeric.ok_19_050_a3 Numeric.ok_19_050_a2 Numeric.ok_19_050_a1
private theorem mean19_051 : tested data19 dataPacked19 false 51 = true :=
  numericM051 Numeric.ok_19_051_a4 Numeric.ok_19_051_a3 Numeric.ok_19_051_a2 Numeric.ok_19_051_a1
private theorem mean19_052 : tested data19 dataPacked19 false 52 = true :=
  numericM052 Numeric.ok_19_052_a4 Numeric.ok_19_052_a3 Numeric.ok_19_052_a2 Numeric.ok_19_052_a1
private theorem mean19_053 : tested data19 dataPacked19 false 53 = true :=
  numericM053 Numeric.ok_19_053_a4 Numeric.ok_19_053_a3 Numeric.ok_19_053_a2 Numeric.ok_19_053_a1
private theorem mean19_054 : tested data19 dataPacked19 false 54 = true :=
  numericM054 Numeric.ok_19_054_a4 Numeric.ok_19_054_a3 Numeric.ok_19_054_a2 Numeric.ok_19_054_a1
private theorem mean19_055 : tested data19 dataPacked19 false 55 = true :=
  numericM055 Numeric.ok_19_055_a4 Numeric.ok_19_055_a3 Numeric.ok_19_055_a2 Numeric.ok_19_055_a1

theorem spanM19V048 : Segment data19 dataPacked19 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean19_048)
  (single mean19_049))
  (join 50 1 1
  (single mean19_050)
  (single mean19_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean19_052)
  (single mean19_053))
  (join 54 1 1
  (single mean19_054)
  (single mean19_055))))

private theorem mean19_056 : tested data19 dataPacked19 false 56 = true :=
  numericM056 Numeric.ok_19_056_a4 Numeric.ok_19_056_a3 Numeric.ok_19_056_a2 Numeric.ok_19_056_a1
private theorem mean19_057 : tested data19 dataPacked19 false 57 = true :=
  numericM057 Numeric.ok_19_057_a4 Numeric.ok_19_057_a3 Numeric.ok_19_057_a2 Numeric.ok_19_057_a1
private theorem mean19_058 : tested data19 dataPacked19 false 58 = true :=
  numericM058 Numeric.ok_19_058_a4 Numeric.ok_19_058_a3 Numeric.ok_19_058_a2 Numeric.ok_19_058_a1
private theorem mean19_059 : tested data19 dataPacked19 false 59 = true :=
  numericM059 Numeric.ok_19_059_a4 Numeric.ok_19_059_a3 Numeric.ok_19_059_a2 Numeric.ok_19_059_a1
private theorem mean19_060 : tested data19 dataPacked19 false 60 = true :=
  numericM060 Numeric.ok_19_060_a4 Numeric.ok_19_060_a3 Numeric.ok_19_060_a2 Numeric.ok_19_060_a1
private theorem mean19_061 : tested data19 dataPacked19 false 61 = true :=
  numericM061 Numeric.ok_19_061_a4 Numeric.ok_19_061_a3 Numeric.ok_19_061_a2 Numeric.ok_19_061_a1
private theorem mean19_062 : tested data19 dataPacked19 false 62 = true :=
  numericM062 Numeric.ok_19_062_a4 Numeric.ok_19_062_a3 Numeric.ok_19_062_a2 Numeric.ok_19_062_a1
private theorem mean19_063 : tested data19 dataPacked19 false 63 = true :=
  numericM063 Numeric.ok_19_063_a4 Numeric.ok_19_063_a3 Numeric.ok_19_063_a2 Numeric.ok_19_063_a1

theorem spanM19V056 : Segment data19 dataPacked19 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean19_056)
  (single mean19_057))
  (join 58 1 1
  (single mean19_058)
  (single mean19_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean19_060)
  (single mean19_061))
  (join 62 1 1
  (single mean19_062)
  (single mean19_063))))

private theorem mean19_080 : tested data19 dataPacked19 false 80 = true :=
  numericM080 Numeric.ok_19_080_a4 Numeric.ok_19_080_a3 Numeric.ok_19_080_a2 Numeric.ok_19_080_a1
private theorem mean19_081 : tested data19 dataPacked19 false 81 = true :=
  numericM081 Numeric.ok_19_081_a4 Numeric.ok_19_081_a3 Numeric.ok_19_081_a2 Numeric.ok_19_081_a1
private theorem mean19_082 : tested data19 dataPacked19 false 82 = true :=
  numericM082 Numeric.ok_19_082_a4 Numeric.ok_19_082_a3 Numeric.ok_19_082_a2 Numeric.ok_19_082_a1
private theorem mean19_083 : tested data19 dataPacked19 false 83 = true :=
  numericM083 Numeric.ok_19_083_a4 Numeric.ok_19_083_a3 Numeric.ok_19_083_a2 Numeric.ok_19_083_a1
private theorem mean19_084 : tested data19 dataPacked19 false 84 = true :=
  numericM084 Numeric.ok_19_084_a4 Numeric.ok_19_084_a3 Numeric.ok_19_084_a2 Numeric.ok_19_084_a1
private theorem mean19_085 : tested data19 dataPacked19 false 85 = true :=
  numericM085 Numeric.ok_19_085_a4 Numeric.ok_19_085_a3 Numeric.ok_19_085_a2 Numeric.ok_19_085_a1
private theorem mean19_086 : tested data19 dataPacked19 false 86 = true :=
  numericM086 Numeric.ok_19_086_a4 Numeric.ok_19_086_a3 Numeric.ok_19_086_a2 Numeric.ok_19_086_a1
private theorem mean19_087 : tested data19 dataPacked19 false 87 = true :=
  numericM087 Numeric.ok_19_087_a4 Numeric.ok_19_087_a3 Numeric.ok_19_087_a2 Numeric.ok_19_087_a1

theorem spanM19V080 : Segment data19 dataPacked19 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean19_080)
  (single mean19_081))
  (join 82 1 1
  (single mean19_082)
  (single mean19_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean19_084)
  (single mean19_085))
  (join 86 1 1
  (single mean19_086)
  (single mean19_087))))

private theorem mean19_088 : tested data19 dataPacked19 true 88 = true :=
  numericS088 Numeric.ok_19_088_a4 Numeric.ok_19_088_a5 Numeric.ok_19_088_a3 Numeric.ok_19_088_a2 Numeric.ok_19_088_a1
private theorem mean19_089 : tested data19 dataPacked19 true 89 = true :=
  numericS089 Numeric.ok_19_089_a4 Numeric.ok_19_089_a5 Numeric.ok_19_089_a3 Numeric.ok_19_089_a2 Numeric.ok_19_089_a1
private theorem mean19_090 : tested data19 dataPacked19 true 90 = true :=
  numericS090 Numeric.ok_19_090_a4 Numeric.ok_19_090_a5 Numeric.ok_19_090_a3 Numeric.ok_19_090_a2 Numeric.ok_19_090_a1
private theorem mean19_091 : tested data19 dataPacked19 true 91 = true :=
  numericS091 Numeric.ok_19_091_a4 Numeric.ok_19_091_a5 Numeric.ok_19_091_a3 Numeric.ok_19_091_a2 Numeric.ok_19_091_a1
private theorem mean19_092 : tested data19 dataPacked19 true 92 = true :=
  numericS092 Numeric.ok_19_092_a4 Numeric.ok_19_092_a5 Numeric.ok_19_092_a3 Numeric.ok_19_092_a2 Numeric.ok_19_092_a1
private theorem mean19_093 : tested data19 dataPacked19 true 93 = true :=
  numericS093 Numeric.ok_19_093_a4 Numeric.ok_19_093_a5 Numeric.ok_19_093_a3 Numeric.ok_19_093_a2 Numeric.ok_19_093_a1
private theorem mean19_094 : tested data19 dataPacked19 true 94 = true :=
  numericS094 Numeric.ok_19_094_a4 Numeric.ok_19_094_a5 Numeric.ok_19_094_a3 Numeric.ok_19_094_a2 Numeric.ok_19_094_a1
private theorem mean19_095 : tested data19 dataPacked19 true 95 = true :=
  numericS095 Numeric.ok_19_095_a4 Numeric.ok_19_095_a5 Numeric.ok_19_095_a3 Numeric.ok_19_095_a2 Numeric.ok_19_095_a1

theorem spanM19V088 : Segment data19 dataPacked19 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean19_088)
  (single mean19_089))
  (join 90 1 1
  (single mean19_090)
  (single mean19_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean19_092)
  (single mean19_093))
  (join 94 1 1
  (single mean19_094)
  (single mean19_095))))

private theorem mean19_096 : tested data19 dataPacked19 true 96 = true :=
  numericS096 Numeric.ok_19_096_a4 Numeric.ok_19_096_a5 Numeric.ok_19_096_a3 Numeric.ok_19_096_a2 Numeric.ok_19_096_a1
private theorem mean19_097 : tested data19 dataPacked19 true 97 = true :=
  numericS097 Numeric.ok_19_097_a4 Numeric.ok_19_097_a5 Numeric.ok_19_097_a3 Numeric.ok_19_097_a2 Numeric.ok_19_097_a1
private theorem mean19_098 : tested data19 dataPacked19 true 98 = true :=
  numericS098 Numeric.ok_19_098_a4 Numeric.ok_19_098_a5 Numeric.ok_19_098_a3 Numeric.ok_19_098_a2 Numeric.ok_19_098_a1
private theorem mean19_099 : tested data19 dataPacked19 true 99 = true :=
  numericS099 Numeric.ok_19_099_a4 Numeric.ok_19_099_a5 Numeric.ok_19_099_a3 Numeric.ok_19_099_a2 Numeric.ok_19_099_a1
private theorem mean19_100 : tested data19 dataPacked19 true 100 = true :=
  numericS100 Numeric.ok_19_100_a4 Numeric.ok_19_100_a5 Numeric.ok_19_100_a3 Numeric.ok_19_100_a2 Numeric.ok_19_100_b4 Numeric.ok_19_100_b3 Numeric.ok_19_100_b2
private theorem mean19_101 : tested data19 dataPacked19 true 101 = true :=
  numericS101 Numeric.ok_19_101_a4 Numeric.ok_19_101_a5 Numeric.ok_19_101_a3 Numeric.ok_19_101_a2 Numeric.ok_19_101_b4 Numeric.ok_19_101_b5 Numeric.ok_19_101_b3 Numeric.ok_19_101_b2
private theorem mean19_102 : tested data19 dataPacked19 true 102 = true :=
  numericS102 Numeric.ok_19_102_a4 Numeric.ok_19_102_a5 Numeric.ok_19_102_a3 Numeric.ok_19_102_a2 Numeric.ok_19_102_b4 Numeric.ok_19_102_b5 Numeric.ok_19_102_b3 Numeric.ok_19_102_b2
private theorem mean19_103 : tested data19 dataPacked19 true 103 = true :=
  numericS103 Numeric.ok_19_103_a4 Numeric.ok_19_103_a5 Numeric.ok_19_103_a3 Numeric.ok_19_103_a2 Numeric.ok_19_103_b4 Numeric.ok_19_103_b5 Numeric.ok_19_103_b3 Numeric.ok_19_103_b2

theorem spanM19V096 : Segment data19 dataPacked19 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean19_096)
  (single mean19_097))
  (join 98 1 1
  (single mean19_098)
  (single mean19_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean19_100)
  (single mean19_101))
  (join 102 1 1
  (single mean19_102)
  (single mean19_103))))

private theorem mean19_104 : tested data19 dataPacked19 true 104 = true :=
  numericS104 Numeric.ok_19_104_a4 Numeric.ok_19_104_a5 Numeric.ok_19_104_a3 Numeric.ok_19_104_a2 Numeric.ok_19_104_b4 Numeric.ok_19_104_b5 Numeric.ok_19_104_b3 Numeric.ok_19_104_b2
private theorem mean19_105 : tested data19 dataPacked19 true 105 = true :=
  numericS105 Numeric.ok_19_105_a4 Numeric.ok_19_105_a5 Numeric.ok_19_105_a3 Numeric.ok_19_105_a2 Numeric.ok_19_105_b4 Numeric.ok_19_105_b5 Numeric.ok_19_105_b3 Numeric.ok_19_105_b2
private theorem mean19_106 : tested data19 dataPacked19 true 106 = true :=
  numericS106 Numeric.ok_19_106_a4 Numeric.ok_19_106_a5 Numeric.ok_19_106_a3 Numeric.ok_19_106_a2 Numeric.ok_19_106_b4 Numeric.ok_19_106_b5 Numeric.ok_19_106_b3 Numeric.ok_19_106_b2
private theorem mean19_107 : tested data19 dataPacked19 true 107 = true :=
  numericS107 Numeric.ok_19_107_a4 Numeric.ok_19_107_a5 Numeric.ok_19_107_a3 Numeric.ok_19_107_a2 Numeric.ok_19_107_b4 Numeric.ok_19_107_b5 Numeric.ok_19_107_b3 Numeric.ok_19_107_b2
private theorem mean19_108 : tested data19 dataPacked19 true 108 = true :=
  numericS108 Numeric.ok_19_108_a4 Numeric.ok_19_108_a5 Numeric.ok_19_108_a3 Numeric.ok_19_108_a2 Numeric.ok_19_108_b4 Numeric.ok_19_108_b5 Numeric.ok_19_108_b3 Numeric.ok_19_108_b2
private theorem mean19_109 : tested data19 dataPacked19 true 109 = true :=
  numericS109 Numeric.ok_19_109_a4 Numeric.ok_19_109_a5 Numeric.ok_19_109_a3 Numeric.ok_19_109_a2 Numeric.ok_19_109_b4 Numeric.ok_19_109_b5 Numeric.ok_19_109_b3 Numeric.ok_19_109_b2
private theorem mean19_110 : tested data19 dataPacked19 true 110 = true :=
  numericS110 Numeric.ok_19_110_a4 Numeric.ok_19_110_a5 Numeric.ok_19_110_a3 Numeric.ok_19_110_a2 Numeric.ok_19_110_b4 Numeric.ok_19_110_b5 Numeric.ok_19_110_b3 Numeric.ok_19_110_b2
private theorem mean19_111 : tested data19 dataPacked19 true 111 = true :=
  numericS111 Numeric.ok_19_111_a4 Numeric.ok_19_111_a5 Numeric.ok_19_111_a3 Numeric.ok_19_111_a2 Numeric.ok_19_111_b4 Numeric.ok_19_111_b5 Numeric.ok_19_111_b3 Numeric.ok_19_111_b2

theorem spanM19V104 : Segment data19 dataPacked19 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean19_104)
  (single mean19_105))
  (join 106 1 1
  (single mean19_106)
  (single mean19_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean19_108)
  (single mean19_109))
  (join 110 1 1
  (single mean19_110)
  (single mean19_111))))

private theorem mean19_112 : tested data19 dataPacked19 false 112 = true :=
  numericM112 Numeric.ok_19_112_a4 Numeric.ok_19_112_a3 Numeric.ok_19_112_a2 Numeric.ok_19_112_b4 Numeric.ok_19_112_b3 Numeric.ok_19_112_b2
private theorem mean19_113 : tested data19 dataPacked19 false 113 = true :=
  numericM113 Numeric.ok_19_113_a4 Numeric.ok_19_113_a3 Numeric.ok_19_113_a2 Numeric.ok_19_113_b4 Numeric.ok_19_113_b3 Numeric.ok_19_113_b2
private theorem mean19_114 : tested data19 dataPacked19 false 114 = true :=
  numericM114 Numeric.ok_19_114_a4 Numeric.ok_19_114_a3 Numeric.ok_19_114_a2 Numeric.ok_19_114_b4 Numeric.ok_19_114_b3 Numeric.ok_19_114_b2
private theorem mean19_115 : tested data19 dataPacked19 false 115 = true :=
  numericM115 Numeric.ok_19_115_a4 Numeric.ok_19_115_a3 Numeric.ok_19_115_a2 Numeric.ok_19_115_b4 Numeric.ok_19_115_b3 Numeric.ok_19_115_b2
private theorem mean19_116 : tested data19 dataPacked19 false 116 = true :=
  numericM116 Numeric.ok_19_116_a4 Numeric.ok_19_116_a3 Numeric.ok_19_116_a2 Numeric.ok_19_116_b4 Numeric.ok_19_116_b3 Numeric.ok_19_116_b2
private theorem mean19_117 : tested data19 dataPacked19 false 117 = true :=
  numericM117 Numeric.ok_19_117_a4 Numeric.ok_19_117_a3 Numeric.ok_19_117_a2 Numeric.ok_19_117_b4 Numeric.ok_19_117_b3 Numeric.ok_19_117_b2
private theorem mean19_118 : tested data19 dataPacked19 false 118 = true :=
  numericM118 Numeric.ok_19_118_a4 Numeric.ok_19_118_a3 Numeric.ok_19_118_a2 Numeric.ok_19_118_b4 Numeric.ok_19_118_b3 Numeric.ok_19_118_b2
private theorem mean19_119 : tested data19 dataPacked19 false 119 = true :=
  numericM119 Numeric.ok_19_119_a4 Numeric.ok_19_119_a3 Numeric.ok_19_119_a2 Numeric.ok_19_119_b4 Numeric.ok_19_119_b3 Numeric.ok_19_119_b2

theorem spanM19V112 : Segment data19 dataPacked19 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean19_112)
  (single mean19_113))
  (join 114 1 1
  (single mean19_114)
  (single mean19_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean19_116)
  (single mean19_117))
  (join 118 1 1
  (single mean19_118)
  (single mean19_119))))

private theorem mean19_120 : tested data19 dataPacked19 true 120 = true :=
  numericS120 Numeric.ok_19_120_a4 Numeric.ok_19_120_a5 Numeric.ok_19_120_a3 Numeric.ok_19_120_a2 Numeric.ok_19_120_b4 Numeric.ok_19_120_b5 Numeric.ok_19_120_b3 Numeric.ok_19_120_b2
private theorem mean19_121 : tested data19 dataPacked19 true 121 = true :=
  numericS121 Numeric.ok_19_121_a4 Numeric.ok_19_121_a5 Numeric.ok_19_121_a3 Numeric.ok_19_121_a2 Numeric.ok_19_121_b4 Numeric.ok_19_121_b5 Numeric.ok_19_121_b3 Numeric.ok_19_121_b2
private theorem mean19_122 : tested data19 dataPacked19 true 122 = true :=
  numericS122 Numeric.ok_19_122_a4 Numeric.ok_19_122_a5 Numeric.ok_19_122_a3 Numeric.ok_19_122_a2 Numeric.ok_19_122_b4 Numeric.ok_19_122_b5 Numeric.ok_19_122_b3 Numeric.ok_19_122_b2
private theorem mean19_123 : tested data19 dataPacked19 true 123 = true :=
  numericS123 Numeric.ok_19_123_a4 Numeric.ok_19_123_a5 Numeric.ok_19_123_a3 Numeric.ok_19_123_a2 Numeric.ok_19_123_b4 Numeric.ok_19_123_b5 Numeric.ok_19_123_b3 Numeric.ok_19_123_b2
private theorem mean19_124 : tested data19 dataPacked19 true 124 = true :=
  numericS124 Numeric.ok_19_124_a4 Numeric.ok_19_124_a5 Numeric.ok_19_124_a3 Numeric.ok_19_124_a2 Numeric.ok_19_124_b4 Numeric.ok_19_124_b5 Numeric.ok_19_124_b3 Numeric.ok_19_124_b2
private theorem mean19_125 : tested data19 dataPacked19 true 125 = true :=
  numericS125 Numeric.ok_19_125_a4 Numeric.ok_19_125_a5 Numeric.ok_19_125_a3 Numeric.ok_19_125_a2 Numeric.ok_19_125_b4 Numeric.ok_19_125_b5 Numeric.ok_19_125_b3 Numeric.ok_19_125_b2
private theorem mean19_126 : tested data19 dataPacked19 true 126 = true :=
  numericS126 Numeric.ok_19_126_a4 Numeric.ok_19_126_a5 Numeric.ok_19_126_a3 Numeric.ok_19_126_a2 Numeric.ok_19_126_b4 Numeric.ok_19_126_b5 Numeric.ok_19_126_b3 Numeric.ok_19_126_b2
private theorem mean19_127 : tested data19 dataPacked19 true 127 = true :=
  numericS127 Numeric.ok_19_127_a4 Numeric.ok_19_127_a5 Numeric.ok_19_127_a3 Numeric.ok_19_127_a2 Numeric.ok_19_127_b4 Numeric.ok_19_127_b5 Numeric.ok_19_127_b3 Numeric.ok_19_127_b2

theorem spanM19V120 : Segment data19 dataPacked19 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean19_120)
  (single mean19_121))
  (join 122 1 1
  (single mean19_122)
  (single mean19_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean19_124)
  (single mean19_125))
  (join 126 1 1
  (single mean19_126)
  (single mean19_127))))

private theorem mean19_128 : tested data19 dataPacked19 true 128 = true :=
  numericS128 Numeric.ok_19_128_a4 Numeric.ok_19_128_a5 Numeric.ok_19_128_a3 Numeric.ok_19_128_a2 Numeric.ok_19_128_b4 Numeric.ok_19_128_b5 Numeric.ok_19_128_b3 Numeric.ok_19_128_b2
private theorem mean19_129 : tested data19 dataPacked19 true 129 = true :=
  numericS129 Numeric.ok_19_129_a4 Numeric.ok_19_129_a5 Numeric.ok_19_129_a3 Numeric.ok_19_129_a2 Numeric.ok_19_129_b4 Numeric.ok_19_129_b5 Numeric.ok_19_129_b3 Numeric.ok_19_129_b2
private theorem mean19_130 : tested data19 dataPacked19 true 130 = true :=
  numericS130 Numeric.ok_19_130_a4 Numeric.ok_19_130_a5 Numeric.ok_19_130_a3 Numeric.ok_19_130_a2 Numeric.ok_19_130_b4 Numeric.ok_19_130_b5 Numeric.ok_19_130_b3 Numeric.ok_19_130_b2
private theorem mean19_131 : tested data19 dataPacked19 true 131 = true :=
  numericS131 Numeric.ok_19_131_a4 Numeric.ok_19_131_a5 Numeric.ok_19_131_a3 Numeric.ok_19_131_a2 Numeric.ok_19_131_b4 Numeric.ok_19_131_b5 Numeric.ok_19_131_b3 Numeric.ok_19_131_b2
private theorem mean19_132 : tested data19 dataPacked19 true 132 = true :=
  numericS132 Numeric.ok_19_132_a4 Numeric.ok_19_132_a5 Numeric.ok_19_132_a3 Numeric.ok_19_132_a2 Numeric.ok_19_132_b4 Numeric.ok_19_132_b5 Numeric.ok_19_132_b3 Numeric.ok_19_132_b2
private theorem mean19_133 : tested data19 dataPacked19 true 133 = true :=
  numericS133 Numeric.ok_19_133_a4 Numeric.ok_19_133_a5 Numeric.ok_19_133_a3 Numeric.ok_19_133_a2 Numeric.ok_19_133_b4 Numeric.ok_19_133_b5 Numeric.ok_19_133_b3 Numeric.ok_19_133_b2
private theorem mean19_134 : tested data19 dataPacked19 true 134 = true :=
  numericS134 Numeric.ok_19_134_a4 Numeric.ok_19_134_a5 Numeric.ok_19_134_a3 Numeric.ok_19_134_a2 Numeric.ok_19_134_b4 Numeric.ok_19_134_b5 Numeric.ok_19_134_b3 Numeric.ok_19_134_b2
private theorem mean19_135 : tested data19 dataPacked19 true 135 = true :=
  numericS135 Numeric.ok_19_135_a4 Numeric.ok_19_135_a5 Numeric.ok_19_135_a3 Numeric.ok_19_135_a2 Numeric.ok_19_135_b4 Numeric.ok_19_135_b5 Numeric.ok_19_135_b3 Numeric.ok_19_135_b2

theorem spanM19V128 : Segment data19 dataPacked19 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean19_128)
  (single mean19_129))
  (join 130 1 1
  (single mean19_130)
  (single mean19_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean19_132)
  (single mean19_133))
  (join 134 1 1
  (single mean19_134)
  (single mean19_135))))

private theorem mean19_136 : tested data19 dataPacked19 true 136 = true :=
  numericS136 Numeric.ok_19_136_a4 Numeric.ok_19_136_a5 Numeric.ok_19_136_a3 Numeric.ok_19_136_a2 Numeric.ok_19_136_b4 Numeric.ok_19_136_b5 Numeric.ok_19_136_b3 Numeric.ok_19_136_b2
private theorem mean19_137 : tested data19 dataPacked19 true 137 = true :=
  numericS137 Numeric.ok_19_137_a4 Numeric.ok_19_137_a5 Numeric.ok_19_137_a3 Numeric.ok_19_137_a2 Numeric.ok_19_137_b4 Numeric.ok_19_137_b5 Numeric.ok_19_137_b3 Numeric.ok_19_137_b2
private theorem mean19_138 : tested data19 dataPacked19 true 138 = true :=
  numericS138 Numeric.ok_19_138_a4 Numeric.ok_19_138_a5 Numeric.ok_19_138_a3 Numeric.ok_19_138_a2 Numeric.ok_19_138_b4 Numeric.ok_19_138_b5 Numeric.ok_19_138_b3 Numeric.ok_19_138_b2
private theorem mean19_139 : tested data19 dataPacked19 true 139 = true :=
  numericS139 Numeric.ok_19_139_a4 Numeric.ok_19_139_a5 Numeric.ok_19_139_a3 Numeric.ok_19_139_a2 Numeric.ok_19_139_b4 Numeric.ok_19_139_b5 Numeric.ok_19_139_b3 Numeric.ok_19_139_b2
private theorem mean19_140 : tested data19 dataPacked19 true 140 = true :=
  numericS140 Numeric.ok_19_140_a4 Numeric.ok_19_140_a5 Numeric.ok_19_140_a3 Numeric.ok_19_140_a2 Numeric.ok_19_140_b4 Numeric.ok_19_140_b5 Numeric.ok_19_140_b3 Numeric.ok_19_140_b2

theorem spanM19V136 : Segment data19 dataPacked19 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean19_136)
  (single mean19_137))
  (join 138 1 2
  (single mean19_138)
  (join 139 1 1
  (single mean19_139)
  (single mean19_140))))


end Reservations.Exterior.CertKernel.Mixed
