import Reservations.MixVerify18
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS000
import Reservations.TestS080
import Reservations.NumericMix.M18V032
import Reservations.NumericMix.M18V040
import Reservations.NumericMix.M18V048
import Reservations.NumericMix.M18V056
import Reservations.NumericMix.M18V064
import Reservations.NumericMix.M18V072
import Reservations.NumericMix.M18V080
import Reservations.NumericMix.M18V088
import Reservations.NumericMix.M18V096
import Reservations.NumericMix.M18V104
import Reservations.NumericMix.M18V112
import Reservations.NumericMix.M18V120
import Reservations.NumericMix.M18V128
import Reservations.NumericMix.M18V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean18_032 : tested data18 dataPacked18 false 32 = true :=
  numericM032 Numeric.ok_18_032_a4 Numeric.ok_18_032_a3 Numeric.ok_18_032_a2 Numeric.ok_18_032_a1
private theorem mean18_033 : tested data18 dataPacked18 false 33 = true :=
  numericM033 Numeric.ok_18_033_a4 Numeric.ok_18_033_a3 Numeric.ok_18_033_a2 Numeric.ok_18_033_a1
private theorem mean18_034 : tested data18 dataPacked18 false 34 = true :=
  numericM034 Numeric.ok_18_034_a4 Numeric.ok_18_034_a3 Numeric.ok_18_034_a2 Numeric.ok_18_034_a1
private theorem mean18_035 : tested data18 dataPacked18 false 35 = true :=
  numericM035 Numeric.ok_18_035_a4 Numeric.ok_18_035_a3 Numeric.ok_18_035_a2 Numeric.ok_18_035_a1
private theorem mean18_036 : tested data18 dataPacked18 false 36 = true :=
  numericM036 Numeric.ok_18_036_a4 Numeric.ok_18_036_a3 Numeric.ok_18_036_a2 Numeric.ok_18_036_a1
private theorem mean18_037 : tested data18 dataPacked18 false 37 = true :=
  numericM037 Numeric.ok_18_037_a4 Numeric.ok_18_037_a3 Numeric.ok_18_037_a2 Numeric.ok_18_037_a1
private theorem mean18_038 : tested data18 dataPacked18 false 38 = true :=
  numericM038 Numeric.ok_18_038_a4 Numeric.ok_18_038_a3 Numeric.ok_18_038_a2 Numeric.ok_18_038_a1
private theorem mean18_039 : tested data18 dataPacked18 false 39 = true :=
  numericM039 Numeric.ok_18_039_a4 Numeric.ok_18_039_a3 Numeric.ok_18_039_a2 Numeric.ok_18_039_a1

theorem spanM18V032 : Segment data18 dataPacked18 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean18_032)
  (single mean18_033))
  (join 34 1 1
  (single mean18_034)
  (single mean18_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean18_036)
  (single mean18_037))
  (join 38 1 1
  (single mean18_038)
  (single mean18_039))))

private theorem mean18_040 : tested data18 dataPacked18 false 40 = true :=
  numericM040 Numeric.ok_18_040_a4 Numeric.ok_18_040_a3 Numeric.ok_18_040_a2 Numeric.ok_18_040_a1
private theorem mean18_041 : tested data18 dataPacked18 false 41 = true :=
  numericM041 Numeric.ok_18_041_a4 Numeric.ok_18_041_a3 Numeric.ok_18_041_a2 Numeric.ok_18_041_a1
private theorem mean18_042 : tested data18 dataPacked18 false 42 = true :=
  numericM042 Numeric.ok_18_042_a4 Numeric.ok_18_042_a3 Numeric.ok_18_042_a2 Numeric.ok_18_042_a1
private theorem mean18_043 : tested data18 dataPacked18 false 43 = true :=
  numericM043 Numeric.ok_18_043_a4 Numeric.ok_18_043_a3 Numeric.ok_18_043_a2 Numeric.ok_18_043_a1
private theorem mean18_044 : tested data18 dataPacked18 false 44 = true :=
  numericM044 Numeric.ok_18_044_a4 Numeric.ok_18_044_a3 Numeric.ok_18_044_a2 Numeric.ok_18_044_a1
private theorem mean18_045 : tested data18 dataPacked18 false 45 = true :=
  numericM045 Numeric.ok_18_045_a4 Numeric.ok_18_045_a3 Numeric.ok_18_045_a2 Numeric.ok_18_045_a1
private theorem mean18_046 : tested data18 dataPacked18 false 46 = true :=
  numericM046 Numeric.ok_18_046_a4 Numeric.ok_18_046_a3 Numeric.ok_18_046_a2 Numeric.ok_18_046_a1
private theorem mean18_047 : tested data18 dataPacked18 false 47 = true :=
  numericM047 Numeric.ok_18_047_a4 Numeric.ok_18_047_a3 Numeric.ok_18_047_a2 Numeric.ok_18_047_a1

theorem spanM18V040 : Segment data18 dataPacked18 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean18_040)
  (single mean18_041))
  (join 42 1 1
  (single mean18_042)
  (single mean18_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean18_044)
  (single mean18_045))
  (join 46 1 1
  (single mean18_046)
  (single mean18_047))))

private theorem mean18_048 : tested data18 dataPacked18 false 48 = true :=
  numericM048 Numeric.ok_18_048_a4 Numeric.ok_18_048_a3 Numeric.ok_18_048_a2 Numeric.ok_18_048_a1
private theorem mean18_049 : tested data18 dataPacked18 false 49 = true :=
  numericM049 Numeric.ok_18_049_a4 Numeric.ok_18_049_a3 Numeric.ok_18_049_a2 Numeric.ok_18_049_a1
private theorem mean18_050 : tested data18 dataPacked18 false 50 = true :=
  numericM050 Numeric.ok_18_050_a4 Numeric.ok_18_050_a3 Numeric.ok_18_050_a2 Numeric.ok_18_050_a1
private theorem mean18_051 : tested data18 dataPacked18 false 51 = true :=
  numericM051 Numeric.ok_18_051_a4 Numeric.ok_18_051_a3 Numeric.ok_18_051_a2 Numeric.ok_18_051_a1
private theorem mean18_052 : tested data18 dataPacked18 false 52 = true :=
  numericM052 Numeric.ok_18_052_a4 Numeric.ok_18_052_a3 Numeric.ok_18_052_a2 Numeric.ok_18_052_a1
private theorem mean18_053 : tested data18 dataPacked18 false 53 = true :=
  numericM053 Numeric.ok_18_053_a4 Numeric.ok_18_053_a3 Numeric.ok_18_053_a2 Numeric.ok_18_053_a1
private theorem mean18_054 : tested data18 dataPacked18 false 54 = true :=
  numericM054 Numeric.ok_18_054_a4 Numeric.ok_18_054_a3 Numeric.ok_18_054_a2 Numeric.ok_18_054_a1
private theorem mean18_055 : tested data18 dataPacked18 false 55 = true :=
  numericM055 Numeric.ok_18_055_a4 Numeric.ok_18_055_a3 Numeric.ok_18_055_a2 Numeric.ok_18_055_a1

theorem spanM18V048 : Segment data18 dataPacked18 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean18_048)
  (single mean18_049))
  (join 50 1 1
  (single mean18_050)
  (single mean18_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean18_052)
  (single mean18_053))
  (join 54 1 1
  (single mean18_054)
  (single mean18_055))))

private theorem mean18_056 : tested data18 dataPacked18 false 56 = true :=
  numericM056 Numeric.ok_18_056_a4 Numeric.ok_18_056_a3 Numeric.ok_18_056_a2 Numeric.ok_18_056_a1
private theorem mean18_057 : tested data18 dataPacked18 false 57 = true :=
  numericM057 Numeric.ok_18_057_a4 Numeric.ok_18_057_a3 Numeric.ok_18_057_a2 Numeric.ok_18_057_a1
private theorem mean18_058 : tested data18 dataPacked18 false 58 = true :=
  numericM058 Numeric.ok_18_058_a4 Numeric.ok_18_058_a3 Numeric.ok_18_058_a2 Numeric.ok_18_058_a1
private theorem mean18_059 : tested data18 dataPacked18 false 59 = true :=
  numericM059 Numeric.ok_18_059_a4 Numeric.ok_18_059_a3 Numeric.ok_18_059_a2 Numeric.ok_18_059_a1
private theorem mean18_060 : tested data18 dataPacked18 false 60 = true :=
  numericM060 Numeric.ok_18_060_a4 Numeric.ok_18_060_a3 Numeric.ok_18_060_a2 Numeric.ok_18_060_a1
private theorem mean18_061 : tested data18 dataPacked18 false 61 = true :=
  numericM061 Numeric.ok_18_061_a4 Numeric.ok_18_061_a3 Numeric.ok_18_061_a2 Numeric.ok_18_061_a1
private theorem mean18_062 : tested data18 dataPacked18 false 62 = true :=
  numericM062 Numeric.ok_18_062_a4 Numeric.ok_18_062_a3 Numeric.ok_18_062_a2 Numeric.ok_18_062_a1
private theorem mean18_063 : tested data18 dataPacked18 false 63 = true :=
  numericM063 Numeric.ok_18_063_a4 Numeric.ok_18_063_a3 Numeric.ok_18_063_a2 Numeric.ok_18_063_a1

theorem spanM18V056 : Segment data18 dataPacked18 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean18_056)
  (single mean18_057))
  (join 58 1 1
  (single mean18_058)
  (single mean18_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean18_060)
  (single mean18_061))
  (join 62 1 1
  (single mean18_062)
  (single mean18_063))))

private theorem mean18_064 : tested data18 dataPacked18 true 64 = true :=
  numericS064 Numeric.ok_18_064_a4 Numeric.ok_18_064_a5 Numeric.ok_18_064_a3 Numeric.ok_18_064_a2 Numeric.ok_18_064_a1
private theorem mean18_065 : tested data18 dataPacked18 true 65 = true :=
  numericS065 Numeric.ok_18_065_a4 Numeric.ok_18_065_a5 Numeric.ok_18_065_a3 Numeric.ok_18_065_a2 Numeric.ok_18_065_a1
private theorem mean18_066 : tested data18 dataPacked18 true 66 = true :=
  numericS066 Numeric.ok_18_066_a4 Numeric.ok_18_066_a5 Numeric.ok_18_066_a3 Numeric.ok_18_066_a2 Numeric.ok_18_066_a1
private theorem mean18_067 : tested data18 dataPacked18 true 67 = true :=
  numericS067 Numeric.ok_18_067_a4 Numeric.ok_18_067_a5 Numeric.ok_18_067_a3 Numeric.ok_18_067_a2 Numeric.ok_18_067_a1
private theorem mean18_068 : tested data18 dataPacked18 true 68 = true :=
  numericS068 Numeric.ok_18_068_a4 Numeric.ok_18_068_a5 Numeric.ok_18_068_a3 Numeric.ok_18_068_a2 Numeric.ok_18_068_a1
private theorem mean18_069 : tested data18 dataPacked18 true 69 = true :=
  numericS069 Numeric.ok_18_069_a4 Numeric.ok_18_069_a5 Numeric.ok_18_069_a3 Numeric.ok_18_069_a2 Numeric.ok_18_069_a1
private theorem mean18_070 : tested data18 dataPacked18 true 70 = true :=
  numericS070 Numeric.ok_18_070_a4 Numeric.ok_18_070_a5 Numeric.ok_18_070_a3 Numeric.ok_18_070_a2 Numeric.ok_18_070_a1
private theorem mean18_071 : tested data18 dataPacked18 true 71 = true :=
  numericS071 Numeric.ok_18_071_a4 Numeric.ok_18_071_a5 Numeric.ok_18_071_a3 Numeric.ok_18_071_a2 Numeric.ok_18_071_a1

theorem spanM18V064 : Segment data18 dataPacked18 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean18_064)
  (single mean18_065))
  (join 66 1 1
  (single mean18_066)
  (single mean18_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean18_068)
  (single mean18_069))
  (join 70 1 1
  (single mean18_070)
  (single mean18_071))))

private theorem mean18_072 : tested data18 dataPacked18 false 72 = true :=
  numericM072 Numeric.ok_18_072_a4 Numeric.ok_18_072_a3 Numeric.ok_18_072_a2 Numeric.ok_18_072_a1
private theorem mean18_073 : tested data18 dataPacked18 false 73 = true :=
  numericM073 Numeric.ok_18_073_a4 Numeric.ok_18_073_a3 Numeric.ok_18_073_a2 Numeric.ok_18_073_a1
private theorem mean18_074 : tested data18 dataPacked18 false 74 = true :=
  numericM074 Numeric.ok_18_074_a4 Numeric.ok_18_074_a3 Numeric.ok_18_074_a2 Numeric.ok_18_074_a1
private theorem mean18_075 : tested data18 dataPacked18 false 75 = true :=
  numericM075 Numeric.ok_18_075_a4 Numeric.ok_18_075_a3 Numeric.ok_18_075_a2 Numeric.ok_18_075_a1
private theorem mean18_076 : tested data18 dataPacked18 false 76 = true :=
  numericM076 Numeric.ok_18_076_a4 Numeric.ok_18_076_a3 Numeric.ok_18_076_a2 Numeric.ok_18_076_a1
private theorem mean18_077 : tested data18 dataPacked18 false 77 = true :=
  numericM077 Numeric.ok_18_077_a4 Numeric.ok_18_077_a3 Numeric.ok_18_077_a2 Numeric.ok_18_077_a1
private theorem mean18_078 : tested data18 dataPacked18 false 78 = true :=
  numericM078 Numeric.ok_18_078_a4 Numeric.ok_18_078_a3 Numeric.ok_18_078_a2 Numeric.ok_18_078_a1
private theorem mean18_079 : tested data18 dataPacked18 false 79 = true :=
  numericM079 Numeric.ok_18_079_a4 Numeric.ok_18_079_a3 Numeric.ok_18_079_a2 Numeric.ok_18_079_a1

theorem spanM18V072 : Segment data18 dataPacked18 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean18_072)
  (single mean18_073))
  (join 74 1 1
  (single mean18_074)
  (single mean18_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean18_076)
  (single mean18_077))
  (join 78 1 1
  (single mean18_078)
  (single mean18_079))))

private theorem mean18_080 : tested data18 dataPacked18 false 80 = true :=
  numericM080 Numeric.ok_18_080_a4 Numeric.ok_18_080_a3 Numeric.ok_18_080_a2 Numeric.ok_18_080_a1
private theorem mean18_081 : tested data18 dataPacked18 false 81 = true :=
  numericM081 Numeric.ok_18_081_a4 Numeric.ok_18_081_a3 Numeric.ok_18_081_a2 Numeric.ok_18_081_a1
private theorem mean18_082 : tested data18 dataPacked18 false 82 = true :=
  numericM082 Numeric.ok_18_082_a4 Numeric.ok_18_082_a3 Numeric.ok_18_082_a2 Numeric.ok_18_082_a1
private theorem mean18_083 : tested data18 dataPacked18 false 83 = true :=
  numericM083 Numeric.ok_18_083_a4 Numeric.ok_18_083_a3 Numeric.ok_18_083_a2 Numeric.ok_18_083_a1
private theorem mean18_084 : tested data18 dataPacked18 false 84 = true :=
  numericM084 Numeric.ok_18_084_a4 Numeric.ok_18_084_a3 Numeric.ok_18_084_a2 Numeric.ok_18_084_a1
private theorem mean18_085 : tested data18 dataPacked18 false 85 = true :=
  numericM085 Numeric.ok_18_085_a4 Numeric.ok_18_085_a3 Numeric.ok_18_085_a2 Numeric.ok_18_085_a1
private theorem mean18_086 : tested data18 dataPacked18 false 86 = true :=
  numericM086 Numeric.ok_18_086_a4 Numeric.ok_18_086_a3 Numeric.ok_18_086_a2 Numeric.ok_18_086_a1
private theorem mean18_087 : tested data18 dataPacked18 false 87 = true :=
  numericM087 Numeric.ok_18_087_a4 Numeric.ok_18_087_a3 Numeric.ok_18_087_a2 Numeric.ok_18_087_a1

theorem spanM18V080 : Segment data18 dataPacked18 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean18_080)
  (single mean18_081))
  (join 82 1 1
  (single mean18_082)
  (single mean18_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean18_084)
  (single mean18_085))
  (join 86 1 1
  (single mean18_086)
  (single mean18_087))))

private theorem mean18_088 : tested data18 dataPacked18 true 88 = true :=
  numericS088 Numeric.ok_18_088_a4 Numeric.ok_18_088_a5 Numeric.ok_18_088_a3 Numeric.ok_18_088_a2 Numeric.ok_18_088_a1
private theorem mean18_089 : tested data18 dataPacked18 true 89 = true :=
  numericS089 Numeric.ok_18_089_a4 Numeric.ok_18_089_a5 Numeric.ok_18_089_a3 Numeric.ok_18_089_a2 Numeric.ok_18_089_a1
private theorem mean18_090 : tested data18 dataPacked18 true 90 = true :=
  numericS090 Numeric.ok_18_090_a4 Numeric.ok_18_090_a5 Numeric.ok_18_090_a3 Numeric.ok_18_090_a2 Numeric.ok_18_090_a1
private theorem mean18_091 : tested data18 dataPacked18 true 91 = true :=
  numericS091 Numeric.ok_18_091_a4 Numeric.ok_18_091_a5 Numeric.ok_18_091_a3 Numeric.ok_18_091_a2 Numeric.ok_18_091_a1
private theorem mean18_092 : tested data18 dataPacked18 true 92 = true :=
  numericS092 Numeric.ok_18_092_a4 Numeric.ok_18_092_a5 Numeric.ok_18_092_a3 Numeric.ok_18_092_a2 Numeric.ok_18_092_a1
private theorem mean18_093 : tested data18 dataPacked18 true 93 = true :=
  numericS093 Numeric.ok_18_093_a4 Numeric.ok_18_093_a5 Numeric.ok_18_093_a3 Numeric.ok_18_093_a2 Numeric.ok_18_093_a1
private theorem mean18_094 : tested data18 dataPacked18 true 94 = true :=
  numericS094 Numeric.ok_18_094_a4 Numeric.ok_18_094_a5 Numeric.ok_18_094_a3 Numeric.ok_18_094_a2 Numeric.ok_18_094_a1
private theorem mean18_095 : tested data18 dataPacked18 true 95 = true :=
  numericS095 Numeric.ok_18_095_a4 Numeric.ok_18_095_a5 Numeric.ok_18_095_a3 Numeric.ok_18_095_a2 Numeric.ok_18_095_a1

theorem spanM18V088 : Segment data18 dataPacked18 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean18_088)
  (single mean18_089))
  (join 90 1 1
  (single mean18_090)
  (single mean18_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean18_092)
  (single mean18_093))
  (join 94 1 1
  (single mean18_094)
  (single mean18_095))))

private theorem mean18_096 : tested data18 dataPacked18 true 96 = true :=
  numericS096 Numeric.ok_18_096_a4 Numeric.ok_18_096_a5 Numeric.ok_18_096_a3 Numeric.ok_18_096_a2 Numeric.ok_18_096_a1
private theorem mean18_097 : tested data18 dataPacked18 true 97 = true :=
  numericS097 Numeric.ok_18_097_a4 Numeric.ok_18_097_a5 Numeric.ok_18_097_a3 Numeric.ok_18_097_a2 Numeric.ok_18_097_a1
private theorem mean18_098 : tested data18 dataPacked18 true 98 = true :=
  numericS098 Numeric.ok_18_098_a4 Numeric.ok_18_098_a5 Numeric.ok_18_098_a3 Numeric.ok_18_098_a2 Numeric.ok_18_098_a1
private theorem mean18_099 : tested data18 dataPacked18 true 99 = true :=
  numericS099 Numeric.ok_18_099_a4 Numeric.ok_18_099_a5 Numeric.ok_18_099_a3 Numeric.ok_18_099_a2 Numeric.ok_18_099_a1
private theorem mean18_100 : tested data18 dataPacked18 true 100 = true :=
  numericS100 Numeric.ok_18_100_a4 Numeric.ok_18_100_a5 Numeric.ok_18_100_a3 Numeric.ok_18_100_a2 Numeric.ok_18_100_b4 Numeric.ok_18_100_b3 Numeric.ok_18_100_b2
private theorem mean18_101 : tested data18 dataPacked18 true 101 = true :=
  numericS101 Numeric.ok_18_101_a4 Numeric.ok_18_101_a5 Numeric.ok_18_101_a3 Numeric.ok_18_101_a2 Numeric.ok_18_101_b4 Numeric.ok_18_101_b5 Numeric.ok_18_101_b3 Numeric.ok_18_101_b2
private theorem mean18_102 : tested data18 dataPacked18 true 102 = true :=
  numericS102 Numeric.ok_18_102_a4 Numeric.ok_18_102_a5 Numeric.ok_18_102_a3 Numeric.ok_18_102_a2 Numeric.ok_18_102_b4 Numeric.ok_18_102_b5 Numeric.ok_18_102_b3 Numeric.ok_18_102_b2
private theorem mean18_103 : tested data18 dataPacked18 true 103 = true :=
  numericS103 Numeric.ok_18_103_a4 Numeric.ok_18_103_a5 Numeric.ok_18_103_a3 Numeric.ok_18_103_a2 Numeric.ok_18_103_b4 Numeric.ok_18_103_b5 Numeric.ok_18_103_b3 Numeric.ok_18_103_b2

theorem spanM18V096 : Segment data18 dataPacked18 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean18_096)
  (single mean18_097))
  (join 98 1 1
  (single mean18_098)
  (single mean18_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean18_100)
  (single mean18_101))
  (join 102 1 1
  (single mean18_102)
  (single mean18_103))))

private theorem mean18_104 : tested data18 dataPacked18 false 104 = true :=
  numericM104 Numeric.ok_18_104_a4 Numeric.ok_18_104_a3 Numeric.ok_18_104_a2 Numeric.ok_18_104_b4 Numeric.ok_18_104_b3 Numeric.ok_18_104_b2
private theorem mean18_105 : tested data18 dataPacked18 false 105 = true :=
  numericM105 Numeric.ok_18_105_a4 Numeric.ok_18_105_a3 Numeric.ok_18_105_a2 Numeric.ok_18_105_b4 Numeric.ok_18_105_b3 Numeric.ok_18_105_b2
private theorem mean18_106 : tested data18 dataPacked18 false 106 = true :=
  numericM106 Numeric.ok_18_106_a4 Numeric.ok_18_106_a3 Numeric.ok_18_106_a2 Numeric.ok_18_106_b4 Numeric.ok_18_106_b3 Numeric.ok_18_106_b2
private theorem mean18_107 : tested data18 dataPacked18 false 107 = true :=
  numericM107 Numeric.ok_18_107_a4 Numeric.ok_18_107_a3 Numeric.ok_18_107_a2 Numeric.ok_18_107_b4 Numeric.ok_18_107_b3 Numeric.ok_18_107_b2
private theorem mean18_108 : tested data18 dataPacked18 false 108 = true :=
  numericM108 Numeric.ok_18_108_a4 Numeric.ok_18_108_a3 Numeric.ok_18_108_a2 Numeric.ok_18_108_b4 Numeric.ok_18_108_b3 Numeric.ok_18_108_b2
private theorem mean18_109 : tested data18 dataPacked18 false 109 = true :=
  numericM109 Numeric.ok_18_109_a4 Numeric.ok_18_109_a3 Numeric.ok_18_109_a2 Numeric.ok_18_109_b4 Numeric.ok_18_109_b3 Numeric.ok_18_109_b2
private theorem mean18_110 : tested data18 dataPacked18 false 110 = true :=
  numericM110 Numeric.ok_18_110_a4 Numeric.ok_18_110_a3 Numeric.ok_18_110_a2 Numeric.ok_18_110_b4 Numeric.ok_18_110_b3 Numeric.ok_18_110_b2
private theorem mean18_111 : tested data18 dataPacked18 false 111 = true :=
  numericM111 Numeric.ok_18_111_a4 Numeric.ok_18_111_a3 Numeric.ok_18_111_a2 Numeric.ok_18_111_b4 Numeric.ok_18_111_b3 Numeric.ok_18_111_b2

theorem spanM18V104 : Segment data18 dataPacked18 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean18_104)
  (single mean18_105))
  (join 106 1 1
  (single mean18_106)
  (single mean18_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean18_108)
  (single mean18_109))
  (join 110 1 1
  (single mean18_110)
  (single mean18_111))))

private theorem mean18_112 : tested data18 dataPacked18 true 112 = true :=
  numericS112 Numeric.ok_18_112_a4 Numeric.ok_18_112_a5 Numeric.ok_18_112_a3 Numeric.ok_18_112_a2 Numeric.ok_18_112_b4 Numeric.ok_18_112_b5 Numeric.ok_18_112_b3 Numeric.ok_18_112_b2
private theorem mean18_113 : tested data18 dataPacked18 true 113 = true :=
  numericS113 Numeric.ok_18_113_a4 Numeric.ok_18_113_a5 Numeric.ok_18_113_a3 Numeric.ok_18_113_a2 Numeric.ok_18_113_b4 Numeric.ok_18_113_b5 Numeric.ok_18_113_b3 Numeric.ok_18_113_b2
private theorem mean18_114 : tested data18 dataPacked18 true 114 = true :=
  numericS114 Numeric.ok_18_114_a4 Numeric.ok_18_114_a5 Numeric.ok_18_114_a3 Numeric.ok_18_114_a2 Numeric.ok_18_114_b4 Numeric.ok_18_114_b5 Numeric.ok_18_114_b3 Numeric.ok_18_114_b2
private theorem mean18_115 : tested data18 dataPacked18 true 115 = true :=
  numericS115 Numeric.ok_18_115_a4 Numeric.ok_18_115_a5 Numeric.ok_18_115_a3 Numeric.ok_18_115_a2 Numeric.ok_18_115_b4 Numeric.ok_18_115_b5 Numeric.ok_18_115_b3 Numeric.ok_18_115_b2
private theorem mean18_116 : tested data18 dataPacked18 true 116 = true :=
  numericS116 Numeric.ok_18_116_a4 Numeric.ok_18_116_a5 Numeric.ok_18_116_a3 Numeric.ok_18_116_a2 Numeric.ok_18_116_b4 Numeric.ok_18_116_b5 Numeric.ok_18_116_b3 Numeric.ok_18_116_b2
private theorem mean18_117 : tested data18 dataPacked18 true 117 = true :=
  numericS117 Numeric.ok_18_117_a4 Numeric.ok_18_117_a5 Numeric.ok_18_117_a3 Numeric.ok_18_117_a2 Numeric.ok_18_117_b4 Numeric.ok_18_117_b5 Numeric.ok_18_117_b3 Numeric.ok_18_117_b2
private theorem mean18_118 : tested data18 dataPacked18 true 118 = true :=
  numericS118 Numeric.ok_18_118_a4 Numeric.ok_18_118_a5 Numeric.ok_18_118_a3 Numeric.ok_18_118_a2 Numeric.ok_18_118_b4 Numeric.ok_18_118_b5 Numeric.ok_18_118_b3 Numeric.ok_18_118_b2
private theorem mean18_119 : tested data18 dataPacked18 true 119 = true :=
  numericS119 Numeric.ok_18_119_a4 Numeric.ok_18_119_a5 Numeric.ok_18_119_a3 Numeric.ok_18_119_a2 Numeric.ok_18_119_b4 Numeric.ok_18_119_b5 Numeric.ok_18_119_b3 Numeric.ok_18_119_b2

theorem spanM18V112 : Segment data18 dataPacked18 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean18_112)
  (single mean18_113))
  (join 114 1 1
  (single mean18_114)
  (single mean18_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean18_116)
  (single mean18_117))
  (join 118 1 1
  (single mean18_118)
  (single mean18_119))))

private theorem mean18_120 : tested data18 dataPacked18 true 120 = true :=
  numericS120 Numeric.ok_18_120_a4 Numeric.ok_18_120_a5 Numeric.ok_18_120_a3 Numeric.ok_18_120_a2 Numeric.ok_18_120_b4 Numeric.ok_18_120_b5 Numeric.ok_18_120_b3 Numeric.ok_18_120_b2
private theorem mean18_121 : tested data18 dataPacked18 true 121 = true :=
  numericS121 Numeric.ok_18_121_a4 Numeric.ok_18_121_a5 Numeric.ok_18_121_a3 Numeric.ok_18_121_a2 Numeric.ok_18_121_b4 Numeric.ok_18_121_b5 Numeric.ok_18_121_b3 Numeric.ok_18_121_b2
private theorem mean18_122 : tested data18 dataPacked18 true 122 = true :=
  numericS122 Numeric.ok_18_122_a4 Numeric.ok_18_122_a5 Numeric.ok_18_122_a3 Numeric.ok_18_122_a2 Numeric.ok_18_122_b4 Numeric.ok_18_122_b5 Numeric.ok_18_122_b3 Numeric.ok_18_122_b2
private theorem mean18_123 : tested data18 dataPacked18 true 123 = true :=
  numericS123 Numeric.ok_18_123_a4 Numeric.ok_18_123_a5 Numeric.ok_18_123_a3 Numeric.ok_18_123_a2 Numeric.ok_18_123_b4 Numeric.ok_18_123_b5 Numeric.ok_18_123_b3 Numeric.ok_18_123_b2
private theorem mean18_124 : tested data18 dataPacked18 true 124 = true :=
  numericS124 Numeric.ok_18_124_a4 Numeric.ok_18_124_a5 Numeric.ok_18_124_a3 Numeric.ok_18_124_a2 Numeric.ok_18_124_b4 Numeric.ok_18_124_b5 Numeric.ok_18_124_b3 Numeric.ok_18_124_b2
private theorem mean18_125 : tested data18 dataPacked18 true 125 = true :=
  numericS125 Numeric.ok_18_125_a4 Numeric.ok_18_125_a5 Numeric.ok_18_125_a3 Numeric.ok_18_125_a2 Numeric.ok_18_125_b4 Numeric.ok_18_125_b5 Numeric.ok_18_125_b3 Numeric.ok_18_125_b2
private theorem mean18_126 : tested data18 dataPacked18 true 126 = true :=
  numericS126 Numeric.ok_18_126_a4 Numeric.ok_18_126_a5 Numeric.ok_18_126_a3 Numeric.ok_18_126_a2 Numeric.ok_18_126_b4 Numeric.ok_18_126_b5 Numeric.ok_18_126_b3 Numeric.ok_18_126_b2
private theorem mean18_127 : tested data18 dataPacked18 true 127 = true :=
  numericS127 Numeric.ok_18_127_a4 Numeric.ok_18_127_a5 Numeric.ok_18_127_a3 Numeric.ok_18_127_a2 Numeric.ok_18_127_b4 Numeric.ok_18_127_b5 Numeric.ok_18_127_b3 Numeric.ok_18_127_b2

theorem spanM18V120 : Segment data18 dataPacked18 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean18_120)
  (single mean18_121))
  (join 122 1 1
  (single mean18_122)
  (single mean18_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean18_124)
  (single mean18_125))
  (join 126 1 1
  (single mean18_126)
  (single mean18_127))))

private theorem mean18_128 : tested data18 dataPacked18 true 128 = true :=
  numericS128 Numeric.ok_18_128_a4 Numeric.ok_18_128_a5 Numeric.ok_18_128_a3 Numeric.ok_18_128_a2 Numeric.ok_18_128_b4 Numeric.ok_18_128_b5 Numeric.ok_18_128_b3 Numeric.ok_18_128_b2
private theorem mean18_129 : tested data18 dataPacked18 true 129 = true :=
  numericS129 Numeric.ok_18_129_a4 Numeric.ok_18_129_a5 Numeric.ok_18_129_a3 Numeric.ok_18_129_a2 Numeric.ok_18_129_b4 Numeric.ok_18_129_b5 Numeric.ok_18_129_b3 Numeric.ok_18_129_b2
private theorem mean18_130 : tested data18 dataPacked18 true 130 = true :=
  numericS130 Numeric.ok_18_130_a4 Numeric.ok_18_130_a5 Numeric.ok_18_130_a3 Numeric.ok_18_130_a2 Numeric.ok_18_130_b4 Numeric.ok_18_130_b5 Numeric.ok_18_130_b3 Numeric.ok_18_130_b2
private theorem mean18_131 : tested data18 dataPacked18 true 131 = true :=
  numericS131 Numeric.ok_18_131_a4 Numeric.ok_18_131_a5 Numeric.ok_18_131_a3 Numeric.ok_18_131_a2 Numeric.ok_18_131_b4 Numeric.ok_18_131_b5 Numeric.ok_18_131_b3 Numeric.ok_18_131_b2
private theorem mean18_132 : tested data18 dataPacked18 true 132 = true :=
  numericS132 Numeric.ok_18_132_a4 Numeric.ok_18_132_a5 Numeric.ok_18_132_a3 Numeric.ok_18_132_a2 Numeric.ok_18_132_b4 Numeric.ok_18_132_b5 Numeric.ok_18_132_b3 Numeric.ok_18_132_b2
private theorem mean18_133 : tested data18 dataPacked18 true 133 = true :=
  numericS133 Numeric.ok_18_133_a4 Numeric.ok_18_133_a5 Numeric.ok_18_133_a3 Numeric.ok_18_133_a2 Numeric.ok_18_133_b4 Numeric.ok_18_133_b5 Numeric.ok_18_133_b3 Numeric.ok_18_133_b2
private theorem mean18_134 : tested data18 dataPacked18 true 134 = true :=
  numericS134 Numeric.ok_18_134_a4 Numeric.ok_18_134_a5 Numeric.ok_18_134_a3 Numeric.ok_18_134_a2 Numeric.ok_18_134_b4 Numeric.ok_18_134_b5 Numeric.ok_18_134_b3 Numeric.ok_18_134_b2
private theorem mean18_135 : tested data18 dataPacked18 true 135 = true :=
  numericS135 Numeric.ok_18_135_a4 Numeric.ok_18_135_a5 Numeric.ok_18_135_a3 Numeric.ok_18_135_a2 Numeric.ok_18_135_b4 Numeric.ok_18_135_b5 Numeric.ok_18_135_b3 Numeric.ok_18_135_b2

theorem spanM18V128 : Segment data18 dataPacked18 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean18_128)
  (single mean18_129))
  (join 130 1 1
  (single mean18_130)
  (single mean18_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean18_132)
  (single mean18_133))
  (join 134 1 1
  (single mean18_134)
  (single mean18_135))))

private theorem mean18_136 : tested data18 dataPacked18 true 136 = true :=
  numericS136 Numeric.ok_18_136_a4 Numeric.ok_18_136_a5 Numeric.ok_18_136_a3 Numeric.ok_18_136_a2 Numeric.ok_18_136_b4 Numeric.ok_18_136_b5 Numeric.ok_18_136_b3 Numeric.ok_18_136_b2
private theorem mean18_137 : tested data18 dataPacked18 true 137 = true :=
  numericS137 Numeric.ok_18_137_a4 Numeric.ok_18_137_a5 Numeric.ok_18_137_a3 Numeric.ok_18_137_a2 Numeric.ok_18_137_b4 Numeric.ok_18_137_b5 Numeric.ok_18_137_b3 Numeric.ok_18_137_b2
private theorem mean18_138 : tested data18 dataPacked18 true 138 = true :=
  numericS138 Numeric.ok_18_138_a4 Numeric.ok_18_138_a5 Numeric.ok_18_138_a3 Numeric.ok_18_138_a2 Numeric.ok_18_138_b4 Numeric.ok_18_138_b5 Numeric.ok_18_138_b3 Numeric.ok_18_138_b2
private theorem mean18_139 : tested data18 dataPacked18 true 139 = true :=
  numericS139 Numeric.ok_18_139_a4 Numeric.ok_18_139_a5 Numeric.ok_18_139_a3 Numeric.ok_18_139_a2 Numeric.ok_18_139_b4 Numeric.ok_18_139_b5 Numeric.ok_18_139_b3 Numeric.ok_18_139_b2
private theorem mean18_140 : tested data18 dataPacked18 true 140 = true :=
  numericS140 Numeric.ok_18_140_a4 Numeric.ok_18_140_a5 Numeric.ok_18_140_a3 Numeric.ok_18_140_a2 Numeric.ok_18_140_b4 Numeric.ok_18_140_b5 Numeric.ok_18_140_b3 Numeric.ok_18_140_b2

theorem spanM18V136 : Segment data18 dataPacked18 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean18_136)
  (single mean18_137))
  (join 138 1 2
  (single mean18_138)
  (join 139 1 1
  (single mean18_139)
  (single mean18_140))))


end Reservations.Exterior.CertKernel.Mixed
