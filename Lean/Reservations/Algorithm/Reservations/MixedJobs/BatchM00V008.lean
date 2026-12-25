import Reservations.MixVerify00
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M00V008
import Reservations.NumericMix.M00V048
import Reservations.NumericMix.M00V056
import Reservations.NumericMix.M00V064
import Reservations.NumericMix.M00V072
import Reservations.NumericMix.M00V080
import Reservations.NumericMix.M00V088
import Reservations.NumericMix.M00V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_008 : tested data00 dataPacked00 false 8 = true :=
  numericM008 Numeric.ok_00_008_a4 Numeric.ok_00_008_a3 Numeric.ok_00_008_a2 Numeric.ok_00_008_a1
private theorem mean00_009 : tested data00 dataPacked00 false 9 = true :=
  numericM009 Numeric.ok_00_009_a4 Numeric.ok_00_009_a3 Numeric.ok_00_009_a2 Numeric.ok_00_009_a1
private theorem mean00_010 : tested data00 dataPacked00 false 10 = true :=
  numericM010 Numeric.ok_00_010_a4 Numeric.ok_00_010_a3 Numeric.ok_00_010_a2 Numeric.ok_00_010_a1
private theorem mean00_011 : tested data00 dataPacked00 false 11 = true :=
  numericM011 Numeric.ok_00_011_a4 Numeric.ok_00_011_a3 Numeric.ok_00_011_a2 Numeric.ok_00_011_a1
private theorem mean00_012 : tested data00 dataPacked00 false 12 = true :=
  numericM012 Numeric.ok_00_012_a4 Numeric.ok_00_012_a3 Numeric.ok_00_012_a2 Numeric.ok_00_012_a1
private theorem mean00_013 : tested data00 dataPacked00 false 13 = true :=
  numericM013 Numeric.ok_00_013_a4 Numeric.ok_00_013_a3 Numeric.ok_00_013_a2 Numeric.ok_00_013_a1
private theorem mean00_014 : tested data00 dataPacked00 false 14 = true :=
  numericM014 Numeric.ok_00_014_a4 Numeric.ok_00_014_a3 Numeric.ok_00_014_a2 Numeric.ok_00_014_a1
private theorem mean00_015 : tested data00 dataPacked00 false 15 = true :=
  numericM015 Numeric.ok_00_015_a4 Numeric.ok_00_015_a3 Numeric.ok_00_015_a2 Numeric.ok_00_015_a1

theorem spanM00V008 : Segment data00 dataPacked00 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean00_008)
  (single mean00_009))
  (join 10 1 1
  (single mean00_010)
  (single mean00_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean00_012)
  (single mean00_013))
  (join 14 1 1
  (single mean00_014)
  (single mean00_015))))

private theorem mean00_048 : tested data00 dataPacked00 false 48 = true :=
  numericM048 Numeric.ok_00_048_a4 Numeric.ok_00_048_a3 Numeric.ok_00_048_a2 Numeric.ok_00_048_a1
private theorem mean00_049 : tested data00 dataPacked00 false 49 = true :=
  numericM049 Numeric.ok_00_049_a4 Numeric.ok_00_049_a3 Numeric.ok_00_049_a2 Numeric.ok_00_049_a1
private theorem mean00_050 : tested data00 dataPacked00 false 50 = true :=
  numericM050 Numeric.ok_00_050_a4 Numeric.ok_00_050_a3 Numeric.ok_00_050_a2 Numeric.ok_00_050_a1
private theorem mean00_051 : tested data00 dataPacked00 false 51 = true :=
  numericM051 Numeric.ok_00_051_a4 Numeric.ok_00_051_a3 Numeric.ok_00_051_a2 Numeric.ok_00_051_a1
private theorem mean00_052 : tested data00 dataPacked00 false 52 = true :=
  numericM052 Numeric.ok_00_052_a4 Numeric.ok_00_052_a3 Numeric.ok_00_052_a2 Numeric.ok_00_052_a1
private theorem mean00_053 : tested data00 dataPacked00 false 53 = true :=
  numericM053 Numeric.ok_00_053_a4 Numeric.ok_00_053_a3 Numeric.ok_00_053_a2 Numeric.ok_00_053_a1
private theorem mean00_054 : tested data00 dataPacked00 false 54 = true :=
  numericM054 Numeric.ok_00_054_a4 Numeric.ok_00_054_a3 Numeric.ok_00_054_a2 Numeric.ok_00_054_a1
private theorem mean00_055 : tested data00 dataPacked00 false 55 = true :=
  numericM055 Numeric.ok_00_055_a4 Numeric.ok_00_055_a3 Numeric.ok_00_055_a2 Numeric.ok_00_055_a1

theorem spanM00V048 : Segment data00 dataPacked00 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean00_048)
  (single mean00_049))
  (join 50 1 1
  (single mean00_050)
  (single mean00_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean00_052)
  (single mean00_053))
  (join 54 1 1
  (single mean00_054)
  (single mean00_055))))

private theorem mean00_056 : tested data00 dataPacked00 false 56 = true :=
  numericM056 Numeric.ok_00_056_a4 Numeric.ok_00_056_a3 Numeric.ok_00_056_a2 Numeric.ok_00_056_a1
private theorem mean00_057 : tested data00 dataPacked00 false 57 = true :=
  numericM057 Numeric.ok_00_057_a4 Numeric.ok_00_057_a3 Numeric.ok_00_057_a2 Numeric.ok_00_057_a1
private theorem mean00_058 : tested data00 dataPacked00 false 58 = true :=
  numericM058 Numeric.ok_00_058_a4 Numeric.ok_00_058_a3 Numeric.ok_00_058_a2 Numeric.ok_00_058_a1
private theorem mean00_059 : tested data00 dataPacked00 false 59 = true :=
  numericM059 Numeric.ok_00_059_a4 Numeric.ok_00_059_a3 Numeric.ok_00_059_a2 Numeric.ok_00_059_a1
private theorem mean00_060 : tested data00 dataPacked00 false 60 = true :=
  numericM060 Numeric.ok_00_060_a4 Numeric.ok_00_060_a3 Numeric.ok_00_060_a2 Numeric.ok_00_060_a1
private theorem mean00_061 : tested data00 dataPacked00 false 61 = true :=
  numericM061 Numeric.ok_00_061_a4 Numeric.ok_00_061_a3 Numeric.ok_00_061_a2 Numeric.ok_00_061_a1
private theorem mean00_062 : tested data00 dataPacked00 false 62 = true :=
  numericM062 Numeric.ok_00_062_a4 Numeric.ok_00_062_a3 Numeric.ok_00_062_a2 Numeric.ok_00_062_a1
private theorem mean00_063 : tested data00 dataPacked00 false 63 = true :=
  numericM063 Numeric.ok_00_063_a4 Numeric.ok_00_063_a3 Numeric.ok_00_063_a2 Numeric.ok_00_063_a1

theorem spanM00V056 : Segment data00 dataPacked00 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean00_056)
  (single mean00_057))
  (join 58 1 1
  (single mean00_058)
  (single mean00_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean00_060)
  (single mean00_061))
  (join 62 1 1
  (single mean00_062)
  (single mean00_063))))

private theorem mean00_064 : tested data00 dataPacked00 false 64 = true :=
  numericM064 Numeric.ok_00_064_a4 Numeric.ok_00_064_a3 Numeric.ok_00_064_a2 Numeric.ok_00_064_a1
private theorem mean00_065 : tested data00 dataPacked00 false 65 = true :=
  numericM065 Numeric.ok_00_065_a4 Numeric.ok_00_065_a3 Numeric.ok_00_065_a2 Numeric.ok_00_065_a1
private theorem mean00_066 : tested data00 dataPacked00 false 66 = true :=
  numericM066 Numeric.ok_00_066_a4 Numeric.ok_00_066_a3 Numeric.ok_00_066_a2 Numeric.ok_00_066_a1
private theorem mean00_067 : tested data00 dataPacked00 false 67 = true :=
  numericM067 Numeric.ok_00_067_a4 Numeric.ok_00_067_a3 Numeric.ok_00_067_a2 Numeric.ok_00_067_a1
private theorem mean00_068 : tested data00 dataPacked00 false 68 = true :=
  numericM068 Numeric.ok_00_068_a4 Numeric.ok_00_068_a3 Numeric.ok_00_068_a2 Numeric.ok_00_068_a1
private theorem mean00_069 : tested data00 dataPacked00 false 69 = true :=
  numericM069 Numeric.ok_00_069_a4 Numeric.ok_00_069_a3 Numeric.ok_00_069_a2 Numeric.ok_00_069_a1
private theorem mean00_070 : tested data00 dataPacked00 false 70 = true :=
  numericM070 Numeric.ok_00_070_a4 Numeric.ok_00_070_a3 Numeric.ok_00_070_a2 Numeric.ok_00_070_a1
private theorem mean00_071 : tested data00 dataPacked00 false 71 = true :=
  numericM071 Numeric.ok_00_071_a4 Numeric.ok_00_071_a3 Numeric.ok_00_071_a2 Numeric.ok_00_071_a1

theorem spanM00V064 : Segment data00 dataPacked00 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean00_064)
  (single mean00_065))
  (join 66 1 1
  (single mean00_066)
  (single mean00_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean00_068)
  (single mean00_069))
  (join 70 1 1
  (single mean00_070)
  (single mean00_071))))

private theorem mean00_072 : tested data00 dataPacked00 false 72 = true :=
  numericM072 Numeric.ok_00_072_a4 Numeric.ok_00_072_a3 Numeric.ok_00_072_a2 Numeric.ok_00_072_a1
private theorem mean00_073 : tested data00 dataPacked00 false 73 = true :=
  numericM073 Numeric.ok_00_073_a4 Numeric.ok_00_073_a3 Numeric.ok_00_073_a2 Numeric.ok_00_073_a1
private theorem mean00_074 : tested data00 dataPacked00 false 74 = true :=
  numericM074 Numeric.ok_00_074_a4 Numeric.ok_00_074_a3 Numeric.ok_00_074_a2 Numeric.ok_00_074_a1
private theorem mean00_075 : tested data00 dataPacked00 false 75 = true :=
  numericM075 Numeric.ok_00_075_a4 Numeric.ok_00_075_a3 Numeric.ok_00_075_a2 Numeric.ok_00_075_a1
private theorem mean00_076 : tested data00 dataPacked00 false 76 = true :=
  numericM076 Numeric.ok_00_076_a4 Numeric.ok_00_076_a3 Numeric.ok_00_076_a2 Numeric.ok_00_076_a1
private theorem mean00_077 : tested data00 dataPacked00 false 77 = true :=
  numericM077 Numeric.ok_00_077_a4 Numeric.ok_00_077_a3 Numeric.ok_00_077_a2 Numeric.ok_00_077_a1
private theorem mean00_078 : tested data00 dataPacked00 false 78 = true :=
  numericM078 Numeric.ok_00_078_a4 Numeric.ok_00_078_a3 Numeric.ok_00_078_a2 Numeric.ok_00_078_a1
private theorem mean00_079 : tested data00 dataPacked00 false 79 = true :=
  numericM079 Numeric.ok_00_079_a4 Numeric.ok_00_079_a3 Numeric.ok_00_079_a2 Numeric.ok_00_079_a1

theorem spanM00V072 : Segment data00 dataPacked00 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean00_072)
  (single mean00_073))
  (join 74 1 1
  (single mean00_074)
  (single mean00_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean00_076)
  (single mean00_077))
  (join 78 1 1
  (single mean00_078)
  (single mean00_079))))

private theorem mean00_080 : tested data00 dataPacked00 false 80 = true :=
  numericM080 Numeric.ok_00_080_a4 Numeric.ok_00_080_a3 Numeric.ok_00_080_a2 Numeric.ok_00_080_a1
private theorem mean00_081 : tested data00 dataPacked00 false 81 = true :=
  numericM081 Numeric.ok_00_081_a4 Numeric.ok_00_081_a3 Numeric.ok_00_081_a2 Numeric.ok_00_081_a1
private theorem mean00_082 : tested data00 dataPacked00 false 82 = true :=
  numericM082 Numeric.ok_00_082_a4 Numeric.ok_00_082_a3 Numeric.ok_00_082_a2 Numeric.ok_00_082_a1
private theorem mean00_083 : tested data00 dataPacked00 false 83 = true :=
  numericM083 Numeric.ok_00_083_a4 Numeric.ok_00_083_a3 Numeric.ok_00_083_a2 Numeric.ok_00_083_a1
private theorem mean00_084 : tested data00 dataPacked00 false 84 = true :=
  numericM084 Numeric.ok_00_084_a4 Numeric.ok_00_084_a3 Numeric.ok_00_084_a2 Numeric.ok_00_084_a1
private theorem mean00_085 : tested data00 dataPacked00 false 85 = true :=
  numericM085 Numeric.ok_00_085_a4 Numeric.ok_00_085_a3 Numeric.ok_00_085_a2 Numeric.ok_00_085_a1
private theorem mean00_086 : tested data00 dataPacked00 false 86 = true :=
  numericM086 Numeric.ok_00_086_a4 Numeric.ok_00_086_a3 Numeric.ok_00_086_a2 Numeric.ok_00_086_a1
private theorem mean00_087 : tested data00 dataPacked00 false 87 = true :=
  numericM087 Numeric.ok_00_087_a4 Numeric.ok_00_087_a3 Numeric.ok_00_087_a2 Numeric.ok_00_087_a1

theorem spanM00V080 : Segment data00 dataPacked00 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean00_080)
  (single mean00_081))
  (join 82 1 1
  (single mean00_082)
  (single mean00_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean00_084)
  (single mean00_085))
  (join 86 1 1
  (single mean00_086)
  (single mean00_087))))

private theorem mean00_088 : tested data00 dataPacked00 false 88 = true :=
  numericM088 Numeric.ok_00_088_a4 Numeric.ok_00_088_a3 Numeric.ok_00_088_a2 Numeric.ok_00_088_a1
private theorem mean00_089 : tested data00 dataPacked00 false 89 = true :=
  numericM089 Numeric.ok_00_089_a4 Numeric.ok_00_089_a3 Numeric.ok_00_089_a2 Numeric.ok_00_089_a1
private theorem mean00_090 : tested data00 dataPacked00 false 90 = true :=
  numericM090 Numeric.ok_00_090_a4 Numeric.ok_00_090_a3 Numeric.ok_00_090_a2 Numeric.ok_00_090_a1
private theorem mean00_091 : tested data00 dataPacked00 false 91 = true :=
  numericM091 Numeric.ok_00_091_a4 Numeric.ok_00_091_a3 Numeric.ok_00_091_a2 Numeric.ok_00_091_a1
private theorem mean00_092 : tested data00 dataPacked00 false 92 = true :=
  numericM092 Numeric.ok_00_092_a4 Numeric.ok_00_092_a3 Numeric.ok_00_092_a2 Numeric.ok_00_092_a1
private theorem mean00_093 : tested data00 dataPacked00 false 93 = true :=
  numericM093 Numeric.ok_00_093_a4 Numeric.ok_00_093_a3 Numeric.ok_00_093_a2 Numeric.ok_00_093_a1
private theorem mean00_094 : tested data00 dataPacked00 false 94 = true :=
  numericM094 Numeric.ok_00_094_a4 Numeric.ok_00_094_a3 Numeric.ok_00_094_a2 Numeric.ok_00_094_a1
private theorem mean00_095 : tested data00 dataPacked00 false 95 = true :=
  numericM095 Numeric.ok_00_095_a4 Numeric.ok_00_095_a3 Numeric.ok_00_095_a2 Numeric.ok_00_095_a1

theorem spanM00V088 : Segment data00 dataPacked00 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean00_088)
  (single mean00_089))
  (join 90 1 1
  (single mean00_090)
  (single mean00_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean00_092)
  (single mean00_093))
  (join 94 1 1
  (single mean00_094)
  (single mean00_095))))

private theorem mean00_136 : tested data00 dataPacked00 false 136 = true :=
  numericM136 Numeric.ok_00_136_a4 Numeric.ok_00_136_a3 Numeric.ok_00_136_a2 Numeric.ok_00_136_b4 Numeric.ok_00_136_b3 Numeric.ok_00_136_b2
private theorem mean00_137 : tested data00 dataPacked00 false 137 = true :=
  numericM137 Numeric.ok_00_137_a4 Numeric.ok_00_137_a3 Numeric.ok_00_137_a2 Numeric.ok_00_137_b4 Numeric.ok_00_137_b3 Numeric.ok_00_137_b2
private theorem mean00_138 : tested data00 dataPacked00 false 138 = true :=
  numericM138 Numeric.ok_00_138_a4 Numeric.ok_00_138_a3 Numeric.ok_00_138_a2 Numeric.ok_00_138_b4 Numeric.ok_00_138_b3 Numeric.ok_00_138_b2
private theorem mean00_139 : tested data00 dataPacked00 false 139 = true :=
  numericM139 Numeric.ok_00_139_a4 Numeric.ok_00_139_a3 Numeric.ok_00_139_a2 Numeric.ok_00_139_b4 Numeric.ok_00_139_b3 Numeric.ok_00_139_b2
private theorem mean00_140 : tested data00 dataPacked00 false 140 = true :=
  numericM140 Numeric.ok_00_140_a4 Numeric.ok_00_140_a3 Numeric.ok_00_140_a2 Numeric.ok_00_140_b4 Numeric.ok_00_140_b3 Numeric.ok_00_140_b2

theorem spanM00V136 : Segment data00 dataPacked00 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean00_136)
  (single mean00_137))
  (join 138 1 2
  (single mean00_138)
  (join 139 1 1
  (single mean00_139)
  (single mean00_140))))


end Reservations.Exterior.CertKernel.Mixed
