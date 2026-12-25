import Reservations.UltraData02
import Reservations.TestU000
import Reservations.TestU080
import Reservations.Numeric.E02V008
import Reservations.Numeric.E02V016
import Reservations.Numeric.E02V024
import Reservations.Numeric.E02V032
import Reservations.Numeric.E02V040
import Reservations.Numeric.E02V048
import Reservations.Numeric.E02V056
import Reservations.Numeric.E02V064
import Reservations.Numeric.E02V072
import Reservations.Numeric.E02V080
import Reservations.Numeric.E02V088
import Reservations.Numeric.E02V096
import Reservations.Numeric.E02V104
import Reservations.Numeric.E02V112
import Reservations.Numeric.E02V120

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean02_008 : core data02 dataPacked02 8 = true :=
  numericU008 Numeric.ok_02_008_a4 Numeric.ok_02_008_a3 Numeric.ok_02_008_a2 Numeric.ok_02_008_a1
private theorem mean02_009 : core data02 dataPacked02 9 = true :=
  numericU009 Numeric.ok_02_009_a4 Numeric.ok_02_009_a3 Numeric.ok_02_009_a2 Numeric.ok_02_009_a1
private theorem mean02_010 : core data02 dataPacked02 10 = true :=
  numericU010 Numeric.ok_02_010_a4 Numeric.ok_02_010_a3 Numeric.ok_02_010_a2 Numeric.ok_02_010_a1
private theorem mean02_011 : core data02 dataPacked02 11 = true :=
  numericU011 Numeric.ok_02_011_a4 Numeric.ok_02_011_a3 Numeric.ok_02_011_a2 Numeric.ok_02_011_a1
private theorem mean02_012 : core data02 dataPacked02 12 = true :=
  numericU012 Numeric.ok_02_012_a4 Numeric.ok_02_012_a3 Numeric.ok_02_012_a2 Numeric.ok_02_012_a1
private theorem mean02_013 : core data02 dataPacked02 13 = true :=
  numericU013 Numeric.ok_02_013_a4 Numeric.ok_02_013_a3 Numeric.ok_02_013_a2 Numeric.ok_02_013_a1
private theorem mean02_014 : core data02 dataPacked02 14 = true :=
  numericU014 Numeric.ok_02_014_a4 Numeric.ok_02_014_a3 Numeric.ok_02_014_a2 Numeric.ok_02_014_a1
private theorem mean02_015 : core data02 dataPacked02 15 = true :=
  numericU015 Numeric.ok_02_015_a4 Numeric.ok_02_015_a3 Numeric.ok_02_015_a2 Numeric.ok_02_015_a1

theorem spanE02V008 : Segment data02 dataPacked02 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean02_008)
  (single mean02_009))
  (join 10 1 1
  (single mean02_010)
  (single mean02_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean02_012)
  (single mean02_013))
  (join 14 1 1
  (single mean02_014)
  (single mean02_015))))

private theorem mean02_016 : core data02 dataPacked02 16 = true :=
  numericU016 Numeric.ok_02_016_a4 Numeric.ok_02_016_a3 Numeric.ok_02_016_a2 Numeric.ok_02_016_a1
private theorem mean02_017 : core data02 dataPacked02 17 = true :=
  numericU017 Numeric.ok_02_017_a4 Numeric.ok_02_017_a3 Numeric.ok_02_017_a2 Numeric.ok_02_017_a1
private theorem mean02_018 : core data02 dataPacked02 18 = true :=
  numericU018 Numeric.ok_02_018_a4 Numeric.ok_02_018_a3 Numeric.ok_02_018_a2 Numeric.ok_02_018_a1
private theorem mean02_019 : core data02 dataPacked02 19 = true :=
  numericU019 Numeric.ok_02_019_a4 Numeric.ok_02_019_a3 Numeric.ok_02_019_a2 Numeric.ok_02_019_a1
private theorem mean02_020 : core data02 dataPacked02 20 = true :=
  numericU020 Numeric.ok_02_020_a4 Numeric.ok_02_020_a3 Numeric.ok_02_020_a2 Numeric.ok_02_020_a1
private theorem mean02_021 : core data02 dataPacked02 21 = true :=
  numericU021 Numeric.ok_02_021_a4 Numeric.ok_02_021_a3 Numeric.ok_02_021_a2 Numeric.ok_02_021_a1
private theorem mean02_022 : core data02 dataPacked02 22 = true :=
  numericU022 Numeric.ok_02_022_a4 Numeric.ok_02_022_a3 Numeric.ok_02_022_a2 Numeric.ok_02_022_a1
private theorem mean02_023 : core data02 dataPacked02 23 = true :=
  numericU023 Numeric.ok_02_023_a4 Numeric.ok_02_023_a3 Numeric.ok_02_023_a2 Numeric.ok_02_023_a1

theorem spanE02V016 : Segment data02 dataPacked02 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean02_016)
  (single mean02_017))
  (join 18 1 1
  (single mean02_018)
  (single mean02_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean02_020)
  (single mean02_021))
  (join 22 1 1
  (single mean02_022)
  (single mean02_023))))

private theorem mean02_024 : core data02 dataPacked02 24 = true :=
  numericU024 Numeric.ok_02_024_a4 Numeric.ok_02_024_a3 Numeric.ok_02_024_a2 Numeric.ok_02_024_a1
private theorem mean02_025 : core data02 dataPacked02 25 = true :=
  numericU025 Numeric.ok_02_025_a4 Numeric.ok_02_025_a3 Numeric.ok_02_025_a2 Numeric.ok_02_025_a1
private theorem mean02_026 : core data02 dataPacked02 26 = true :=
  numericU026 Numeric.ok_02_026_a4 Numeric.ok_02_026_a3 Numeric.ok_02_026_a2 Numeric.ok_02_026_a1
private theorem mean02_027 : core data02 dataPacked02 27 = true :=
  numericU027 Numeric.ok_02_027_a4 Numeric.ok_02_027_a3 Numeric.ok_02_027_a2 Numeric.ok_02_027_a1
private theorem mean02_028 : core data02 dataPacked02 28 = true :=
  numericU028 Numeric.ok_02_028_a4 Numeric.ok_02_028_a3 Numeric.ok_02_028_a2 Numeric.ok_02_028_a1
private theorem mean02_029 : core data02 dataPacked02 29 = true :=
  numericU029 Numeric.ok_02_029_a4 Numeric.ok_02_029_a3 Numeric.ok_02_029_a2 Numeric.ok_02_029_a1
private theorem mean02_030 : core data02 dataPacked02 30 = true :=
  numericU030 Numeric.ok_02_030_a4 Numeric.ok_02_030_a3 Numeric.ok_02_030_a2 Numeric.ok_02_030_a1
private theorem mean02_031 : core data02 dataPacked02 31 = true :=
  numericU031 Numeric.ok_02_031_a4 Numeric.ok_02_031_a3 Numeric.ok_02_031_a2 Numeric.ok_02_031_a1

theorem spanE02V024 : Segment data02 dataPacked02 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean02_024)
  (single mean02_025))
  (join 26 1 1
  (single mean02_026)
  (single mean02_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean02_028)
  (single mean02_029))
  (join 30 1 1
  (single mean02_030)
  (single mean02_031))))

private theorem mean02_032 : core data02 dataPacked02 32 = true :=
  numericU032 Numeric.ok_02_032_a4 Numeric.ok_02_032_a3 Numeric.ok_02_032_a2 Numeric.ok_02_032_a1
private theorem mean02_033 : core data02 dataPacked02 33 = true :=
  numericU033 Numeric.ok_02_033_a4 Numeric.ok_02_033_a3 Numeric.ok_02_033_a2 Numeric.ok_02_033_a1
private theorem mean02_034 : core data02 dataPacked02 34 = true :=
  numericU034 Numeric.ok_02_034_a4 Numeric.ok_02_034_a3 Numeric.ok_02_034_a2 Numeric.ok_02_034_a1
private theorem mean02_035 : core data02 dataPacked02 35 = true :=
  numericU035 Numeric.ok_02_035_a4 Numeric.ok_02_035_a3 Numeric.ok_02_035_a2 Numeric.ok_02_035_a1
private theorem mean02_036 : core data02 dataPacked02 36 = true :=
  numericU036 Numeric.ok_02_036_a4 Numeric.ok_02_036_a3 Numeric.ok_02_036_a2 Numeric.ok_02_036_a1
private theorem mean02_037 : core data02 dataPacked02 37 = true :=
  numericU037 Numeric.ok_02_037_a4 Numeric.ok_02_037_a3 Numeric.ok_02_037_a2 Numeric.ok_02_037_a1
private theorem mean02_038 : core data02 dataPacked02 38 = true :=
  numericU038 Numeric.ok_02_038_a4 Numeric.ok_02_038_a3 Numeric.ok_02_038_a2 Numeric.ok_02_038_a1
private theorem mean02_039 : core data02 dataPacked02 39 = true :=
  numericU039 Numeric.ok_02_039_a4 Numeric.ok_02_039_a3 Numeric.ok_02_039_a2 Numeric.ok_02_039_a1

theorem spanE02V032 : Segment data02 dataPacked02 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean02_032)
  (single mean02_033))
  (join 34 1 1
  (single mean02_034)
  (single mean02_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean02_036)
  (single mean02_037))
  (join 38 1 1
  (single mean02_038)
  (single mean02_039))))

private theorem mean02_040 : core data02 dataPacked02 40 = true :=
  numericU040 Numeric.ok_02_040_a4 Numeric.ok_02_040_a3 Numeric.ok_02_040_a2 Numeric.ok_02_040_a1
private theorem mean02_041 : core data02 dataPacked02 41 = true :=
  numericU041 Numeric.ok_02_041_a4 Numeric.ok_02_041_a3 Numeric.ok_02_041_a2 Numeric.ok_02_041_a1
private theorem mean02_042 : core data02 dataPacked02 42 = true :=
  numericU042 Numeric.ok_02_042_a4 Numeric.ok_02_042_a3 Numeric.ok_02_042_a2 Numeric.ok_02_042_a1
private theorem mean02_043 : core data02 dataPacked02 43 = true :=
  numericU043 Numeric.ok_02_043_a4 Numeric.ok_02_043_a3 Numeric.ok_02_043_a2 Numeric.ok_02_043_a1
private theorem mean02_044 : core data02 dataPacked02 44 = true :=
  numericU044 Numeric.ok_02_044_a4 Numeric.ok_02_044_a3 Numeric.ok_02_044_a2 Numeric.ok_02_044_a1
private theorem mean02_045 : core data02 dataPacked02 45 = true :=
  numericU045 Numeric.ok_02_045_a4 Numeric.ok_02_045_a3 Numeric.ok_02_045_a2 Numeric.ok_02_045_a1
private theorem mean02_046 : core data02 dataPacked02 46 = true :=
  numericU046 Numeric.ok_02_046_a4 Numeric.ok_02_046_a3 Numeric.ok_02_046_a2 Numeric.ok_02_046_a1
private theorem mean02_047 : core data02 dataPacked02 47 = true :=
  numericU047 Numeric.ok_02_047_a4 Numeric.ok_02_047_a3 Numeric.ok_02_047_a2 Numeric.ok_02_047_a1

theorem spanE02V040 : Segment data02 dataPacked02 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean02_040)
  (single mean02_041))
  (join 42 1 1
  (single mean02_042)
  (single mean02_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean02_044)
  (single mean02_045))
  (join 46 1 1
  (single mean02_046)
  (single mean02_047))))

private theorem mean02_048 : core data02 dataPacked02 48 = true :=
  numericU048 Numeric.ok_02_048_a4 Numeric.ok_02_048_a3 Numeric.ok_02_048_a2 Numeric.ok_02_048_a1
private theorem mean02_049 : core data02 dataPacked02 49 = true :=
  numericU049 Numeric.ok_02_049_a4 Numeric.ok_02_049_a3 Numeric.ok_02_049_a2 Numeric.ok_02_049_a1
private theorem mean02_050 : core data02 dataPacked02 50 = true :=
  numericU050 Numeric.ok_02_050_a4 Numeric.ok_02_050_a3 Numeric.ok_02_050_a2 Numeric.ok_02_050_a1
private theorem mean02_051 : core data02 dataPacked02 51 = true :=
  numericU051 Numeric.ok_02_051_a4 Numeric.ok_02_051_a3 Numeric.ok_02_051_a2 Numeric.ok_02_051_a1
private theorem mean02_052 : core data02 dataPacked02 52 = true :=
  numericU052 Numeric.ok_02_052_a4 Numeric.ok_02_052_a3 Numeric.ok_02_052_a2 Numeric.ok_02_052_a1
private theorem mean02_053 : core data02 dataPacked02 53 = true :=
  numericU053 Numeric.ok_02_053_a4 Numeric.ok_02_053_a3 Numeric.ok_02_053_a2 Numeric.ok_02_053_a1
private theorem mean02_054 : core data02 dataPacked02 54 = true :=
  numericU054 Numeric.ok_02_054_a4 Numeric.ok_02_054_a3 Numeric.ok_02_054_a2 Numeric.ok_02_054_a1
private theorem mean02_055 : core data02 dataPacked02 55 = true :=
  numericU055 Numeric.ok_02_055_a4 Numeric.ok_02_055_a3 Numeric.ok_02_055_a2 Numeric.ok_02_055_a1

theorem spanE02V048 : Segment data02 dataPacked02 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean02_048)
  (single mean02_049))
  (join 50 1 1
  (single mean02_050)
  (single mean02_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean02_052)
  (single mean02_053))
  (join 54 1 1
  (single mean02_054)
  (single mean02_055))))

private theorem mean02_056 : core data02 dataPacked02 56 = true :=
  numericU056 Numeric.ok_02_056_a4 Numeric.ok_02_056_a3 Numeric.ok_02_056_a2 Numeric.ok_02_056_a1
private theorem mean02_057 : core data02 dataPacked02 57 = true :=
  numericU057 Numeric.ok_02_057_a4 Numeric.ok_02_057_a3 Numeric.ok_02_057_a2 Numeric.ok_02_057_a1
private theorem mean02_058 : core data02 dataPacked02 58 = true :=
  numericU058 Numeric.ok_02_058_a4 Numeric.ok_02_058_a3 Numeric.ok_02_058_a2 Numeric.ok_02_058_a1
private theorem mean02_059 : core data02 dataPacked02 59 = true :=
  numericU059 Numeric.ok_02_059_a4 Numeric.ok_02_059_a3 Numeric.ok_02_059_a2 Numeric.ok_02_059_a1
private theorem mean02_060 : core data02 dataPacked02 60 = true :=
  numericU060 Numeric.ok_02_060_a4 Numeric.ok_02_060_a3 Numeric.ok_02_060_a2 Numeric.ok_02_060_a1
private theorem mean02_061 : core data02 dataPacked02 61 = true :=
  numericU061 Numeric.ok_02_061_a4 Numeric.ok_02_061_a3 Numeric.ok_02_061_a2 Numeric.ok_02_061_a1
private theorem mean02_062 : core data02 dataPacked02 62 = true :=
  numericU062 Numeric.ok_02_062_a4 Numeric.ok_02_062_a3 Numeric.ok_02_062_a2 Numeric.ok_02_062_a1
private theorem mean02_063 : core data02 dataPacked02 63 = true :=
  numericU063 Numeric.ok_02_063_a4 Numeric.ok_02_063_a3 Numeric.ok_02_063_a2 Numeric.ok_02_063_a1

theorem spanE02V056 : Segment data02 dataPacked02 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean02_056)
  (single mean02_057))
  (join 58 1 1
  (single mean02_058)
  (single mean02_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean02_060)
  (single mean02_061))
  (join 62 1 1
  (single mean02_062)
  (single mean02_063))))

private theorem mean02_064 : core data02 dataPacked02 64 = true :=
  numericU064 Numeric.ok_02_064_a4 Numeric.ok_02_064_a3 Numeric.ok_02_064_a2 Numeric.ok_02_064_a1
private theorem mean02_065 : core data02 dataPacked02 65 = true :=
  numericU065 Numeric.ok_02_065_a4 Numeric.ok_02_065_a3 Numeric.ok_02_065_a2 Numeric.ok_02_065_a1
private theorem mean02_066 : core data02 dataPacked02 66 = true :=
  numericU066 Numeric.ok_02_066_a4 Numeric.ok_02_066_a3 Numeric.ok_02_066_a2 Numeric.ok_02_066_a1
private theorem mean02_067 : core data02 dataPacked02 67 = true :=
  numericU067 Numeric.ok_02_067_a4 Numeric.ok_02_067_a3 Numeric.ok_02_067_a2 Numeric.ok_02_067_a1
private theorem mean02_068 : core data02 dataPacked02 68 = true :=
  numericU068 Numeric.ok_02_068_a4 Numeric.ok_02_068_a3 Numeric.ok_02_068_a2 Numeric.ok_02_068_a1
private theorem mean02_069 : core data02 dataPacked02 69 = true :=
  numericU069 Numeric.ok_02_069_a4 Numeric.ok_02_069_a3 Numeric.ok_02_069_a2 Numeric.ok_02_069_a1
private theorem mean02_070 : core data02 dataPacked02 70 = true :=
  numericU070 Numeric.ok_02_070_a4 Numeric.ok_02_070_a3 Numeric.ok_02_070_a2 Numeric.ok_02_070_a1
private theorem mean02_071 : core data02 dataPacked02 71 = true :=
  numericU071 Numeric.ok_02_071_a4 Numeric.ok_02_071_a3 Numeric.ok_02_071_a2 Numeric.ok_02_071_a1

theorem spanE02V064 : Segment data02 dataPacked02 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean02_064)
  (single mean02_065))
  (join 66 1 1
  (single mean02_066)
  (single mean02_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean02_068)
  (single mean02_069))
  (join 70 1 1
  (single mean02_070)
  (single mean02_071))))

private theorem mean02_072 : core data02 dataPacked02 72 = true :=
  numericU072 Numeric.ok_02_072_a4 Numeric.ok_02_072_a3 Numeric.ok_02_072_a2 Numeric.ok_02_072_a1
private theorem mean02_073 : core data02 dataPacked02 73 = true :=
  numericU073 Numeric.ok_02_073_a4 Numeric.ok_02_073_a3 Numeric.ok_02_073_a2 Numeric.ok_02_073_a1
private theorem mean02_074 : core data02 dataPacked02 74 = true :=
  numericU074 Numeric.ok_02_074_a4 Numeric.ok_02_074_a3 Numeric.ok_02_074_a2 Numeric.ok_02_074_a1
private theorem mean02_075 : core data02 dataPacked02 75 = true :=
  numericU075 Numeric.ok_02_075_a4 Numeric.ok_02_075_a3 Numeric.ok_02_075_a2 Numeric.ok_02_075_a1
private theorem mean02_076 : core data02 dataPacked02 76 = true :=
  numericU076 Numeric.ok_02_076_a4 Numeric.ok_02_076_a3 Numeric.ok_02_076_a2 Numeric.ok_02_076_a1
private theorem mean02_077 : core data02 dataPacked02 77 = true :=
  numericU077 Numeric.ok_02_077_a4 Numeric.ok_02_077_a3 Numeric.ok_02_077_a2 Numeric.ok_02_077_a1
private theorem mean02_078 : core data02 dataPacked02 78 = true :=
  numericU078 Numeric.ok_02_078_a4 Numeric.ok_02_078_a3 Numeric.ok_02_078_a2 Numeric.ok_02_078_a1
private theorem mean02_079 : core data02 dataPacked02 79 = true :=
  numericU079 Numeric.ok_02_079_a4 Numeric.ok_02_079_a3 Numeric.ok_02_079_a2 Numeric.ok_02_079_a1

theorem spanE02V072 : Segment data02 dataPacked02 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean02_072)
  (single mean02_073))
  (join 74 1 1
  (single mean02_074)
  (single mean02_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean02_076)
  (single mean02_077))
  (join 78 1 1
  (single mean02_078)
  (single mean02_079))))

private theorem mean02_080 : core data02 dataPacked02 80 = true :=
  numericU080 Numeric.ok_02_080_a4 Numeric.ok_02_080_a3 Numeric.ok_02_080_a2 Numeric.ok_02_080_a1
private theorem mean02_081 : core data02 dataPacked02 81 = true :=
  numericU081 Numeric.ok_02_081_a4 Numeric.ok_02_081_a3 Numeric.ok_02_081_a2 Numeric.ok_02_081_a1
private theorem mean02_082 : core data02 dataPacked02 82 = true :=
  numericU082 Numeric.ok_02_082_a4 Numeric.ok_02_082_a3 Numeric.ok_02_082_a2 Numeric.ok_02_082_a1
private theorem mean02_083 : core data02 dataPacked02 83 = true :=
  numericU083 Numeric.ok_02_083_a4 Numeric.ok_02_083_a3 Numeric.ok_02_083_a2 Numeric.ok_02_083_a1
private theorem mean02_084 : core data02 dataPacked02 84 = true :=
  numericU084 Numeric.ok_02_084_a4 Numeric.ok_02_084_a3 Numeric.ok_02_084_a2 Numeric.ok_02_084_a1
private theorem mean02_085 : core data02 dataPacked02 85 = true :=
  numericU085 Numeric.ok_02_085_a4 Numeric.ok_02_085_a3 Numeric.ok_02_085_a2 Numeric.ok_02_085_a1
private theorem mean02_086 : core data02 dataPacked02 86 = true :=
  numericU086 Numeric.ok_02_086_a4 Numeric.ok_02_086_a3 Numeric.ok_02_086_a2 Numeric.ok_02_086_a1
private theorem mean02_087 : core data02 dataPacked02 87 = true :=
  numericU087 Numeric.ok_02_087_a4 Numeric.ok_02_087_a3 Numeric.ok_02_087_a2 Numeric.ok_02_087_a1

theorem spanE02V080 : Segment data02 dataPacked02 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean02_080)
  (single mean02_081))
  (join 82 1 1
  (single mean02_082)
  (single mean02_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean02_084)
  (single mean02_085))
  (join 86 1 1
  (single mean02_086)
  (single mean02_087))))

private theorem mean02_088 : core data02 dataPacked02 88 = true :=
  numericU088 Numeric.ok_02_088_a4 Numeric.ok_02_088_a3 Numeric.ok_02_088_a2 Numeric.ok_02_088_a1
private theorem mean02_089 : core data02 dataPacked02 89 = true :=
  numericU089 Numeric.ok_02_089_a4 Numeric.ok_02_089_a3 Numeric.ok_02_089_a2 Numeric.ok_02_089_a1
private theorem mean02_090 : core data02 dataPacked02 90 = true :=
  numericU090 Numeric.ok_02_090_a4 Numeric.ok_02_090_a3 Numeric.ok_02_090_a2 Numeric.ok_02_090_a1
private theorem mean02_091 : core data02 dataPacked02 91 = true :=
  numericU091 Numeric.ok_02_091_a4 Numeric.ok_02_091_a3 Numeric.ok_02_091_a2 Numeric.ok_02_091_a1
private theorem mean02_092 : core data02 dataPacked02 92 = true :=
  numericU092 Numeric.ok_02_092_a4 Numeric.ok_02_092_a3 Numeric.ok_02_092_a2 Numeric.ok_02_092_a1
private theorem mean02_093 : core data02 dataPacked02 93 = true :=
  numericU093 Numeric.ok_02_093_a4 Numeric.ok_02_093_a3 Numeric.ok_02_093_a2 Numeric.ok_02_093_a1
private theorem mean02_094 : core data02 dataPacked02 94 = true :=
  numericU094 Numeric.ok_02_094_a4 Numeric.ok_02_094_a3 Numeric.ok_02_094_a2 Numeric.ok_02_094_a1
private theorem mean02_095 : core data02 dataPacked02 95 = true :=
  numericU095 Numeric.ok_02_095_a4 Numeric.ok_02_095_a3 Numeric.ok_02_095_a2 Numeric.ok_02_095_a1

theorem spanE02V088 : Segment data02 dataPacked02 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean02_088)
  (single mean02_089))
  (join 90 1 1
  (single mean02_090)
  (single mean02_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean02_092)
  (single mean02_093))
  (join 94 1 1
  (single mean02_094)
  (single mean02_095))))

private theorem mean02_096 : core data02 dataPacked02 96 = true :=
  numericU096 Numeric.ok_02_096_a4 Numeric.ok_02_096_a3 Numeric.ok_02_096_a2 Numeric.ok_02_096_a1
private theorem mean02_097 : core data02 dataPacked02 97 = true :=
  numericU097 Numeric.ok_02_097_a4 Numeric.ok_02_097_a3 Numeric.ok_02_097_a2 Numeric.ok_02_097_a1
private theorem mean02_098 : core data02 dataPacked02 98 = true :=
  numericU098 Numeric.ok_02_098_a4 Numeric.ok_02_098_a3 Numeric.ok_02_098_a2 Numeric.ok_02_098_a1
private theorem mean02_099 : core data02 dataPacked02 99 = true :=
  numericU099 Numeric.ok_02_099_a4 Numeric.ok_02_099_a3 Numeric.ok_02_099_a2 Numeric.ok_02_099_a1
private theorem mean02_100 : core data02 dataPacked02 100 = true :=
  numericU100 Numeric.ok_02_100_a4 Numeric.ok_02_100_a3 Numeric.ok_02_100_a2 Numeric.ok_02_100_b4 Numeric.ok_02_100_b3 Numeric.ok_02_100_b2
private theorem mean02_101 : core data02 dataPacked02 101 = true :=
  numericU101 Numeric.ok_02_101_a4 Numeric.ok_02_101_a3 Numeric.ok_02_101_a2 Numeric.ok_02_101_b4 Numeric.ok_02_101_b3 Numeric.ok_02_101_b2
private theorem mean02_102 : core data02 dataPacked02 102 = true :=
  numericU102 Numeric.ok_02_102_a4 Numeric.ok_02_102_a3 Numeric.ok_02_102_a2 Numeric.ok_02_102_b4 Numeric.ok_02_102_b3 Numeric.ok_02_102_b2
private theorem mean02_103 : core data02 dataPacked02 103 = true :=
  numericU103 Numeric.ok_02_103_a4 Numeric.ok_02_103_a3 Numeric.ok_02_103_a2 Numeric.ok_02_103_b4 Numeric.ok_02_103_b3 Numeric.ok_02_103_b2

theorem spanE02V096 : Segment data02 dataPacked02 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean02_096)
  (single mean02_097))
  (join 98 1 1
  (single mean02_098)
  (single mean02_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean02_100)
  (single mean02_101))
  (join 102 1 1
  (single mean02_102)
  (single mean02_103))))

private theorem mean02_104 : core data02 dataPacked02 104 = true :=
  numericU104 Numeric.ok_02_104_a4 Numeric.ok_02_104_a3 Numeric.ok_02_104_a2 Numeric.ok_02_104_b4 Numeric.ok_02_104_b3 Numeric.ok_02_104_b2
private theorem mean02_105 : core data02 dataPacked02 105 = true :=
  numericU105 Numeric.ok_02_105_a4 Numeric.ok_02_105_a3 Numeric.ok_02_105_a2 Numeric.ok_02_105_b4 Numeric.ok_02_105_b3 Numeric.ok_02_105_b2
private theorem mean02_106 : core data02 dataPacked02 106 = true :=
  numericU106 Numeric.ok_02_106_a4 Numeric.ok_02_106_a3 Numeric.ok_02_106_a2 Numeric.ok_02_106_b4 Numeric.ok_02_106_b3 Numeric.ok_02_106_b2
private theorem mean02_107 : core data02 dataPacked02 107 = true :=
  numericU107 Numeric.ok_02_107_a4 Numeric.ok_02_107_a3 Numeric.ok_02_107_a2 Numeric.ok_02_107_b4 Numeric.ok_02_107_b3 Numeric.ok_02_107_b2
private theorem mean02_108 : core data02 dataPacked02 108 = true :=
  numericU108 Numeric.ok_02_108_a4 Numeric.ok_02_108_a3 Numeric.ok_02_108_a2 Numeric.ok_02_108_b4 Numeric.ok_02_108_b3 Numeric.ok_02_108_b2
private theorem mean02_109 : core data02 dataPacked02 109 = true :=
  numericU109 Numeric.ok_02_109_a4 Numeric.ok_02_109_a3 Numeric.ok_02_109_a2 Numeric.ok_02_109_b4 Numeric.ok_02_109_b3 Numeric.ok_02_109_b2
private theorem mean02_110 : core data02 dataPacked02 110 = true :=
  numericU110 Numeric.ok_02_110_a4 Numeric.ok_02_110_a3 Numeric.ok_02_110_a2 Numeric.ok_02_110_b4 Numeric.ok_02_110_b3 Numeric.ok_02_110_b2
private theorem mean02_111 : core data02 dataPacked02 111 = true :=
  numericU111 Numeric.ok_02_111_a4 Numeric.ok_02_111_a3 Numeric.ok_02_111_a2 Numeric.ok_02_111_b4 Numeric.ok_02_111_b3 Numeric.ok_02_111_b2

theorem spanE02V104 : Segment data02 dataPacked02 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean02_104)
  (single mean02_105))
  (join 106 1 1
  (single mean02_106)
  (single mean02_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean02_108)
  (single mean02_109))
  (join 110 1 1
  (single mean02_110)
  (single mean02_111))))

private theorem mean02_112 : core data02 dataPacked02 112 = true :=
  numericU112 Numeric.ok_02_112_a4 Numeric.ok_02_112_a3 Numeric.ok_02_112_a2 Numeric.ok_02_112_b4 Numeric.ok_02_112_b3 Numeric.ok_02_112_b2
private theorem mean02_113 : core data02 dataPacked02 113 = true :=
  numericU113 Numeric.ok_02_113_a4 Numeric.ok_02_113_a3 Numeric.ok_02_113_a2 Numeric.ok_02_113_b4 Numeric.ok_02_113_b3 Numeric.ok_02_113_b2
private theorem mean02_114 : core data02 dataPacked02 114 = true :=
  numericU114 Numeric.ok_02_114_a4 Numeric.ok_02_114_a3 Numeric.ok_02_114_a2 Numeric.ok_02_114_b4 Numeric.ok_02_114_b3 Numeric.ok_02_114_b2
private theorem mean02_115 : core data02 dataPacked02 115 = true :=
  numericU115 Numeric.ok_02_115_a4 Numeric.ok_02_115_a3 Numeric.ok_02_115_a2 Numeric.ok_02_115_b4 Numeric.ok_02_115_b3 Numeric.ok_02_115_b2
private theorem mean02_116 : core data02 dataPacked02 116 = true :=
  numericU116 Numeric.ok_02_116_a4 Numeric.ok_02_116_a3 Numeric.ok_02_116_a2 Numeric.ok_02_116_b4 Numeric.ok_02_116_b3 Numeric.ok_02_116_b2
private theorem mean02_117 : core data02 dataPacked02 117 = true :=
  numericU117 Numeric.ok_02_117_a4 Numeric.ok_02_117_a3 Numeric.ok_02_117_a2 Numeric.ok_02_117_b4 Numeric.ok_02_117_b3 Numeric.ok_02_117_b2
private theorem mean02_118 : core data02 dataPacked02 118 = true :=
  numericU118 Numeric.ok_02_118_a4 Numeric.ok_02_118_a3 Numeric.ok_02_118_a2 Numeric.ok_02_118_b4 Numeric.ok_02_118_b3 Numeric.ok_02_118_b2
private theorem mean02_119 : core data02 dataPacked02 119 = true :=
  numericU119 Numeric.ok_02_119_a4 Numeric.ok_02_119_a3 Numeric.ok_02_119_a2 Numeric.ok_02_119_b4 Numeric.ok_02_119_b3 Numeric.ok_02_119_b2

theorem spanE02V112 : Segment data02 dataPacked02 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean02_112)
  (single mean02_113))
  (join 114 1 1
  (single mean02_114)
  (single mean02_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean02_116)
  (single mean02_117))
  (join 118 1 1
  (single mean02_118)
  (single mean02_119))))

private theorem mean02_120 : core data02 dataPacked02 120 = true :=
  numericU120 Numeric.ok_02_120_a4 Numeric.ok_02_120_a3 Numeric.ok_02_120_a2 Numeric.ok_02_120_b4 Numeric.ok_02_120_b3 Numeric.ok_02_120_b2
private theorem mean02_121 : core data02 dataPacked02 121 = true :=
  numericU121 Numeric.ok_02_121_a4 Numeric.ok_02_121_a3 Numeric.ok_02_121_a2 Numeric.ok_02_121_b4 Numeric.ok_02_121_b3 Numeric.ok_02_121_b2
private theorem mean02_122 : core data02 dataPacked02 122 = true :=
  numericU122 Numeric.ok_02_122_a4 Numeric.ok_02_122_a3 Numeric.ok_02_122_a2 Numeric.ok_02_122_b4 Numeric.ok_02_122_b3 Numeric.ok_02_122_b2
private theorem mean02_123 : core data02 dataPacked02 123 = true :=
  numericU123 Numeric.ok_02_123_a4 Numeric.ok_02_123_a3 Numeric.ok_02_123_a2 Numeric.ok_02_123_b4 Numeric.ok_02_123_b3 Numeric.ok_02_123_b2
private theorem mean02_124 : core data02 dataPacked02 124 = true :=
  numericU124 Numeric.ok_02_124_a4 Numeric.ok_02_124_a3 Numeric.ok_02_124_a2 Numeric.ok_02_124_b4 Numeric.ok_02_124_b3 Numeric.ok_02_124_b2
private theorem mean02_125 : core data02 dataPacked02 125 = true :=
  numericU125 Numeric.ok_02_125_a4 Numeric.ok_02_125_a3 Numeric.ok_02_125_a2 Numeric.ok_02_125_b4 Numeric.ok_02_125_b3 Numeric.ok_02_125_b2
private theorem mean02_126 : core data02 dataPacked02 126 = true :=
  numericU126 Numeric.ok_02_126_a4 Numeric.ok_02_126_a3 Numeric.ok_02_126_a2 Numeric.ok_02_126_b4 Numeric.ok_02_126_b3 Numeric.ok_02_126_b2
private theorem mean02_127 : core data02 dataPacked02 127 = true :=
  numericU127 Numeric.ok_02_127_a4 Numeric.ok_02_127_a3 Numeric.ok_02_127_a2 Numeric.ok_02_127_b4 Numeric.ok_02_127_b3 Numeric.ok_02_127_b2

theorem spanE02V120 : Segment data02 dataPacked02 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean02_120)
  (single mean02_121))
  (join 122 1 1
  (single mean02_122)
  (single mean02_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean02_124)
  (single mean02_125))
  (join 126 1 1
  (single mean02_126)
  (single mean02_127))))


end Reservations.Exterior.CertKernel.Ultra
