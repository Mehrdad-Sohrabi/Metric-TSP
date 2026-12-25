import Reservations.UltraData01
import Reservations.TestU000
import Reservations.TestU080
import Reservations.Numeric.E01V008
import Reservations.Numeric.E01V016
import Reservations.Numeric.E01V024
import Reservations.Numeric.E01V032
import Reservations.Numeric.E01V040
import Reservations.Numeric.E01V048
import Reservations.Numeric.E01V056
import Reservations.Numeric.E01V064
import Reservations.Numeric.E01V072
import Reservations.Numeric.E01V080
import Reservations.Numeric.E01V088
import Reservations.Numeric.E01V096
import Reservations.Numeric.E01V104
import Reservations.Numeric.E01V112
import Reservations.Numeric.E01V120

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean01_008 : core data01 dataPacked01 8 = true :=
  numericU008 Numeric.ok_01_008_a4 Numeric.ok_01_008_a3 Numeric.ok_01_008_a2 Numeric.ok_01_008_a1
private theorem mean01_009 : core data01 dataPacked01 9 = true :=
  numericU009 Numeric.ok_01_009_a4 Numeric.ok_01_009_a3 Numeric.ok_01_009_a2 Numeric.ok_01_009_a1
private theorem mean01_010 : core data01 dataPacked01 10 = true :=
  numericU010 Numeric.ok_01_010_a4 Numeric.ok_01_010_a3 Numeric.ok_01_010_a2 Numeric.ok_01_010_a1
private theorem mean01_011 : core data01 dataPacked01 11 = true :=
  numericU011 Numeric.ok_01_011_a4 Numeric.ok_01_011_a3 Numeric.ok_01_011_a2 Numeric.ok_01_011_a1
private theorem mean01_012 : core data01 dataPacked01 12 = true :=
  numericU012 Numeric.ok_01_012_a4 Numeric.ok_01_012_a3 Numeric.ok_01_012_a2 Numeric.ok_01_012_a1
private theorem mean01_013 : core data01 dataPacked01 13 = true :=
  numericU013 Numeric.ok_01_013_a4 Numeric.ok_01_013_a3 Numeric.ok_01_013_a2 Numeric.ok_01_013_a1
private theorem mean01_014 : core data01 dataPacked01 14 = true :=
  numericU014 Numeric.ok_01_014_a4 Numeric.ok_01_014_a3 Numeric.ok_01_014_a2 Numeric.ok_01_014_a1
private theorem mean01_015 : core data01 dataPacked01 15 = true :=
  numericU015 Numeric.ok_01_015_a4 Numeric.ok_01_015_a3 Numeric.ok_01_015_a2 Numeric.ok_01_015_a1

theorem spanE01V008 : Segment data01 dataPacked01 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean01_008)
  (single mean01_009))
  (join 10 1 1
  (single mean01_010)
  (single mean01_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean01_012)
  (single mean01_013))
  (join 14 1 1
  (single mean01_014)
  (single mean01_015))))

private theorem mean01_016 : core data01 dataPacked01 16 = true :=
  numericU016 Numeric.ok_01_016_a4 Numeric.ok_01_016_a3 Numeric.ok_01_016_a2 Numeric.ok_01_016_a1
private theorem mean01_017 : core data01 dataPacked01 17 = true :=
  numericU017 Numeric.ok_01_017_a4 Numeric.ok_01_017_a3 Numeric.ok_01_017_a2 Numeric.ok_01_017_a1
private theorem mean01_018 : core data01 dataPacked01 18 = true :=
  numericU018 Numeric.ok_01_018_a4 Numeric.ok_01_018_a3 Numeric.ok_01_018_a2 Numeric.ok_01_018_a1
private theorem mean01_019 : core data01 dataPacked01 19 = true :=
  numericU019 Numeric.ok_01_019_a4 Numeric.ok_01_019_a3 Numeric.ok_01_019_a2 Numeric.ok_01_019_a1
private theorem mean01_020 : core data01 dataPacked01 20 = true :=
  numericU020 Numeric.ok_01_020_a4 Numeric.ok_01_020_a3 Numeric.ok_01_020_a2 Numeric.ok_01_020_a1
private theorem mean01_021 : core data01 dataPacked01 21 = true :=
  numericU021 Numeric.ok_01_021_a4 Numeric.ok_01_021_a3 Numeric.ok_01_021_a2 Numeric.ok_01_021_a1
private theorem mean01_022 : core data01 dataPacked01 22 = true :=
  numericU022 Numeric.ok_01_022_a4 Numeric.ok_01_022_a3 Numeric.ok_01_022_a2 Numeric.ok_01_022_a1
private theorem mean01_023 : core data01 dataPacked01 23 = true :=
  numericU023 Numeric.ok_01_023_a4 Numeric.ok_01_023_a3 Numeric.ok_01_023_a2 Numeric.ok_01_023_a1

theorem spanE01V016 : Segment data01 dataPacked01 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean01_016)
  (single mean01_017))
  (join 18 1 1
  (single mean01_018)
  (single mean01_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean01_020)
  (single mean01_021))
  (join 22 1 1
  (single mean01_022)
  (single mean01_023))))

private theorem mean01_024 : core data01 dataPacked01 24 = true :=
  numericU024 Numeric.ok_01_024_a4 Numeric.ok_01_024_a3 Numeric.ok_01_024_a2 Numeric.ok_01_024_a1
private theorem mean01_025 : core data01 dataPacked01 25 = true :=
  numericU025 Numeric.ok_01_025_a4 Numeric.ok_01_025_a3 Numeric.ok_01_025_a2 Numeric.ok_01_025_a1
private theorem mean01_026 : core data01 dataPacked01 26 = true :=
  numericU026 Numeric.ok_01_026_a4 Numeric.ok_01_026_a3 Numeric.ok_01_026_a2 Numeric.ok_01_026_a1
private theorem mean01_027 : core data01 dataPacked01 27 = true :=
  numericU027 Numeric.ok_01_027_a4 Numeric.ok_01_027_a3 Numeric.ok_01_027_a2 Numeric.ok_01_027_a1
private theorem mean01_028 : core data01 dataPacked01 28 = true :=
  numericU028 Numeric.ok_01_028_a4 Numeric.ok_01_028_a3 Numeric.ok_01_028_a2 Numeric.ok_01_028_a1
private theorem mean01_029 : core data01 dataPacked01 29 = true :=
  numericU029 Numeric.ok_01_029_a4 Numeric.ok_01_029_a3 Numeric.ok_01_029_a2 Numeric.ok_01_029_a1
private theorem mean01_030 : core data01 dataPacked01 30 = true :=
  numericU030 Numeric.ok_01_030_a4 Numeric.ok_01_030_a3 Numeric.ok_01_030_a2 Numeric.ok_01_030_a1
private theorem mean01_031 : core data01 dataPacked01 31 = true :=
  numericU031 Numeric.ok_01_031_a4 Numeric.ok_01_031_a3 Numeric.ok_01_031_a2 Numeric.ok_01_031_a1

theorem spanE01V024 : Segment data01 dataPacked01 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean01_024)
  (single mean01_025))
  (join 26 1 1
  (single mean01_026)
  (single mean01_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean01_028)
  (single mean01_029))
  (join 30 1 1
  (single mean01_030)
  (single mean01_031))))

private theorem mean01_032 : core data01 dataPacked01 32 = true :=
  numericU032 Numeric.ok_01_032_a4 Numeric.ok_01_032_a3 Numeric.ok_01_032_a2 Numeric.ok_01_032_a1
private theorem mean01_033 : core data01 dataPacked01 33 = true :=
  numericU033 Numeric.ok_01_033_a4 Numeric.ok_01_033_a3 Numeric.ok_01_033_a2 Numeric.ok_01_033_a1
private theorem mean01_034 : core data01 dataPacked01 34 = true :=
  numericU034 Numeric.ok_01_034_a4 Numeric.ok_01_034_a3 Numeric.ok_01_034_a2 Numeric.ok_01_034_a1
private theorem mean01_035 : core data01 dataPacked01 35 = true :=
  numericU035 Numeric.ok_01_035_a4 Numeric.ok_01_035_a3 Numeric.ok_01_035_a2 Numeric.ok_01_035_a1
private theorem mean01_036 : core data01 dataPacked01 36 = true :=
  numericU036 Numeric.ok_01_036_a4 Numeric.ok_01_036_a3 Numeric.ok_01_036_a2 Numeric.ok_01_036_a1
private theorem mean01_037 : core data01 dataPacked01 37 = true :=
  numericU037 Numeric.ok_01_037_a4 Numeric.ok_01_037_a3 Numeric.ok_01_037_a2 Numeric.ok_01_037_a1
private theorem mean01_038 : core data01 dataPacked01 38 = true :=
  numericU038 Numeric.ok_01_038_a4 Numeric.ok_01_038_a3 Numeric.ok_01_038_a2 Numeric.ok_01_038_a1
private theorem mean01_039 : core data01 dataPacked01 39 = true :=
  numericU039 Numeric.ok_01_039_a4 Numeric.ok_01_039_a3 Numeric.ok_01_039_a2 Numeric.ok_01_039_a1

theorem spanE01V032 : Segment data01 dataPacked01 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean01_032)
  (single mean01_033))
  (join 34 1 1
  (single mean01_034)
  (single mean01_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean01_036)
  (single mean01_037))
  (join 38 1 1
  (single mean01_038)
  (single mean01_039))))

private theorem mean01_040 : core data01 dataPacked01 40 = true :=
  numericU040 Numeric.ok_01_040_a4 Numeric.ok_01_040_a3 Numeric.ok_01_040_a2 Numeric.ok_01_040_a1
private theorem mean01_041 : core data01 dataPacked01 41 = true :=
  numericU041 Numeric.ok_01_041_a4 Numeric.ok_01_041_a3 Numeric.ok_01_041_a2 Numeric.ok_01_041_a1
private theorem mean01_042 : core data01 dataPacked01 42 = true :=
  numericU042 Numeric.ok_01_042_a4 Numeric.ok_01_042_a3 Numeric.ok_01_042_a2 Numeric.ok_01_042_a1
private theorem mean01_043 : core data01 dataPacked01 43 = true :=
  numericU043 Numeric.ok_01_043_a4 Numeric.ok_01_043_a3 Numeric.ok_01_043_a2 Numeric.ok_01_043_a1
private theorem mean01_044 : core data01 dataPacked01 44 = true :=
  numericU044 Numeric.ok_01_044_a4 Numeric.ok_01_044_a3 Numeric.ok_01_044_a2 Numeric.ok_01_044_a1
private theorem mean01_045 : core data01 dataPacked01 45 = true :=
  numericU045 Numeric.ok_01_045_a4 Numeric.ok_01_045_a3 Numeric.ok_01_045_a2 Numeric.ok_01_045_a1
private theorem mean01_046 : core data01 dataPacked01 46 = true :=
  numericU046 Numeric.ok_01_046_a4 Numeric.ok_01_046_a3 Numeric.ok_01_046_a2 Numeric.ok_01_046_a1
private theorem mean01_047 : core data01 dataPacked01 47 = true :=
  numericU047 Numeric.ok_01_047_a4 Numeric.ok_01_047_a3 Numeric.ok_01_047_a2 Numeric.ok_01_047_a1

theorem spanE01V040 : Segment data01 dataPacked01 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean01_040)
  (single mean01_041))
  (join 42 1 1
  (single mean01_042)
  (single mean01_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean01_044)
  (single mean01_045))
  (join 46 1 1
  (single mean01_046)
  (single mean01_047))))

private theorem mean01_048 : core data01 dataPacked01 48 = true :=
  numericU048 Numeric.ok_01_048_a4 Numeric.ok_01_048_a3 Numeric.ok_01_048_a2 Numeric.ok_01_048_a1
private theorem mean01_049 : core data01 dataPacked01 49 = true :=
  numericU049 Numeric.ok_01_049_a4 Numeric.ok_01_049_a3 Numeric.ok_01_049_a2 Numeric.ok_01_049_a1
private theorem mean01_050 : core data01 dataPacked01 50 = true :=
  numericU050 Numeric.ok_01_050_a4 Numeric.ok_01_050_a3 Numeric.ok_01_050_a2 Numeric.ok_01_050_a1
private theorem mean01_051 : core data01 dataPacked01 51 = true :=
  numericU051 Numeric.ok_01_051_a4 Numeric.ok_01_051_a3 Numeric.ok_01_051_a2 Numeric.ok_01_051_a1
private theorem mean01_052 : core data01 dataPacked01 52 = true :=
  numericU052 Numeric.ok_01_052_a4 Numeric.ok_01_052_a3 Numeric.ok_01_052_a2 Numeric.ok_01_052_a1
private theorem mean01_053 : core data01 dataPacked01 53 = true :=
  numericU053 Numeric.ok_01_053_a4 Numeric.ok_01_053_a3 Numeric.ok_01_053_a2 Numeric.ok_01_053_a1
private theorem mean01_054 : core data01 dataPacked01 54 = true :=
  numericU054 Numeric.ok_01_054_a4 Numeric.ok_01_054_a3 Numeric.ok_01_054_a2 Numeric.ok_01_054_a1
private theorem mean01_055 : core data01 dataPacked01 55 = true :=
  numericU055 Numeric.ok_01_055_a4 Numeric.ok_01_055_a3 Numeric.ok_01_055_a2 Numeric.ok_01_055_a1

theorem spanE01V048 : Segment data01 dataPacked01 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean01_048)
  (single mean01_049))
  (join 50 1 1
  (single mean01_050)
  (single mean01_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean01_052)
  (single mean01_053))
  (join 54 1 1
  (single mean01_054)
  (single mean01_055))))

private theorem mean01_056 : core data01 dataPacked01 56 = true :=
  numericU056 Numeric.ok_01_056_a4 Numeric.ok_01_056_a3 Numeric.ok_01_056_a2 Numeric.ok_01_056_a1
private theorem mean01_057 : core data01 dataPacked01 57 = true :=
  numericU057 Numeric.ok_01_057_a4 Numeric.ok_01_057_a3 Numeric.ok_01_057_a2 Numeric.ok_01_057_a1
private theorem mean01_058 : core data01 dataPacked01 58 = true :=
  numericU058 Numeric.ok_01_058_a4 Numeric.ok_01_058_a3 Numeric.ok_01_058_a2 Numeric.ok_01_058_a1
private theorem mean01_059 : core data01 dataPacked01 59 = true :=
  numericU059 Numeric.ok_01_059_a4 Numeric.ok_01_059_a3 Numeric.ok_01_059_a2 Numeric.ok_01_059_a1
private theorem mean01_060 : core data01 dataPacked01 60 = true :=
  numericU060 Numeric.ok_01_060_a4 Numeric.ok_01_060_a3 Numeric.ok_01_060_a2 Numeric.ok_01_060_a1
private theorem mean01_061 : core data01 dataPacked01 61 = true :=
  numericU061 Numeric.ok_01_061_a4 Numeric.ok_01_061_a3 Numeric.ok_01_061_a2 Numeric.ok_01_061_a1
private theorem mean01_062 : core data01 dataPacked01 62 = true :=
  numericU062 Numeric.ok_01_062_a4 Numeric.ok_01_062_a3 Numeric.ok_01_062_a2 Numeric.ok_01_062_a1
private theorem mean01_063 : core data01 dataPacked01 63 = true :=
  numericU063 Numeric.ok_01_063_a4 Numeric.ok_01_063_a3 Numeric.ok_01_063_a2 Numeric.ok_01_063_a1

theorem spanE01V056 : Segment data01 dataPacked01 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean01_056)
  (single mean01_057))
  (join 58 1 1
  (single mean01_058)
  (single mean01_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean01_060)
  (single mean01_061))
  (join 62 1 1
  (single mean01_062)
  (single mean01_063))))

private theorem mean01_064 : core data01 dataPacked01 64 = true :=
  numericU064 Numeric.ok_01_064_a4 Numeric.ok_01_064_a3 Numeric.ok_01_064_a2 Numeric.ok_01_064_a1
private theorem mean01_065 : core data01 dataPacked01 65 = true :=
  numericU065 Numeric.ok_01_065_a4 Numeric.ok_01_065_a3 Numeric.ok_01_065_a2 Numeric.ok_01_065_a1
private theorem mean01_066 : core data01 dataPacked01 66 = true :=
  numericU066 Numeric.ok_01_066_a4 Numeric.ok_01_066_a3 Numeric.ok_01_066_a2 Numeric.ok_01_066_a1
private theorem mean01_067 : core data01 dataPacked01 67 = true :=
  numericU067 Numeric.ok_01_067_a4 Numeric.ok_01_067_a3 Numeric.ok_01_067_a2 Numeric.ok_01_067_a1
private theorem mean01_068 : core data01 dataPacked01 68 = true :=
  numericU068 Numeric.ok_01_068_a4 Numeric.ok_01_068_a3 Numeric.ok_01_068_a2 Numeric.ok_01_068_a1
private theorem mean01_069 : core data01 dataPacked01 69 = true :=
  numericU069 Numeric.ok_01_069_a4 Numeric.ok_01_069_a3 Numeric.ok_01_069_a2 Numeric.ok_01_069_a1
private theorem mean01_070 : core data01 dataPacked01 70 = true :=
  numericU070 Numeric.ok_01_070_a4 Numeric.ok_01_070_a3 Numeric.ok_01_070_a2 Numeric.ok_01_070_a1
private theorem mean01_071 : core data01 dataPacked01 71 = true :=
  numericU071 Numeric.ok_01_071_a4 Numeric.ok_01_071_a3 Numeric.ok_01_071_a2 Numeric.ok_01_071_a1

theorem spanE01V064 : Segment data01 dataPacked01 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean01_064)
  (single mean01_065))
  (join 66 1 1
  (single mean01_066)
  (single mean01_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean01_068)
  (single mean01_069))
  (join 70 1 1
  (single mean01_070)
  (single mean01_071))))

private theorem mean01_072 : core data01 dataPacked01 72 = true :=
  numericU072 Numeric.ok_01_072_a4 Numeric.ok_01_072_a3 Numeric.ok_01_072_a2 Numeric.ok_01_072_a1
private theorem mean01_073 : core data01 dataPacked01 73 = true :=
  numericU073 Numeric.ok_01_073_a4 Numeric.ok_01_073_a3 Numeric.ok_01_073_a2 Numeric.ok_01_073_a1
private theorem mean01_074 : core data01 dataPacked01 74 = true :=
  numericU074 Numeric.ok_01_074_a4 Numeric.ok_01_074_a3 Numeric.ok_01_074_a2 Numeric.ok_01_074_a1
private theorem mean01_075 : core data01 dataPacked01 75 = true :=
  numericU075 Numeric.ok_01_075_a4 Numeric.ok_01_075_a3 Numeric.ok_01_075_a2 Numeric.ok_01_075_a1
private theorem mean01_076 : core data01 dataPacked01 76 = true :=
  numericU076 Numeric.ok_01_076_a4 Numeric.ok_01_076_a3 Numeric.ok_01_076_a2 Numeric.ok_01_076_a1
private theorem mean01_077 : core data01 dataPacked01 77 = true :=
  numericU077 Numeric.ok_01_077_a4 Numeric.ok_01_077_a3 Numeric.ok_01_077_a2 Numeric.ok_01_077_a1
private theorem mean01_078 : core data01 dataPacked01 78 = true :=
  numericU078 Numeric.ok_01_078_a4 Numeric.ok_01_078_a3 Numeric.ok_01_078_a2 Numeric.ok_01_078_a1
private theorem mean01_079 : core data01 dataPacked01 79 = true :=
  numericU079 Numeric.ok_01_079_a4 Numeric.ok_01_079_a3 Numeric.ok_01_079_a2 Numeric.ok_01_079_a1

theorem spanE01V072 : Segment data01 dataPacked01 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean01_072)
  (single mean01_073))
  (join 74 1 1
  (single mean01_074)
  (single mean01_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean01_076)
  (single mean01_077))
  (join 78 1 1
  (single mean01_078)
  (single mean01_079))))

private theorem mean01_080 : core data01 dataPacked01 80 = true :=
  numericU080 Numeric.ok_01_080_a4 Numeric.ok_01_080_a3 Numeric.ok_01_080_a2 Numeric.ok_01_080_a1
private theorem mean01_081 : core data01 dataPacked01 81 = true :=
  numericU081 Numeric.ok_01_081_a4 Numeric.ok_01_081_a3 Numeric.ok_01_081_a2 Numeric.ok_01_081_a1
private theorem mean01_082 : core data01 dataPacked01 82 = true :=
  numericU082 Numeric.ok_01_082_a4 Numeric.ok_01_082_a3 Numeric.ok_01_082_a2 Numeric.ok_01_082_a1
private theorem mean01_083 : core data01 dataPacked01 83 = true :=
  numericU083 Numeric.ok_01_083_a4 Numeric.ok_01_083_a3 Numeric.ok_01_083_a2 Numeric.ok_01_083_a1
private theorem mean01_084 : core data01 dataPacked01 84 = true :=
  numericU084 Numeric.ok_01_084_a4 Numeric.ok_01_084_a3 Numeric.ok_01_084_a2 Numeric.ok_01_084_a1
private theorem mean01_085 : core data01 dataPacked01 85 = true :=
  numericU085 Numeric.ok_01_085_a4 Numeric.ok_01_085_a3 Numeric.ok_01_085_a2 Numeric.ok_01_085_a1
private theorem mean01_086 : core data01 dataPacked01 86 = true :=
  numericU086 Numeric.ok_01_086_a4 Numeric.ok_01_086_a3 Numeric.ok_01_086_a2 Numeric.ok_01_086_a1
private theorem mean01_087 : core data01 dataPacked01 87 = true :=
  numericU087 Numeric.ok_01_087_a4 Numeric.ok_01_087_a3 Numeric.ok_01_087_a2 Numeric.ok_01_087_a1

theorem spanE01V080 : Segment data01 dataPacked01 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean01_080)
  (single mean01_081))
  (join 82 1 1
  (single mean01_082)
  (single mean01_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean01_084)
  (single mean01_085))
  (join 86 1 1
  (single mean01_086)
  (single mean01_087))))

private theorem mean01_088 : core data01 dataPacked01 88 = true :=
  numericU088 Numeric.ok_01_088_a4 Numeric.ok_01_088_a3 Numeric.ok_01_088_a2 Numeric.ok_01_088_a1
private theorem mean01_089 : core data01 dataPacked01 89 = true :=
  numericU089 Numeric.ok_01_089_a4 Numeric.ok_01_089_a3 Numeric.ok_01_089_a2 Numeric.ok_01_089_a1
private theorem mean01_090 : core data01 dataPacked01 90 = true :=
  numericU090 Numeric.ok_01_090_a4 Numeric.ok_01_090_a3 Numeric.ok_01_090_a2 Numeric.ok_01_090_a1
private theorem mean01_091 : core data01 dataPacked01 91 = true :=
  numericU091 Numeric.ok_01_091_a4 Numeric.ok_01_091_a3 Numeric.ok_01_091_a2 Numeric.ok_01_091_a1
private theorem mean01_092 : core data01 dataPacked01 92 = true :=
  numericU092 Numeric.ok_01_092_a4 Numeric.ok_01_092_a3 Numeric.ok_01_092_a2 Numeric.ok_01_092_a1
private theorem mean01_093 : core data01 dataPacked01 93 = true :=
  numericU093 Numeric.ok_01_093_a4 Numeric.ok_01_093_a3 Numeric.ok_01_093_a2 Numeric.ok_01_093_a1
private theorem mean01_094 : core data01 dataPacked01 94 = true :=
  numericU094 Numeric.ok_01_094_a4 Numeric.ok_01_094_a3 Numeric.ok_01_094_a2 Numeric.ok_01_094_a1
private theorem mean01_095 : core data01 dataPacked01 95 = true :=
  numericU095 Numeric.ok_01_095_a4 Numeric.ok_01_095_a3 Numeric.ok_01_095_a2 Numeric.ok_01_095_a1

theorem spanE01V088 : Segment data01 dataPacked01 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean01_088)
  (single mean01_089))
  (join 90 1 1
  (single mean01_090)
  (single mean01_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean01_092)
  (single mean01_093))
  (join 94 1 1
  (single mean01_094)
  (single mean01_095))))

private theorem mean01_096 : core data01 dataPacked01 96 = true :=
  numericU096 Numeric.ok_01_096_a4 Numeric.ok_01_096_a3 Numeric.ok_01_096_a2 Numeric.ok_01_096_a1
private theorem mean01_097 : core data01 dataPacked01 97 = true :=
  numericU097 Numeric.ok_01_097_a4 Numeric.ok_01_097_a3 Numeric.ok_01_097_a2 Numeric.ok_01_097_a1
private theorem mean01_098 : core data01 dataPacked01 98 = true :=
  numericU098 Numeric.ok_01_098_a4 Numeric.ok_01_098_a3 Numeric.ok_01_098_a2 Numeric.ok_01_098_a1
private theorem mean01_099 : core data01 dataPacked01 99 = true :=
  numericU099 Numeric.ok_01_099_a4 Numeric.ok_01_099_a3 Numeric.ok_01_099_a2 Numeric.ok_01_099_a1
private theorem mean01_100 : core data01 dataPacked01 100 = true :=
  numericU100 Numeric.ok_01_100_a4 Numeric.ok_01_100_a3 Numeric.ok_01_100_a2 Numeric.ok_01_100_b4 Numeric.ok_01_100_b3 Numeric.ok_01_100_b2
private theorem mean01_101 : core data01 dataPacked01 101 = true :=
  numericU101 Numeric.ok_01_101_a4 Numeric.ok_01_101_a3 Numeric.ok_01_101_a2 Numeric.ok_01_101_b4 Numeric.ok_01_101_b3 Numeric.ok_01_101_b2
private theorem mean01_102 : core data01 dataPacked01 102 = true :=
  numericU102 Numeric.ok_01_102_a4 Numeric.ok_01_102_a3 Numeric.ok_01_102_a2 Numeric.ok_01_102_b4 Numeric.ok_01_102_b3 Numeric.ok_01_102_b2
private theorem mean01_103 : core data01 dataPacked01 103 = true :=
  numericU103 Numeric.ok_01_103_a4 Numeric.ok_01_103_a3 Numeric.ok_01_103_a2 Numeric.ok_01_103_b4 Numeric.ok_01_103_b3 Numeric.ok_01_103_b2

theorem spanE01V096 : Segment data01 dataPacked01 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean01_096)
  (single mean01_097))
  (join 98 1 1
  (single mean01_098)
  (single mean01_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean01_100)
  (single mean01_101))
  (join 102 1 1
  (single mean01_102)
  (single mean01_103))))

private theorem mean01_104 : core data01 dataPacked01 104 = true :=
  numericU104 Numeric.ok_01_104_a4 Numeric.ok_01_104_a3 Numeric.ok_01_104_a2 Numeric.ok_01_104_b4 Numeric.ok_01_104_b3 Numeric.ok_01_104_b2
private theorem mean01_105 : core data01 dataPacked01 105 = true :=
  numericU105 Numeric.ok_01_105_a4 Numeric.ok_01_105_a3 Numeric.ok_01_105_a2 Numeric.ok_01_105_b4 Numeric.ok_01_105_b3 Numeric.ok_01_105_b2
private theorem mean01_106 : core data01 dataPacked01 106 = true :=
  numericU106 Numeric.ok_01_106_a4 Numeric.ok_01_106_a3 Numeric.ok_01_106_a2 Numeric.ok_01_106_b4 Numeric.ok_01_106_b3 Numeric.ok_01_106_b2
private theorem mean01_107 : core data01 dataPacked01 107 = true :=
  numericU107 Numeric.ok_01_107_a4 Numeric.ok_01_107_a3 Numeric.ok_01_107_a2 Numeric.ok_01_107_b4 Numeric.ok_01_107_b3 Numeric.ok_01_107_b2
private theorem mean01_108 : core data01 dataPacked01 108 = true :=
  numericU108 Numeric.ok_01_108_a4 Numeric.ok_01_108_a3 Numeric.ok_01_108_a2 Numeric.ok_01_108_b4 Numeric.ok_01_108_b3 Numeric.ok_01_108_b2
private theorem mean01_109 : core data01 dataPacked01 109 = true :=
  numericU109 Numeric.ok_01_109_a4 Numeric.ok_01_109_a3 Numeric.ok_01_109_a2 Numeric.ok_01_109_b4 Numeric.ok_01_109_b3 Numeric.ok_01_109_b2
private theorem mean01_110 : core data01 dataPacked01 110 = true :=
  numericU110 Numeric.ok_01_110_a4 Numeric.ok_01_110_a3 Numeric.ok_01_110_a2 Numeric.ok_01_110_b4 Numeric.ok_01_110_b3 Numeric.ok_01_110_b2
private theorem mean01_111 : core data01 dataPacked01 111 = true :=
  numericU111 Numeric.ok_01_111_a4 Numeric.ok_01_111_a3 Numeric.ok_01_111_a2 Numeric.ok_01_111_b4 Numeric.ok_01_111_b3 Numeric.ok_01_111_b2

theorem spanE01V104 : Segment data01 dataPacked01 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean01_104)
  (single mean01_105))
  (join 106 1 1
  (single mean01_106)
  (single mean01_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean01_108)
  (single mean01_109))
  (join 110 1 1
  (single mean01_110)
  (single mean01_111))))

private theorem mean01_112 : core data01 dataPacked01 112 = true :=
  numericU112 Numeric.ok_01_112_a4 Numeric.ok_01_112_a3 Numeric.ok_01_112_a2 Numeric.ok_01_112_b4 Numeric.ok_01_112_b3 Numeric.ok_01_112_b2
private theorem mean01_113 : core data01 dataPacked01 113 = true :=
  numericU113 Numeric.ok_01_113_a4 Numeric.ok_01_113_a3 Numeric.ok_01_113_a2 Numeric.ok_01_113_b4 Numeric.ok_01_113_b3 Numeric.ok_01_113_b2
private theorem mean01_114 : core data01 dataPacked01 114 = true :=
  numericU114 Numeric.ok_01_114_a4 Numeric.ok_01_114_a3 Numeric.ok_01_114_a2 Numeric.ok_01_114_b4 Numeric.ok_01_114_b3 Numeric.ok_01_114_b2
private theorem mean01_115 : core data01 dataPacked01 115 = true :=
  numericU115 Numeric.ok_01_115_a4 Numeric.ok_01_115_a3 Numeric.ok_01_115_a2 Numeric.ok_01_115_b4 Numeric.ok_01_115_b3 Numeric.ok_01_115_b2
private theorem mean01_116 : core data01 dataPacked01 116 = true :=
  numericU116 Numeric.ok_01_116_a4 Numeric.ok_01_116_a3 Numeric.ok_01_116_a2 Numeric.ok_01_116_b4 Numeric.ok_01_116_b3 Numeric.ok_01_116_b2
private theorem mean01_117 : core data01 dataPacked01 117 = true :=
  numericU117 Numeric.ok_01_117_a4 Numeric.ok_01_117_a3 Numeric.ok_01_117_a2 Numeric.ok_01_117_b4 Numeric.ok_01_117_b3 Numeric.ok_01_117_b2
private theorem mean01_118 : core data01 dataPacked01 118 = true :=
  numericU118 Numeric.ok_01_118_a4 Numeric.ok_01_118_a3 Numeric.ok_01_118_a2 Numeric.ok_01_118_b4 Numeric.ok_01_118_b3 Numeric.ok_01_118_b2
private theorem mean01_119 : core data01 dataPacked01 119 = true :=
  numericU119 Numeric.ok_01_119_a4 Numeric.ok_01_119_a3 Numeric.ok_01_119_a2 Numeric.ok_01_119_b4 Numeric.ok_01_119_b3 Numeric.ok_01_119_b2

theorem spanE01V112 : Segment data01 dataPacked01 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean01_112)
  (single mean01_113))
  (join 114 1 1
  (single mean01_114)
  (single mean01_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean01_116)
  (single mean01_117))
  (join 118 1 1
  (single mean01_118)
  (single mean01_119))))

private theorem mean01_120 : core data01 dataPacked01 120 = true :=
  numericU120 Numeric.ok_01_120_a4 Numeric.ok_01_120_a3 Numeric.ok_01_120_a2 Numeric.ok_01_120_b4 Numeric.ok_01_120_b3 Numeric.ok_01_120_b2
private theorem mean01_121 : core data01 dataPacked01 121 = true :=
  numericU121 Numeric.ok_01_121_a4 Numeric.ok_01_121_a3 Numeric.ok_01_121_a2 Numeric.ok_01_121_b4 Numeric.ok_01_121_b3 Numeric.ok_01_121_b2
private theorem mean01_122 : core data01 dataPacked01 122 = true :=
  numericU122 Numeric.ok_01_122_a4 Numeric.ok_01_122_a3 Numeric.ok_01_122_a2 Numeric.ok_01_122_b4 Numeric.ok_01_122_b3 Numeric.ok_01_122_b2
private theorem mean01_123 : core data01 dataPacked01 123 = true :=
  numericU123 Numeric.ok_01_123_a4 Numeric.ok_01_123_a3 Numeric.ok_01_123_a2 Numeric.ok_01_123_b4 Numeric.ok_01_123_b3 Numeric.ok_01_123_b2
private theorem mean01_124 : core data01 dataPacked01 124 = true :=
  numericU124 Numeric.ok_01_124_a4 Numeric.ok_01_124_a3 Numeric.ok_01_124_a2 Numeric.ok_01_124_b4 Numeric.ok_01_124_b3 Numeric.ok_01_124_b2
private theorem mean01_125 : core data01 dataPacked01 125 = true :=
  numericU125 Numeric.ok_01_125_a4 Numeric.ok_01_125_a3 Numeric.ok_01_125_a2 Numeric.ok_01_125_b4 Numeric.ok_01_125_b3 Numeric.ok_01_125_b2
private theorem mean01_126 : core data01 dataPacked01 126 = true :=
  numericU126 Numeric.ok_01_126_a4 Numeric.ok_01_126_a3 Numeric.ok_01_126_a2 Numeric.ok_01_126_b4 Numeric.ok_01_126_b3 Numeric.ok_01_126_b2
private theorem mean01_127 : core data01 dataPacked01 127 = true :=
  numericU127 Numeric.ok_01_127_a4 Numeric.ok_01_127_a3 Numeric.ok_01_127_a2 Numeric.ok_01_127_b4 Numeric.ok_01_127_b3 Numeric.ok_01_127_b2

theorem spanE01V120 : Segment data01 dataPacked01 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean01_120)
  (single mean01_121))
  (join 122 1 1
  (single mean01_122)
  (single mean01_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean01_124)
  (single mean01_125))
  (join 126 1 1
  (single mean01_126)
  (single mean01_127))))


end Reservations.Exterior.CertKernel.Ultra
