import Reservations.UltraData15
import Reservations.TestU000
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E15V000
import Reservations.Numeric.E15V008
import Reservations.Numeric.E15V016
import Reservations.Numeric.E15V024
import Reservations.Numeric.E15V032
import Reservations.Numeric.E15V040
import Reservations.Numeric.E15V048
import Reservations.Numeric.E15V056
import Reservations.Numeric.E15V064
import Reservations.Numeric.E15V072
import Reservations.Numeric.E15V080
import Reservations.Numeric.E15V088
import Reservations.Numeric.E15V096
import Reservations.Numeric.E15V104
import Reservations.Numeric.E15V112
import Reservations.Numeric.E15V120
import Reservations.Numeric.E15V128
import Reservations.Numeric.E15V136
import Reservations.Numeric.E15V144
import Reservations.Numeric.E15V152
import Reservations.Numeric.E15V160
import Reservations.Numeric.E15V168

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean15_000 : core data15 dataPacked15 0 = true :=
  numericU000 Numeric.ok_15_000_a4 Numeric.ok_15_000_a3 Numeric.ok_15_000_a2 Numeric.ok_15_000_a1
private theorem mean15_001 : core data15 dataPacked15 1 = true :=
  numericU001 Numeric.ok_15_001_a4 Numeric.ok_15_001_a3 Numeric.ok_15_001_a2 Numeric.ok_15_001_a1
private theorem mean15_002 : core data15 dataPacked15 2 = true :=
  numericU002 Numeric.ok_15_002_a4 Numeric.ok_15_002_a3 Numeric.ok_15_002_a2 Numeric.ok_15_002_a1
private theorem mean15_003 : core data15 dataPacked15 3 = true :=
  numericU003 Numeric.ok_15_003_a4 Numeric.ok_15_003_a3 Numeric.ok_15_003_a2 Numeric.ok_15_003_a1
private theorem mean15_004 : core data15 dataPacked15 4 = true :=
  numericU004 Numeric.ok_15_004_a4 Numeric.ok_15_004_a3 Numeric.ok_15_004_a2 Numeric.ok_15_004_a1
private theorem mean15_005 : core data15 dataPacked15 5 = true :=
  numericU005 Numeric.ok_15_005_a4 Numeric.ok_15_005_a3 Numeric.ok_15_005_a2 Numeric.ok_15_005_a1
private theorem mean15_006 : core data15 dataPacked15 6 = true :=
  numericU006 Numeric.ok_15_006_a4 Numeric.ok_15_006_a3 Numeric.ok_15_006_a2 Numeric.ok_15_006_a1
private theorem mean15_007 : core data15 dataPacked15 7 = true :=
  numericU007 Numeric.ok_15_007_a4 Numeric.ok_15_007_a3 Numeric.ok_15_007_a2 Numeric.ok_15_007_a1

theorem spanE15V000 : Segment data15 dataPacked15 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean15_000)
  (single mean15_001))
  (join 2 1 1
  (single mean15_002)
  (single mean15_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean15_004)
  (single mean15_005))
  (join 6 1 1
  (single mean15_006)
  (single mean15_007))))

private theorem mean15_008 : core data15 dataPacked15 8 = true :=
  numericU008 Numeric.ok_15_008_a4 Numeric.ok_15_008_a3 Numeric.ok_15_008_a2 Numeric.ok_15_008_a1
private theorem mean15_009 : core data15 dataPacked15 9 = true :=
  numericU009 Numeric.ok_15_009_a4 Numeric.ok_15_009_a3 Numeric.ok_15_009_a2 Numeric.ok_15_009_a1
private theorem mean15_010 : core data15 dataPacked15 10 = true :=
  numericU010 Numeric.ok_15_010_a4 Numeric.ok_15_010_a3 Numeric.ok_15_010_a2 Numeric.ok_15_010_a1
private theorem mean15_011 : core data15 dataPacked15 11 = true :=
  numericU011 Numeric.ok_15_011_a4 Numeric.ok_15_011_a3 Numeric.ok_15_011_a2 Numeric.ok_15_011_a1
private theorem mean15_012 : core data15 dataPacked15 12 = true :=
  numericU012 Numeric.ok_15_012_a4 Numeric.ok_15_012_a3 Numeric.ok_15_012_a2 Numeric.ok_15_012_a1
private theorem mean15_013 : core data15 dataPacked15 13 = true :=
  numericU013 Numeric.ok_15_013_a4 Numeric.ok_15_013_a3 Numeric.ok_15_013_a2 Numeric.ok_15_013_a1
private theorem mean15_014 : core data15 dataPacked15 14 = true :=
  numericU014 Numeric.ok_15_014_a4 Numeric.ok_15_014_a3 Numeric.ok_15_014_a2 Numeric.ok_15_014_a1
private theorem mean15_015 : core data15 dataPacked15 15 = true :=
  numericU015 Numeric.ok_15_015_a4 Numeric.ok_15_015_a3 Numeric.ok_15_015_a2 Numeric.ok_15_015_a1

theorem spanE15V008 : Segment data15 dataPacked15 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean15_008)
  (single mean15_009))
  (join 10 1 1
  (single mean15_010)
  (single mean15_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean15_012)
  (single mean15_013))
  (join 14 1 1
  (single mean15_014)
  (single mean15_015))))

private theorem mean15_016 : core data15 dataPacked15 16 = true :=
  numericU016 Numeric.ok_15_016_a4 Numeric.ok_15_016_a3 Numeric.ok_15_016_a2 Numeric.ok_15_016_a1
private theorem mean15_017 : core data15 dataPacked15 17 = true :=
  numericU017 Numeric.ok_15_017_a4 Numeric.ok_15_017_a3 Numeric.ok_15_017_a2 Numeric.ok_15_017_a1
private theorem mean15_018 : core data15 dataPacked15 18 = true :=
  numericU018 Numeric.ok_15_018_a4 Numeric.ok_15_018_a3 Numeric.ok_15_018_a2 Numeric.ok_15_018_a1
private theorem mean15_019 : core data15 dataPacked15 19 = true :=
  numericU019 Numeric.ok_15_019_a4 Numeric.ok_15_019_a3 Numeric.ok_15_019_a2 Numeric.ok_15_019_a1
private theorem mean15_020 : core data15 dataPacked15 20 = true :=
  numericU020 Numeric.ok_15_020_a4 Numeric.ok_15_020_a3 Numeric.ok_15_020_a2 Numeric.ok_15_020_a1
private theorem mean15_021 : core data15 dataPacked15 21 = true :=
  numericU021 Numeric.ok_15_021_a4 Numeric.ok_15_021_a3 Numeric.ok_15_021_a2 Numeric.ok_15_021_a1
private theorem mean15_022 : core data15 dataPacked15 22 = true :=
  numericU022 Numeric.ok_15_022_a4 Numeric.ok_15_022_a3 Numeric.ok_15_022_a2 Numeric.ok_15_022_a1
private theorem mean15_023 : core data15 dataPacked15 23 = true :=
  numericU023 Numeric.ok_15_023_a4 Numeric.ok_15_023_a3 Numeric.ok_15_023_a2 Numeric.ok_15_023_a1

theorem spanE15V016 : Segment data15 dataPacked15 16 8 :=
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

private theorem mean15_024 : core data15 dataPacked15 24 = true :=
  numericU024 Numeric.ok_15_024_a4 Numeric.ok_15_024_a3 Numeric.ok_15_024_a2 Numeric.ok_15_024_a1
private theorem mean15_025 : core data15 dataPacked15 25 = true :=
  numericU025 Numeric.ok_15_025_a4 Numeric.ok_15_025_a3 Numeric.ok_15_025_a2 Numeric.ok_15_025_a1
private theorem mean15_026 : core data15 dataPacked15 26 = true :=
  numericU026 Numeric.ok_15_026_a4 Numeric.ok_15_026_a3 Numeric.ok_15_026_a2 Numeric.ok_15_026_a1
private theorem mean15_027 : core data15 dataPacked15 27 = true :=
  numericU027 Numeric.ok_15_027_a4 Numeric.ok_15_027_a3 Numeric.ok_15_027_a2 Numeric.ok_15_027_a1
private theorem mean15_028 : core data15 dataPacked15 28 = true :=
  numericU028 Numeric.ok_15_028_a4 Numeric.ok_15_028_a3 Numeric.ok_15_028_a2 Numeric.ok_15_028_a1
private theorem mean15_029 : core data15 dataPacked15 29 = true :=
  numericU029 Numeric.ok_15_029_a4 Numeric.ok_15_029_a3 Numeric.ok_15_029_a2 Numeric.ok_15_029_a1
private theorem mean15_030 : core data15 dataPacked15 30 = true :=
  numericU030 Numeric.ok_15_030_a4 Numeric.ok_15_030_a3 Numeric.ok_15_030_a2 Numeric.ok_15_030_a1
private theorem mean15_031 : core data15 dataPacked15 31 = true :=
  numericU031 Numeric.ok_15_031_a4 Numeric.ok_15_031_a3 Numeric.ok_15_031_a2 Numeric.ok_15_031_a1

theorem spanE15V024 : Segment data15 dataPacked15 24 8 :=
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

private theorem mean15_032 : core data15 dataPacked15 32 = true :=
  numericU032 Numeric.ok_15_032_a4 Numeric.ok_15_032_a3 Numeric.ok_15_032_a2 Numeric.ok_15_032_a1
private theorem mean15_033 : core data15 dataPacked15 33 = true :=
  numericU033 Numeric.ok_15_033_a4 Numeric.ok_15_033_a3 Numeric.ok_15_033_a2 Numeric.ok_15_033_a1
private theorem mean15_034 : core data15 dataPacked15 34 = true :=
  numericU034 Numeric.ok_15_034_a4 Numeric.ok_15_034_a3 Numeric.ok_15_034_a2 Numeric.ok_15_034_a1
private theorem mean15_035 : core data15 dataPacked15 35 = true :=
  numericU035 Numeric.ok_15_035_a4 Numeric.ok_15_035_a3 Numeric.ok_15_035_a2 Numeric.ok_15_035_a1
private theorem mean15_036 : core data15 dataPacked15 36 = true :=
  numericU036 Numeric.ok_15_036_a4 Numeric.ok_15_036_a3 Numeric.ok_15_036_a2 Numeric.ok_15_036_a1
private theorem mean15_037 : core data15 dataPacked15 37 = true :=
  numericU037 Numeric.ok_15_037_a4 Numeric.ok_15_037_a3 Numeric.ok_15_037_a2 Numeric.ok_15_037_a1
private theorem mean15_038 : core data15 dataPacked15 38 = true :=
  numericU038 Numeric.ok_15_038_a4 Numeric.ok_15_038_a3 Numeric.ok_15_038_a2 Numeric.ok_15_038_a1
private theorem mean15_039 : core data15 dataPacked15 39 = true :=
  numericU039 Numeric.ok_15_039_a4 Numeric.ok_15_039_a3 Numeric.ok_15_039_a2 Numeric.ok_15_039_a1

theorem spanE15V032 : Segment data15 dataPacked15 32 8 :=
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

private theorem mean15_040 : core data15 dataPacked15 40 = true :=
  numericU040 Numeric.ok_15_040_a4 Numeric.ok_15_040_a3 Numeric.ok_15_040_a2 Numeric.ok_15_040_a1
private theorem mean15_041 : core data15 dataPacked15 41 = true :=
  numericU041 Numeric.ok_15_041_a4 Numeric.ok_15_041_a3 Numeric.ok_15_041_a2 Numeric.ok_15_041_a1
private theorem mean15_042 : core data15 dataPacked15 42 = true :=
  numericU042 Numeric.ok_15_042_a4 Numeric.ok_15_042_a3 Numeric.ok_15_042_a2 Numeric.ok_15_042_a1
private theorem mean15_043 : core data15 dataPacked15 43 = true :=
  numericU043 Numeric.ok_15_043_a4 Numeric.ok_15_043_a3 Numeric.ok_15_043_a2 Numeric.ok_15_043_a1
private theorem mean15_044 : core data15 dataPacked15 44 = true :=
  numericU044 Numeric.ok_15_044_a4 Numeric.ok_15_044_a3 Numeric.ok_15_044_a2 Numeric.ok_15_044_a1
private theorem mean15_045 : core data15 dataPacked15 45 = true :=
  numericU045 Numeric.ok_15_045_a4 Numeric.ok_15_045_a3 Numeric.ok_15_045_a2 Numeric.ok_15_045_a1
private theorem mean15_046 : core data15 dataPacked15 46 = true :=
  numericU046 Numeric.ok_15_046_a4 Numeric.ok_15_046_a3 Numeric.ok_15_046_a2 Numeric.ok_15_046_a1
private theorem mean15_047 : core data15 dataPacked15 47 = true :=
  numericU047 Numeric.ok_15_047_a4 Numeric.ok_15_047_a3 Numeric.ok_15_047_a2 Numeric.ok_15_047_a1

theorem spanE15V040 : Segment data15 dataPacked15 40 8 :=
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

private theorem mean15_048 : core data15 dataPacked15 48 = true :=
  numericU048 Numeric.ok_15_048_a4 Numeric.ok_15_048_a3 Numeric.ok_15_048_a2 Numeric.ok_15_048_a1
private theorem mean15_049 : core data15 dataPacked15 49 = true :=
  numericU049 Numeric.ok_15_049_a4 Numeric.ok_15_049_a3 Numeric.ok_15_049_a2 Numeric.ok_15_049_a1
private theorem mean15_050 : core data15 dataPacked15 50 = true :=
  numericU050 Numeric.ok_15_050_a4 Numeric.ok_15_050_a3 Numeric.ok_15_050_a2 Numeric.ok_15_050_a1
private theorem mean15_051 : core data15 dataPacked15 51 = true :=
  numericU051 Numeric.ok_15_051_a4 Numeric.ok_15_051_a3 Numeric.ok_15_051_a2 Numeric.ok_15_051_a1
private theorem mean15_052 : core data15 dataPacked15 52 = true :=
  numericU052 Numeric.ok_15_052_a4 Numeric.ok_15_052_a3 Numeric.ok_15_052_a2 Numeric.ok_15_052_a1
private theorem mean15_053 : core data15 dataPacked15 53 = true :=
  numericU053 Numeric.ok_15_053_a4 Numeric.ok_15_053_a3 Numeric.ok_15_053_a2 Numeric.ok_15_053_a1
private theorem mean15_054 : core data15 dataPacked15 54 = true :=
  numericU054 Numeric.ok_15_054_a4 Numeric.ok_15_054_a3 Numeric.ok_15_054_a2 Numeric.ok_15_054_a1
private theorem mean15_055 : core data15 dataPacked15 55 = true :=
  numericU055 Numeric.ok_15_055_a4 Numeric.ok_15_055_a3 Numeric.ok_15_055_a2 Numeric.ok_15_055_a1

theorem spanE15V048 : Segment data15 dataPacked15 48 8 :=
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

private theorem mean15_056 : core data15 dataPacked15 56 = true :=
  numericU056 Numeric.ok_15_056_a4 Numeric.ok_15_056_a3 Numeric.ok_15_056_a2 Numeric.ok_15_056_a1
private theorem mean15_057 : core data15 dataPacked15 57 = true :=
  numericU057 Numeric.ok_15_057_a4 Numeric.ok_15_057_a3 Numeric.ok_15_057_a2 Numeric.ok_15_057_a1
private theorem mean15_058 : core data15 dataPacked15 58 = true :=
  numericU058 Numeric.ok_15_058_a4 Numeric.ok_15_058_a3 Numeric.ok_15_058_a2 Numeric.ok_15_058_a1
private theorem mean15_059 : core data15 dataPacked15 59 = true :=
  numericU059 Numeric.ok_15_059_a4 Numeric.ok_15_059_a3 Numeric.ok_15_059_a2 Numeric.ok_15_059_a1
private theorem mean15_060 : core data15 dataPacked15 60 = true :=
  numericU060 Numeric.ok_15_060_a4 Numeric.ok_15_060_a3 Numeric.ok_15_060_a2 Numeric.ok_15_060_a1
private theorem mean15_061 : core data15 dataPacked15 61 = true :=
  numericU061 Numeric.ok_15_061_a4 Numeric.ok_15_061_a3 Numeric.ok_15_061_a2 Numeric.ok_15_061_a1
private theorem mean15_062 : core data15 dataPacked15 62 = true :=
  numericU062 Numeric.ok_15_062_a4 Numeric.ok_15_062_a3 Numeric.ok_15_062_a2 Numeric.ok_15_062_a1
private theorem mean15_063 : core data15 dataPacked15 63 = true :=
  numericU063 Numeric.ok_15_063_a4 Numeric.ok_15_063_a3 Numeric.ok_15_063_a2 Numeric.ok_15_063_a1

theorem spanE15V056 : Segment data15 dataPacked15 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean15_056)
  (single mean15_057))
  (join 58 1 1
  (single mean15_058)
  (single mean15_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean15_060)
  (single mean15_061))
  (join 62 1 1
  (single mean15_062)
  (single mean15_063))))

private theorem mean15_064 : core data15 dataPacked15 64 = true :=
  numericU064 Numeric.ok_15_064_a4 Numeric.ok_15_064_a3 Numeric.ok_15_064_a2 Numeric.ok_15_064_a1
private theorem mean15_065 : core data15 dataPacked15 65 = true :=
  numericU065 Numeric.ok_15_065_a4 Numeric.ok_15_065_a3 Numeric.ok_15_065_a2 Numeric.ok_15_065_a1
private theorem mean15_066 : core data15 dataPacked15 66 = true :=
  numericU066 Numeric.ok_15_066_a4 Numeric.ok_15_066_a3 Numeric.ok_15_066_a2 Numeric.ok_15_066_a1
private theorem mean15_067 : core data15 dataPacked15 67 = true :=
  numericU067 Numeric.ok_15_067_a4 Numeric.ok_15_067_a3 Numeric.ok_15_067_a2 Numeric.ok_15_067_a1
private theorem mean15_068 : core data15 dataPacked15 68 = true :=
  numericU068 Numeric.ok_15_068_a4 Numeric.ok_15_068_a3 Numeric.ok_15_068_a2 Numeric.ok_15_068_a1
private theorem mean15_069 : core data15 dataPacked15 69 = true :=
  numericU069 Numeric.ok_15_069_a4 Numeric.ok_15_069_a3 Numeric.ok_15_069_a2 Numeric.ok_15_069_a1
private theorem mean15_070 : core data15 dataPacked15 70 = true :=
  numericU070 Numeric.ok_15_070_a4 Numeric.ok_15_070_a3 Numeric.ok_15_070_a2 Numeric.ok_15_070_a1
private theorem mean15_071 : core data15 dataPacked15 71 = true :=
  numericU071 Numeric.ok_15_071_a4 Numeric.ok_15_071_a3 Numeric.ok_15_071_a2 Numeric.ok_15_071_a1

theorem spanE15V064 : Segment data15 dataPacked15 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean15_064)
  (single mean15_065))
  (join 66 1 1
  (single mean15_066)
  (single mean15_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean15_068)
  (single mean15_069))
  (join 70 1 1
  (single mean15_070)
  (single mean15_071))))

private theorem mean15_072 : core data15 dataPacked15 72 = true :=
  numericU072 Numeric.ok_15_072_a4 Numeric.ok_15_072_a3 Numeric.ok_15_072_a2 Numeric.ok_15_072_a1
private theorem mean15_073 : core data15 dataPacked15 73 = true :=
  numericU073 Numeric.ok_15_073_a4 Numeric.ok_15_073_a3 Numeric.ok_15_073_a2 Numeric.ok_15_073_a1
private theorem mean15_074 : core data15 dataPacked15 74 = true :=
  numericU074 Numeric.ok_15_074_a4 Numeric.ok_15_074_a3 Numeric.ok_15_074_a2 Numeric.ok_15_074_a1
private theorem mean15_075 : core data15 dataPacked15 75 = true :=
  numericU075 Numeric.ok_15_075_a4 Numeric.ok_15_075_a3 Numeric.ok_15_075_a2 Numeric.ok_15_075_a1
private theorem mean15_076 : core data15 dataPacked15 76 = true :=
  numericU076 Numeric.ok_15_076_a4 Numeric.ok_15_076_a3 Numeric.ok_15_076_a2 Numeric.ok_15_076_a1
private theorem mean15_077 : core data15 dataPacked15 77 = true :=
  numericU077 Numeric.ok_15_077_a4 Numeric.ok_15_077_a3 Numeric.ok_15_077_a2 Numeric.ok_15_077_a1
private theorem mean15_078 : core data15 dataPacked15 78 = true :=
  numericU078 Numeric.ok_15_078_a4 Numeric.ok_15_078_a3 Numeric.ok_15_078_a2 Numeric.ok_15_078_a1
private theorem mean15_079 : core data15 dataPacked15 79 = true :=
  numericU079 Numeric.ok_15_079_a4 Numeric.ok_15_079_a3 Numeric.ok_15_079_a2 Numeric.ok_15_079_a1

theorem spanE15V072 : Segment data15 dataPacked15 72 8 :=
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

private theorem mean15_080 : core data15 dataPacked15 80 = true :=
  numericU080 Numeric.ok_15_080_a4 Numeric.ok_15_080_a3 Numeric.ok_15_080_a2 Numeric.ok_15_080_a1
private theorem mean15_081 : core data15 dataPacked15 81 = true :=
  numericU081 Numeric.ok_15_081_a4 Numeric.ok_15_081_a3 Numeric.ok_15_081_a2 Numeric.ok_15_081_a1
private theorem mean15_082 : core data15 dataPacked15 82 = true :=
  numericU082 Numeric.ok_15_082_a4 Numeric.ok_15_082_a3 Numeric.ok_15_082_a2 Numeric.ok_15_082_a1
private theorem mean15_083 : core data15 dataPacked15 83 = true :=
  numericU083 Numeric.ok_15_083_a4 Numeric.ok_15_083_a3 Numeric.ok_15_083_a2 Numeric.ok_15_083_a1
private theorem mean15_084 : core data15 dataPacked15 84 = true :=
  numericU084 Numeric.ok_15_084_a4 Numeric.ok_15_084_a3 Numeric.ok_15_084_a2 Numeric.ok_15_084_a1
private theorem mean15_085 : core data15 dataPacked15 85 = true :=
  numericU085 Numeric.ok_15_085_a4 Numeric.ok_15_085_a3 Numeric.ok_15_085_a2 Numeric.ok_15_085_a1
private theorem mean15_086 : core data15 dataPacked15 86 = true :=
  numericU086 Numeric.ok_15_086_a4 Numeric.ok_15_086_a3 Numeric.ok_15_086_a2 Numeric.ok_15_086_a1
private theorem mean15_087 : core data15 dataPacked15 87 = true :=
  numericU087 Numeric.ok_15_087_a4 Numeric.ok_15_087_a3 Numeric.ok_15_087_a2 Numeric.ok_15_087_a1

theorem spanE15V080 : Segment data15 dataPacked15 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean15_080)
  (single mean15_081))
  (join 82 1 1
  (single mean15_082)
  (single mean15_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean15_084)
  (single mean15_085))
  (join 86 1 1
  (single mean15_086)
  (single mean15_087))))

private theorem mean15_088 : core data15 dataPacked15 88 = true :=
  numericU088 Numeric.ok_15_088_a4 Numeric.ok_15_088_a3 Numeric.ok_15_088_a2 Numeric.ok_15_088_a1
private theorem mean15_089 : core data15 dataPacked15 89 = true :=
  numericU089 Numeric.ok_15_089_a4 Numeric.ok_15_089_a3 Numeric.ok_15_089_a2 Numeric.ok_15_089_a1
private theorem mean15_090 : core data15 dataPacked15 90 = true :=
  numericU090 Numeric.ok_15_090_a4 Numeric.ok_15_090_a3 Numeric.ok_15_090_a2 Numeric.ok_15_090_a1
private theorem mean15_091 : core data15 dataPacked15 91 = true :=
  numericU091 Numeric.ok_15_091_a4 Numeric.ok_15_091_a3 Numeric.ok_15_091_a2 Numeric.ok_15_091_a1
private theorem mean15_092 : core data15 dataPacked15 92 = true :=
  numericU092 Numeric.ok_15_092_a4 Numeric.ok_15_092_a3 Numeric.ok_15_092_a2 Numeric.ok_15_092_a1
private theorem mean15_093 : core data15 dataPacked15 93 = true :=
  numericU093 Numeric.ok_15_093_a4 Numeric.ok_15_093_a3 Numeric.ok_15_093_a2 Numeric.ok_15_093_a1
private theorem mean15_094 : core data15 dataPacked15 94 = true :=
  numericU094 Numeric.ok_15_094_a4 Numeric.ok_15_094_a3 Numeric.ok_15_094_a2 Numeric.ok_15_094_a1
private theorem mean15_095 : core data15 dataPacked15 95 = true :=
  numericU095 Numeric.ok_15_095_a4 Numeric.ok_15_095_a3 Numeric.ok_15_095_a2 Numeric.ok_15_095_a1

theorem spanE15V088 : Segment data15 dataPacked15 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean15_088)
  (single mean15_089))
  (join 90 1 1
  (single mean15_090)
  (single mean15_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean15_092)
  (single mean15_093))
  (join 94 1 1
  (single mean15_094)
  (single mean15_095))))

private theorem mean15_096 : core data15 dataPacked15 96 = true :=
  numericU096 Numeric.ok_15_096_a4 Numeric.ok_15_096_a3 Numeric.ok_15_096_a2 Numeric.ok_15_096_a1
private theorem mean15_097 : core data15 dataPacked15 97 = true :=
  numericU097 Numeric.ok_15_097_a4 Numeric.ok_15_097_a3 Numeric.ok_15_097_a2 Numeric.ok_15_097_a1
private theorem mean15_098 : core data15 dataPacked15 98 = true :=
  numericU098 Numeric.ok_15_098_a4 Numeric.ok_15_098_a3 Numeric.ok_15_098_a2 Numeric.ok_15_098_a1
private theorem mean15_099 : core data15 dataPacked15 99 = true :=
  numericU099 Numeric.ok_15_099_a4 Numeric.ok_15_099_a3 Numeric.ok_15_099_a2 Numeric.ok_15_099_a1
private theorem mean15_100 : core data15 dataPacked15 100 = true :=
  numericU100 Numeric.ok_15_100_a4 Numeric.ok_15_100_a3 Numeric.ok_15_100_a2 Numeric.ok_15_100_b4 Numeric.ok_15_100_b3 Numeric.ok_15_100_b2
private theorem mean15_101 : core data15 dataPacked15 101 = true :=
  numericU101 Numeric.ok_15_101_a4 Numeric.ok_15_101_a3 Numeric.ok_15_101_a2 Numeric.ok_15_101_b4 Numeric.ok_15_101_b3 Numeric.ok_15_101_b2
private theorem mean15_102 : core data15 dataPacked15 102 = true :=
  numericU102 Numeric.ok_15_102_a4 Numeric.ok_15_102_a3 Numeric.ok_15_102_a2 Numeric.ok_15_102_b4 Numeric.ok_15_102_b3 Numeric.ok_15_102_b2
private theorem mean15_103 : core data15 dataPacked15 103 = true :=
  numericU103 Numeric.ok_15_103_a4 Numeric.ok_15_103_a3 Numeric.ok_15_103_a2 Numeric.ok_15_103_b4 Numeric.ok_15_103_b3 Numeric.ok_15_103_b2

theorem spanE15V096 : Segment data15 dataPacked15 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean15_096)
  (single mean15_097))
  (join 98 1 1
  (single mean15_098)
  (single mean15_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean15_100)
  (single mean15_101))
  (join 102 1 1
  (single mean15_102)
  (single mean15_103))))

private theorem mean15_104 : core data15 dataPacked15 104 = true :=
  numericU104 Numeric.ok_15_104_a4 Numeric.ok_15_104_a3 Numeric.ok_15_104_a2 Numeric.ok_15_104_b4 Numeric.ok_15_104_b3 Numeric.ok_15_104_b2
private theorem mean15_105 : core data15 dataPacked15 105 = true :=
  numericU105 Numeric.ok_15_105_a4 Numeric.ok_15_105_a3 Numeric.ok_15_105_a2 Numeric.ok_15_105_b4 Numeric.ok_15_105_b3 Numeric.ok_15_105_b2
private theorem mean15_106 : core data15 dataPacked15 106 = true :=
  numericU106 Numeric.ok_15_106_a4 Numeric.ok_15_106_a3 Numeric.ok_15_106_a2 Numeric.ok_15_106_b4 Numeric.ok_15_106_b3 Numeric.ok_15_106_b2
private theorem mean15_107 : core data15 dataPacked15 107 = true :=
  numericU107 Numeric.ok_15_107_a4 Numeric.ok_15_107_a3 Numeric.ok_15_107_a2 Numeric.ok_15_107_b4 Numeric.ok_15_107_b3 Numeric.ok_15_107_b2
private theorem mean15_108 : core data15 dataPacked15 108 = true :=
  numericU108 Numeric.ok_15_108_a4 Numeric.ok_15_108_a3 Numeric.ok_15_108_a2 Numeric.ok_15_108_b4 Numeric.ok_15_108_b3 Numeric.ok_15_108_b2
private theorem mean15_109 : core data15 dataPacked15 109 = true :=
  numericU109 Numeric.ok_15_109_a4 Numeric.ok_15_109_a3 Numeric.ok_15_109_a2 Numeric.ok_15_109_b4 Numeric.ok_15_109_b3 Numeric.ok_15_109_b2
private theorem mean15_110 : core data15 dataPacked15 110 = true :=
  numericU110 Numeric.ok_15_110_a4 Numeric.ok_15_110_a3 Numeric.ok_15_110_a2 Numeric.ok_15_110_b4 Numeric.ok_15_110_b3 Numeric.ok_15_110_b2
private theorem mean15_111 : core data15 dataPacked15 111 = true :=
  numericU111 Numeric.ok_15_111_a4 Numeric.ok_15_111_a3 Numeric.ok_15_111_a2 Numeric.ok_15_111_b4 Numeric.ok_15_111_b3 Numeric.ok_15_111_b2

theorem spanE15V104 : Segment data15 dataPacked15 104 8 :=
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

private theorem mean15_112 : core data15 dataPacked15 112 = true :=
  numericU112 Numeric.ok_15_112_a4 Numeric.ok_15_112_a3 Numeric.ok_15_112_a2 Numeric.ok_15_112_b4 Numeric.ok_15_112_b3 Numeric.ok_15_112_b2
private theorem mean15_113 : core data15 dataPacked15 113 = true :=
  numericU113 Numeric.ok_15_113_a4 Numeric.ok_15_113_a3 Numeric.ok_15_113_a2 Numeric.ok_15_113_b4 Numeric.ok_15_113_b3 Numeric.ok_15_113_b2
private theorem mean15_114 : core data15 dataPacked15 114 = true :=
  numericU114 Numeric.ok_15_114_a4 Numeric.ok_15_114_a3 Numeric.ok_15_114_a2 Numeric.ok_15_114_b4 Numeric.ok_15_114_b3 Numeric.ok_15_114_b2
private theorem mean15_115 : core data15 dataPacked15 115 = true :=
  numericU115 Numeric.ok_15_115_a4 Numeric.ok_15_115_a3 Numeric.ok_15_115_a2 Numeric.ok_15_115_b4 Numeric.ok_15_115_b3 Numeric.ok_15_115_b2
private theorem mean15_116 : core data15 dataPacked15 116 = true :=
  numericU116 Numeric.ok_15_116_a4 Numeric.ok_15_116_a3 Numeric.ok_15_116_a2 Numeric.ok_15_116_b4 Numeric.ok_15_116_b3 Numeric.ok_15_116_b2
private theorem mean15_117 : core data15 dataPacked15 117 = true :=
  numericU117 Numeric.ok_15_117_a4 Numeric.ok_15_117_a3 Numeric.ok_15_117_a2 Numeric.ok_15_117_b4 Numeric.ok_15_117_b3 Numeric.ok_15_117_b2
private theorem mean15_118 : core data15 dataPacked15 118 = true :=
  numericU118 Numeric.ok_15_118_a4 Numeric.ok_15_118_a3 Numeric.ok_15_118_a2 Numeric.ok_15_118_b4 Numeric.ok_15_118_b3 Numeric.ok_15_118_b2
private theorem mean15_119 : core data15 dataPacked15 119 = true :=
  numericU119 Numeric.ok_15_119_a4 Numeric.ok_15_119_a3 Numeric.ok_15_119_a2 Numeric.ok_15_119_b4 Numeric.ok_15_119_b3 Numeric.ok_15_119_b2

theorem spanE15V112 : Segment data15 dataPacked15 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean15_112)
  (single mean15_113))
  (join 114 1 1
  (single mean15_114)
  (single mean15_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean15_116)
  (single mean15_117))
  (join 118 1 1
  (single mean15_118)
  (single mean15_119))))

private theorem mean15_120 : core data15 dataPacked15 120 = true :=
  numericU120 Numeric.ok_15_120_a4 Numeric.ok_15_120_a3 Numeric.ok_15_120_a2 Numeric.ok_15_120_b4 Numeric.ok_15_120_b3 Numeric.ok_15_120_b2
private theorem mean15_121 : core data15 dataPacked15 121 = true :=
  numericU121 Numeric.ok_15_121_a4 Numeric.ok_15_121_a3 Numeric.ok_15_121_a2 Numeric.ok_15_121_b4 Numeric.ok_15_121_b3 Numeric.ok_15_121_b2
private theorem mean15_122 : core data15 dataPacked15 122 = true :=
  numericU122 Numeric.ok_15_122_a4 Numeric.ok_15_122_a3 Numeric.ok_15_122_a2 Numeric.ok_15_122_b4 Numeric.ok_15_122_b3 Numeric.ok_15_122_b2
private theorem mean15_123 : core data15 dataPacked15 123 = true :=
  numericU123 Numeric.ok_15_123_a4 Numeric.ok_15_123_a3 Numeric.ok_15_123_a2 Numeric.ok_15_123_b4 Numeric.ok_15_123_b3 Numeric.ok_15_123_b2
private theorem mean15_124 : core data15 dataPacked15 124 = true :=
  numericU124 Numeric.ok_15_124_a4 Numeric.ok_15_124_a3 Numeric.ok_15_124_a2 Numeric.ok_15_124_b4 Numeric.ok_15_124_b3 Numeric.ok_15_124_b2
private theorem mean15_125 : core data15 dataPacked15 125 = true :=
  numericU125 Numeric.ok_15_125_a4 Numeric.ok_15_125_a3 Numeric.ok_15_125_a2 Numeric.ok_15_125_b4 Numeric.ok_15_125_b3 Numeric.ok_15_125_b2
private theorem mean15_126 : core data15 dataPacked15 126 = true :=
  numericU126 Numeric.ok_15_126_a4 Numeric.ok_15_126_a3 Numeric.ok_15_126_a2 Numeric.ok_15_126_b4 Numeric.ok_15_126_b3 Numeric.ok_15_126_b2
private theorem mean15_127 : core data15 dataPacked15 127 = true :=
  numericU127 Numeric.ok_15_127_a4 Numeric.ok_15_127_a3 Numeric.ok_15_127_a2 Numeric.ok_15_127_b4 Numeric.ok_15_127_b3 Numeric.ok_15_127_b2

theorem spanE15V120 : Segment data15 dataPacked15 120 8 :=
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

private theorem mean15_128 : core data15 dataPacked15 128 = true :=
  numericU128 Numeric.ok_15_128_a4 Numeric.ok_15_128_a3 Numeric.ok_15_128_a2 Numeric.ok_15_128_b4 Numeric.ok_15_128_b3 Numeric.ok_15_128_b2
private theorem mean15_129 : core data15 dataPacked15 129 = true :=
  numericU129 Numeric.ok_15_129_a4 Numeric.ok_15_129_a3 Numeric.ok_15_129_a2 Numeric.ok_15_129_b4 Numeric.ok_15_129_b3 Numeric.ok_15_129_b2
private theorem mean15_130 : core data15 dataPacked15 130 = true :=
  numericU130 Numeric.ok_15_130_a4 Numeric.ok_15_130_a3 Numeric.ok_15_130_a2 Numeric.ok_15_130_b4 Numeric.ok_15_130_b3 Numeric.ok_15_130_b2
private theorem mean15_131 : core data15 dataPacked15 131 = true :=
  numericU131 Numeric.ok_15_131_a4 Numeric.ok_15_131_a3 Numeric.ok_15_131_a2 Numeric.ok_15_131_b4 Numeric.ok_15_131_b3 Numeric.ok_15_131_b2
private theorem mean15_132 : core data15 dataPacked15 132 = true :=
  numericU132 Numeric.ok_15_132_a4 Numeric.ok_15_132_a3 Numeric.ok_15_132_a2 Numeric.ok_15_132_b4 Numeric.ok_15_132_b3 Numeric.ok_15_132_b2
private theorem mean15_133 : core data15 dataPacked15 133 = true :=
  numericU133 Numeric.ok_15_133_a4 Numeric.ok_15_133_a3 Numeric.ok_15_133_a2 Numeric.ok_15_133_b4 Numeric.ok_15_133_b3 Numeric.ok_15_133_b2
private theorem mean15_134 : core data15 dataPacked15 134 = true :=
  numericU134 Numeric.ok_15_134_a4 Numeric.ok_15_134_a3 Numeric.ok_15_134_a2 Numeric.ok_15_134_b4 Numeric.ok_15_134_b3 Numeric.ok_15_134_b2
private theorem mean15_135 : core data15 dataPacked15 135 = true :=
  numericU135 Numeric.ok_15_135_a4 Numeric.ok_15_135_a3 Numeric.ok_15_135_a2 Numeric.ok_15_135_b4 Numeric.ok_15_135_b3 Numeric.ok_15_135_b2

theorem spanE15V128 : Segment data15 dataPacked15 128 8 :=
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

private theorem mean15_136 : core data15 dataPacked15 136 = true :=
  numericU136 Numeric.ok_15_136_a4 Numeric.ok_15_136_a3 Numeric.ok_15_136_a2 Numeric.ok_15_136_b4 Numeric.ok_15_136_b3 Numeric.ok_15_136_b2
private theorem mean15_137 : core data15 dataPacked15 137 = true :=
  numericU137 Numeric.ok_15_137_a4 Numeric.ok_15_137_a3 Numeric.ok_15_137_a2 Numeric.ok_15_137_b4 Numeric.ok_15_137_b3 Numeric.ok_15_137_b2
private theorem mean15_138 : core data15 dataPacked15 138 = true :=
  numericU138 Numeric.ok_15_138_a4 Numeric.ok_15_138_a3 Numeric.ok_15_138_a2 Numeric.ok_15_138_b4 Numeric.ok_15_138_b3 Numeric.ok_15_138_b2
private theorem mean15_139 : core data15 dataPacked15 139 = true :=
  numericU139 Numeric.ok_15_139_a4 Numeric.ok_15_139_a3 Numeric.ok_15_139_a2 Numeric.ok_15_139_b4 Numeric.ok_15_139_b3 Numeric.ok_15_139_b2
private theorem mean15_140 : core data15 dataPacked15 140 = true :=
  numericU140 Numeric.ok_15_140_a4 Numeric.ok_15_140_a3 Numeric.ok_15_140_a2 Numeric.ok_15_140_b4 Numeric.ok_15_140_b3 Numeric.ok_15_140_b2
private theorem mean15_141 : core data15 dataPacked15 141 = true :=
  numericU141 Numeric.ok_15_141_a4 Numeric.ok_15_141_a3 Numeric.ok_15_141_a2 Numeric.ok_15_141_b4 Numeric.ok_15_141_b3 Numeric.ok_15_141_b2
private theorem mean15_142 : core data15 dataPacked15 142 = true :=
  numericU142 Numeric.ok_15_142_a4 Numeric.ok_15_142_a3 Numeric.ok_15_142_a2 Numeric.ok_15_142_b4 Numeric.ok_15_142_b3 Numeric.ok_15_142_b2
private theorem mean15_143 : core data15 dataPacked15 143 = true :=
  numericU143 Numeric.ok_15_143_a4 Numeric.ok_15_143_a3 Numeric.ok_15_143_a2 Numeric.ok_15_143_b4 Numeric.ok_15_143_b3 Numeric.ok_15_143_b2

theorem spanE15V136 : Segment data15 dataPacked15 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean15_136)
  (single mean15_137))
  (join 138 1 1
  (single mean15_138)
  (single mean15_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean15_140)
  (single mean15_141))
  (join 142 1 1
  (single mean15_142)
  (single mean15_143))))

private theorem mean15_144 : core data15 dataPacked15 144 = true :=
  numericU144 Numeric.ok_15_144_a4 Numeric.ok_15_144_a3 Numeric.ok_15_144_a2 Numeric.ok_15_144_b4 Numeric.ok_15_144_b3 Numeric.ok_15_144_b2
private theorem mean15_145 : core data15 dataPacked15 145 = true :=
  numericU145 Numeric.ok_15_145_a4 Numeric.ok_15_145_a3 Numeric.ok_15_145_a2 Numeric.ok_15_145_b4 Numeric.ok_15_145_b3 Numeric.ok_15_145_b2
private theorem mean15_146 : core data15 dataPacked15 146 = true :=
  numericU146 Numeric.ok_15_146_a4 Numeric.ok_15_146_a3 Numeric.ok_15_146_a2 Numeric.ok_15_146_b4 Numeric.ok_15_146_b3 Numeric.ok_15_146_b2
private theorem mean15_147 : core data15 dataPacked15 147 = true :=
  numericU147 Numeric.ok_15_147_a4 Numeric.ok_15_147_a3 Numeric.ok_15_147_a2 Numeric.ok_15_147_b4 Numeric.ok_15_147_b3 Numeric.ok_15_147_b2
private theorem mean15_148 : core data15 dataPacked15 148 = true :=
  numericU148 Numeric.ok_15_148_a4 Numeric.ok_15_148_a3 Numeric.ok_15_148_a2 Numeric.ok_15_148_b4 Numeric.ok_15_148_b3 Numeric.ok_15_148_b2
private theorem mean15_149 : core data15 dataPacked15 149 = true :=
  numericU149 Numeric.ok_15_149_a4 Numeric.ok_15_149_a3 Numeric.ok_15_149_a2 Numeric.ok_15_149_b4 Numeric.ok_15_149_b3 Numeric.ok_15_149_b2
private theorem mean15_150 : core data15 dataPacked15 150 = true :=
  numericU150 Numeric.ok_15_150_a4 Numeric.ok_15_150_a3 Numeric.ok_15_150_a2 Numeric.ok_15_150_b4 Numeric.ok_15_150_b3 Numeric.ok_15_150_b2
private theorem mean15_151 : core data15 dataPacked15 151 = true :=
  numericU151 Numeric.ok_15_151_a4 Numeric.ok_15_151_a3 Numeric.ok_15_151_a2 Numeric.ok_15_151_b4 Numeric.ok_15_151_b3 Numeric.ok_15_151_b2

theorem spanE15V144 : Segment data15 dataPacked15 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean15_144)
  (single mean15_145))
  (join 146 1 1
  (single mean15_146)
  (single mean15_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean15_148)
  (single mean15_149))
  (join 150 1 1
  (single mean15_150)
  (single mean15_151))))

private theorem mean15_152 : core data15 dataPacked15 152 = true :=
  numericU152 Numeric.ok_15_152_a4 Numeric.ok_15_152_a3 Numeric.ok_15_152_a2 Numeric.ok_15_152_b4 Numeric.ok_15_152_b3 Numeric.ok_15_152_b2
private theorem mean15_153 : core data15 dataPacked15 153 = true :=
  numericU153 Numeric.ok_15_153_a4 Numeric.ok_15_153_a3 Numeric.ok_15_153_a2 Numeric.ok_15_153_b4 Numeric.ok_15_153_b3 Numeric.ok_15_153_b2
private theorem mean15_154 : core data15 dataPacked15 154 = true :=
  numericU154 Numeric.ok_15_154_a4 Numeric.ok_15_154_a3 Numeric.ok_15_154_a2 Numeric.ok_15_154_b4 Numeric.ok_15_154_b3 Numeric.ok_15_154_b2
private theorem mean15_155 : core data15 dataPacked15 155 = true :=
  numericU155 Numeric.ok_15_155_a4 Numeric.ok_15_155_a3 Numeric.ok_15_155_a2 Numeric.ok_15_155_b4 Numeric.ok_15_155_b3 Numeric.ok_15_155_b2
private theorem mean15_156 : core data15 dataPacked15 156 = true :=
  numericU156 Numeric.ok_15_156_a4 Numeric.ok_15_156_a3 Numeric.ok_15_156_a2 Numeric.ok_15_156_b4 Numeric.ok_15_156_b3 Numeric.ok_15_156_b2
private theorem mean15_157 : core data15 dataPacked15 157 = true :=
  numericU157 Numeric.ok_15_157_a4 Numeric.ok_15_157_a3 Numeric.ok_15_157_a2 Numeric.ok_15_157_b4 Numeric.ok_15_157_b3 Numeric.ok_15_157_b2
private theorem mean15_158 : core data15 dataPacked15 158 = true :=
  numericU158 Numeric.ok_15_158_a4 Numeric.ok_15_158_a3 Numeric.ok_15_158_a2 Numeric.ok_15_158_b4 Numeric.ok_15_158_b3 Numeric.ok_15_158_b2
private theorem mean15_159 : core data15 dataPacked15 159 = true :=
  numericU159 Numeric.ok_15_159_a4 Numeric.ok_15_159_a3 Numeric.ok_15_159_a2 Numeric.ok_15_159_b4 Numeric.ok_15_159_b3 Numeric.ok_15_159_b2

theorem spanE15V152 : Segment data15 dataPacked15 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean15_152)
  (single mean15_153))
  (join 154 1 1
  (single mean15_154)
  (single mean15_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean15_156)
  (single mean15_157))
  (join 158 1 1
  (single mean15_158)
  (single mean15_159))))

private theorem mean15_160 : core data15 dataPacked15 160 = true :=
  numericU160 Numeric.ok_15_160_a4 Numeric.ok_15_160_a3 Numeric.ok_15_160_a2 Numeric.ok_15_160_b4 Numeric.ok_15_160_b3 Numeric.ok_15_160_b2
private theorem mean15_161 : core data15 dataPacked15 161 = true :=
  numericU161 Numeric.ok_15_161_a4 Numeric.ok_15_161_a3 Numeric.ok_15_161_a2 Numeric.ok_15_161_b4 Numeric.ok_15_161_b3 Numeric.ok_15_161_b2
private theorem mean15_162 : core data15 dataPacked15 162 = true :=
  numericU162 Numeric.ok_15_162_a4 Numeric.ok_15_162_a3 Numeric.ok_15_162_a2 Numeric.ok_15_162_b4 Numeric.ok_15_162_b3 Numeric.ok_15_162_b2
private theorem mean15_163 : core data15 dataPacked15 163 = true :=
  numericU163 Numeric.ok_15_163_a4 Numeric.ok_15_163_a3 Numeric.ok_15_163_a2 Numeric.ok_15_163_b4 Numeric.ok_15_163_b3 Numeric.ok_15_163_b2
private theorem mean15_164 : core data15 dataPacked15 164 = true :=
  numericU164 Numeric.ok_15_164_a4 Numeric.ok_15_164_a3 Numeric.ok_15_164_a2 Numeric.ok_15_164_b4 Numeric.ok_15_164_b3 Numeric.ok_15_164_b2
private theorem mean15_165 : core data15 dataPacked15 165 = true :=
  numericU165 Numeric.ok_15_165_a4 Numeric.ok_15_165_a3 Numeric.ok_15_165_a2 Numeric.ok_15_165_b4 Numeric.ok_15_165_b3 Numeric.ok_15_165_b2
private theorem mean15_166 : core data15 dataPacked15 166 = true :=
  numericU166 Numeric.ok_15_166_a4 Numeric.ok_15_166_a3 Numeric.ok_15_166_a2 Numeric.ok_15_166_b4 Numeric.ok_15_166_b3 Numeric.ok_15_166_b2
private theorem mean15_167 : core data15 dataPacked15 167 = true :=
  numericU167 Numeric.ok_15_167_a4 Numeric.ok_15_167_a3 Numeric.ok_15_167_a2 Numeric.ok_15_167_b4 Numeric.ok_15_167_b3 Numeric.ok_15_167_b2

theorem spanE15V160 : Segment data15 dataPacked15 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean15_160)
  (single mean15_161))
  (join 162 1 1
  (single mean15_162)
  (single mean15_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean15_164)
  (single mean15_165))
  (join 166 1 1
  (single mean15_166)
  (single mean15_167))))

private theorem mean15_168 : core data15 dataPacked15 168 = true :=
  numericU168 Numeric.ok_15_168_a4 Numeric.ok_15_168_a3 Numeric.ok_15_168_a2 Numeric.ok_15_168_b4 Numeric.ok_15_168_b3 Numeric.ok_15_168_b2
private theorem mean15_169 : core data15 dataPacked15 169 = true :=
  numericU169 Numeric.ok_15_169_a4 Numeric.ok_15_169_a3 Numeric.ok_15_169_a2 Numeric.ok_15_169_b4 Numeric.ok_15_169_b3 Numeric.ok_15_169_b2
private theorem mean15_170 : core data15 dataPacked15 170 = true :=
  numericU170 Numeric.ok_15_170_a4 Numeric.ok_15_170_a3 Numeric.ok_15_170_a2 Numeric.ok_15_170_b4 Numeric.ok_15_170_b3 Numeric.ok_15_170_b2
private theorem mean15_171 : core data15 dataPacked15 171 = true :=
  numericU171 Numeric.ok_15_171_a4 Numeric.ok_15_171_a3 Numeric.ok_15_171_a2 Numeric.ok_15_171_b4 Numeric.ok_15_171_b3 Numeric.ok_15_171_b2
private theorem mean15_172 : core data15 dataPacked15 172 = true :=
  numericU172 Numeric.ok_15_172_a4 Numeric.ok_15_172_a3 Numeric.ok_15_172_a2 Numeric.ok_15_172_b4 Numeric.ok_15_172_b3 Numeric.ok_15_172_b2
private theorem mean15_173 : core data15 dataPacked15 173 = true :=
  numericU173 Numeric.ok_15_173_a4 Numeric.ok_15_173_a3 Numeric.ok_15_173_a2 Numeric.ok_15_173_b4 Numeric.ok_15_173_b3 Numeric.ok_15_173_b2
private theorem mean15_174 : core data15 dataPacked15 174 = true :=
  numericU174 Numeric.ok_15_174_a4 Numeric.ok_15_174_a3 Numeric.ok_15_174_a2 Numeric.ok_15_174_b4 Numeric.ok_15_174_b3 Numeric.ok_15_174_b2
private theorem mean15_175 : core data15 dataPacked15 175 = true :=
  numericU175 Numeric.ok_15_175_a4 Numeric.ok_15_175_a3 Numeric.ok_15_175_a2 Numeric.ok_15_175_b4 Numeric.ok_15_175_b3 Numeric.ok_15_175_b2

theorem spanE15V168 : Segment data15 dataPacked15 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean15_168)
  (single mean15_169))
  (join 170 1 1
  (single mean15_170)
  (single mean15_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean15_172)
  (single mean15_173))
  (join 174 1 1
  (single mean15_174)
  (single mean15_175))))


end Reservations.Exterior.CertKernel.Ultra
