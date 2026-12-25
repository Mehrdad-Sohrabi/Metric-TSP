import Reservations.UltraData14
import Reservations.TestU000
import Reservations.TestU080
import Reservations.Numeric.E14V000
import Reservations.Numeric.E14V008
import Reservations.Numeric.E14V016
import Reservations.Numeric.E14V024
import Reservations.Numeric.E14V032
import Reservations.Numeric.E14V040
import Reservations.Numeric.E14V048
import Reservations.Numeric.E14V056
import Reservations.Numeric.E14V064
import Reservations.Numeric.E14V072
import Reservations.Numeric.E14V080
import Reservations.Numeric.E14V088
import Reservations.Numeric.E14V096
import Reservations.Numeric.E14V104
import Reservations.Numeric.E14V112
import Reservations.Numeric.E14V120
import Reservations.Numeric.E14V128
import Reservations.Numeric.E14V136
import Reservations.Numeric.E14V144
import Reservations.Numeric.E14V152

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean14_000 : core data14 dataPacked14 0 = true :=
  numericU000 Numeric.ok_14_000_a4 Numeric.ok_14_000_a3 Numeric.ok_14_000_a2 Numeric.ok_14_000_a1
private theorem mean14_001 : core data14 dataPacked14 1 = true :=
  numericU001 Numeric.ok_14_001_a4 Numeric.ok_14_001_a3 Numeric.ok_14_001_a2 Numeric.ok_14_001_a1
private theorem mean14_002 : core data14 dataPacked14 2 = true :=
  numericU002 Numeric.ok_14_002_a4 Numeric.ok_14_002_a3 Numeric.ok_14_002_a2 Numeric.ok_14_002_a1
private theorem mean14_003 : core data14 dataPacked14 3 = true :=
  numericU003 Numeric.ok_14_003_a4 Numeric.ok_14_003_a3 Numeric.ok_14_003_a2 Numeric.ok_14_003_a1
private theorem mean14_004 : core data14 dataPacked14 4 = true :=
  numericU004 Numeric.ok_14_004_a4 Numeric.ok_14_004_a3 Numeric.ok_14_004_a2 Numeric.ok_14_004_a1
private theorem mean14_005 : core data14 dataPacked14 5 = true :=
  numericU005 Numeric.ok_14_005_a4 Numeric.ok_14_005_a3 Numeric.ok_14_005_a2 Numeric.ok_14_005_a1
private theorem mean14_006 : core data14 dataPacked14 6 = true :=
  numericU006 Numeric.ok_14_006_a4 Numeric.ok_14_006_a3 Numeric.ok_14_006_a2 Numeric.ok_14_006_a1
private theorem mean14_007 : core data14 dataPacked14 7 = true :=
  numericU007 Numeric.ok_14_007_a4 Numeric.ok_14_007_a3 Numeric.ok_14_007_a2 Numeric.ok_14_007_a1

theorem spanE14V000 : Segment data14 dataPacked14 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean14_000)
  (single mean14_001))
  (join 2 1 1
  (single mean14_002)
  (single mean14_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean14_004)
  (single mean14_005))
  (join 6 1 1
  (single mean14_006)
  (single mean14_007))))

private theorem mean14_008 : core data14 dataPacked14 8 = true :=
  numericU008 Numeric.ok_14_008_a4 Numeric.ok_14_008_a3 Numeric.ok_14_008_a2 Numeric.ok_14_008_a1
private theorem mean14_009 : core data14 dataPacked14 9 = true :=
  numericU009 Numeric.ok_14_009_a4 Numeric.ok_14_009_a3 Numeric.ok_14_009_a2 Numeric.ok_14_009_a1
private theorem mean14_010 : core data14 dataPacked14 10 = true :=
  numericU010 Numeric.ok_14_010_a4 Numeric.ok_14_010_a3 Numeric.ok_14_010_a2 Numeric.ok_14_010_a1
private theorem mean14_011 : core data14 dataPacked14 11 = true :=
  numericU011 Numeric.ok_14_011_a4 Numeric.ok_14_011_a3 Numeric.ok_14_011_a2 Numeric.ok_14_011_a1
private theorem mean14_012 : core data14 dataPacked14 12 = true :=
  numericU012 Numeric.ok_14_012_a4 Numeric.ok_14_012_a3 Numeric.ok_14_012_a2 Numeric.ok_14_012_a1
private theorem mean14_013 : core data14 dataPacked14 13 = true :=
  numericU013 Numeric.ok_14_013_a4 Numeric.ok_14_013_a3 Numeric.ok_14_013_a2 Numeric.ok_14_013_a1
private theorem mean14_014 : core data14 dataPacked14 14 = true :=
  numericU014 Numeric.ok_14_014_a4 Numeric.ok_14_014_a3 Numeric.ok_14_014_a2 Numeric.ok_14_014_a1
private theorem mean14_015 : core data14 dataPacked14 15 = true :=
  numericU015 Numeric.ok_14_015_a4 Numeric.ok_14_015_a3 Numeric.ok_14_015_a2 Numeric.ok_14_015_a1

theorem spanE14V008 : Segment data14 dataPacked14 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean14_008)
  (single mean14_009))
  (join 10 1 1
  (single mean14_010)
  (single mean14_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean14_012)
  (single mean14_013))
  (join 14 1 1
  (single mean14_014)
  (single mean14_015))))

private theorem mean14_016 : core data14 dataPacked14 16 = true :=
  numericU016 Numeric.ok_14_016_a4 Numeric.ok_14_016_a3 Numeric.ok_14_016_a2 Numeric.ok_14_016_a1
private theorem mean14_017 : core data14 dataPacked14 17 = true :=
  numericU017 Numeric.ok_14_017_a4 Numeric.ok_14_017_a3 Numeric.ok_14_017_a2 Numeric.ok_14_017_a1
private theorem mean14_018 : core data14 dataPacked14 18 = true :=
  numericU018 Numeric.ok_14_018_a4 Numeric.ok_14_018_a3 Numeric.ok_14_018_a2 Numeric.ok_14_018_a1
private theorem mean14_019 : core data14 dataPacked14 19 = true :=
  numericU019 Numeric.ok_14_019_a4 Numeric.ok_14_019_a3 Numeric.ok_14_019_a2 Numeric.ok_14_019_a1
private theorem mean14_020 : core data14 dataPacked14 20 = true :=
  numericU020 Numeric.ok_14_020_a4 Numeric.ok_14_020_a3 Numeric.ok_14_020_a2 Numeric.ok_14_020_a1
private theorem mean14_021 : core data14 dataPacked14 21 = true :=
  numericU021 Numeric.ok_14_021_a4 Numeric.ok_14_021_a3 Numeric.ok_14_021_a2 Numeric.ok_14_021_a1
private theorem mean14_022 : core data14 dataPacked14 22 = true :=
  numericU022 Numeric.ok_14_022_a4 Numeric.ok_14_022_a3 Numeric.ok_14_022_a2 Numeric.ok_14_022_a1
private theorem mean14_023 : core data14 dataPacked14 23 = true :=
  numericU023 Numeric.ok_14_023_a4 Numeric.ok_14_023_a3 Numeric.ok_14_023_a2 Numeric.ok_14_023_a1

theorem spanE14V016 : Segment data14 dataPacked14 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean14_016)
  (single mean14_017))
  (join 18 1 1
  (single mean14_018)
  (single mean14_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean14_020)
  (single mean14_021))
  (join 22 1 1
  (single mean14_022)
  (single mean14_023))))

private theorem mean14_024 : core data14 dataPacked14 24 = true :=
  numericU024 Numeric.ok_14_024_a4 Numeric.ok_14_024_a3 Numeric.ok_14_024_a2 Numeric.ok_14_024_a1
private theorem mean14_025 : core data14 dataPacked14 25 = true :=
  numericU025 Numeric.ok_14_025_a4 Numeric.ok_14_025_a3 Numeric.ok_14_025_a2 Numeric.ok_14_025_a1
private theorem mean14_026 : core data14 dataPacked14 26 = true :=
  numericU026 Numeric.ok_14_026_a4 Numeric.ok_14_026_a3 Numeric.ok_14_026_a2 Numeric.ok_14_026_a1
private theorem mean14_027 : core data14 dataPacked14 27 = true :=
  numericU027 Numeric.ok_14_027_a4 Numeric.ok_14_027_a3 Numeric.ok_14_027_a2 Numeric.ok_14_027_a1
private theorem mean14_028 : core data14 dataPacked14 28 = true :=
  numericU028 Numeric.ok_14_028_a4 Numeric.ok_14_028_a3 Numeric.ok_14_028_a2 Numeric.ok_14_028_a1
private theorem mean14_029 : core data14 dataPacked14 29 = true :=
  numericU029 Numeric.ok_14_029_a4 Numeric.ok_14_029_a3 Numeric.ok_14_029_a2 Numeric.ok_14_029_a1
private theorem mean14_030 : core data14 dataPacked14 30 = true :=
  numericU030 Numeric.ok_14_030_a4 Numeric.ok_14_030_a3 Numeric.ok_14_030_a2 Numeric.ok_14_030_a1
private theorem mean14_031 : core data14 dataPacked14 31 = true :=
  numericU031 Numeric.ok_14_031_a4 Numeric.ok_14_031_a3 Numeric.ok_14_031_a2 Numeric.ok_14_031_a1

theorem spanE14V024 : Segment data14 dataPacked14 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean14_024)
  (single mean14_025))
  (join 26 1 1
  (single mean14_026)
  (single mean14_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean14_028)
  (single mean14_029))
  (join 30 1 1
  (single mean14_030)
  (single mean14_031))))

private theorem mean14_032 : core data14 dataPacked14 32 = true :=
  numericU032 Numeric.ok_14_032_a4 Numeric.ok_14_032_a3 Numeric.ok_14_032_a2 Numeric.ok_14_032_a1
private theorem mean14_033 : core data14 dataPacked14 33 = true :=
  numericU033 Numeric.ok_14_033_a4 Numeric.ok_14_033_a3 Numeric.ok_14_033_a2 Numeric.ok_14_033_a1
private theorem mean14_034 : core data14 dataPacked14 34 = true :=
  numericU034 Numeric.ok_14_034_a4 Numeric.ok_14_034_a3 Numeric.ok_14_034_a2 Numeric.ok_14_034_a1
private theorem mean14_035 : core data14 dataPacked14 35 = true :=
  numericU035 Numeric.ok_14_035_a4 Numeric.ok_14_035_a3 Numeric.ok_14_035_a2 Numeric.ok_14_035_a1
private theorem mean14_036 : core data14 dataPacked14 36 = true :=
  numericU036 Numeric.ok_14_036_a4 Numeric.ok_14_036_a3 Numeric.ok_14_036_a2 Numeric.ok_14_036_a1
private theorem mean14_037 : core data14 dataPacked14 37 = true :=
  numericU037 Numeric.ok_14_037_a4 Numeric.ok_14_037_a3 Numeric.ok_14_037_a2 Numeric.ok_14_037_a1
private theorem mean14_038 : core data14 dataPacked14 38 = true :=
  numericU038 Numeric.ok_14_038_a4 Numeric.ok_14_038_a3 Numeric.ok_14_038_a2 Numeric.ok_14_038_a1
private theorem mean14_039 : core data14 dataPacked14 39 = true :=
  numericU039 Numeric.ok_14_039_a4 Numeric.ok_14_039_a3 Numeric.ok_14_039_a2 Numeric.ok_14_039_a1

theorem spanE14V032 : Segment data14 dataPacked14 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean14_032)
  (single mean14_033))
  (join 34 1 1
  (single mean14_034)
  (single mean14_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean14_036)
  (single mean14_037))
  (join 38 1 1
  (single mean14_038)
  (single mean14_039))))

private theorem mean14_040 : core data14 dataPacked14 40 = true :=
  numericU040 Numeric.ok_14_040_a4 Numeric.ok_14_040_a3 Numeric.ok_14_040_a2 Numeric.ok_14_040_a1
private theorem mean14_041 : core data14 dataPacked14 41 = true :=
  numericU041 Numeric.ok_14_041_a4 Numeric.ok_14_041_a3 Numeric.ok_14_041_a2 Numeric.ok_14_041_a1
private theorem mean14_042 : core data14 dataPacked14 42 = true :=
  numericU042 Numeric.ok_14_042_a4 Numeric.ok_14_042_a3 Numeric.ok_14_042_a2 Numeric.ok_14_042_a1
private theorem mean14_043 : core data14 dataPacked14 43 = true :=
  numericU043 Numeric.ok_14_043_a4 Numeric.ok_14_043_a3 Numeric.ok_14_043_a2 Numeric.ok_14_043_a1
private theorem mean14_044 : core data14 dataPacked14 44 = true :=
  numericU044 Numeric.ok_14_044_a4 Numeric.ok_14_044_a3 Numeric.ok_14_044_a2 Numeric.ok_14_044_a1
private theorem mean14_045 : core data14 dataPacked14 45 = true :=
  numericU045 Numeric.ok_14_045_a4 Numeric.ok_14_045_a3 Numeric.ok_14_045_a2 Numeric.ok_14_045_a1
private theorem mean14_046 : core data14 dataPacked14 46 = true :=
  numericU046 Numeric.ok_14_046_a4 Numeric.ok_14_046_a3 Numeric.ok_14_046_a2 Numeric.ok_14_046_a1
private theorem mean14_047 : core data14 dataPacked14 47 = true :=
  numericU047 Numeric.ok_14_047_a4 Numeric.ok_14_047_a3 Numeric.ok_14_047_a2 Numeric.ok_14_047_a1

theorem spanE14V040 : Segment data14 dataPacked14 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean14_040)
  (single mean14_041))
  (join 42 1 1
  (single mean14_042)
  (single mean14_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean14_044)
  (single mean14_045))
  (join 46 1 1
  (single mean14_046)
  (single mean14_047))))

private theorem mean14_048 : core data14 dataPacked14 48 = true :=
  numericU048 Numeric.ok_14_048_a4 Numeric.ok_14_048_a3 Numeric.ok_14_048_a2 Numeric.ok_14_048_a1
private theorem mean14_049 : core data14 dataPacked14 49 = true :=
  numericU049 Numeric.ok_14_049_a4 Numeric.ok_14_049_a3 Numeric.ok_14_049_a2 Numeric.ok_14_049_a1
private theorem mean14_050 : core data14 dataPacked14 50 = true :=
  numericU050 Numeric.ok_14_050_a4 Numeric.ok_14_050_a3 Numeric.ok_14_050_a2 Numeric.ok_14_050_a1
private theorem mean14_051 : core data14 dataPacked14 51 = true :=
  numericU051 Numeric.ok_14_051_a4 Numeric.ok_14_051_a3 Numeric.ok_14_051_a2 Numeric.ok_14_051_a1
private theorem mean14_052 : core data14 dataPacked14 52 = true :=
  numericU052 Numeric.ok_14_052_a4 Numeric.ok_14_052_a3 Numeric.ok_14_052_a2 Numeric.ok_14_052_a1
private theorem mean14_053 : core data14 dataPacked14 53 = true :=
  numericU053 Numeric.ok_14_053_a4 Numeric.ok_14_053_a3 Numeric.ok_14_053_a2 Numeric.ok_14_053_a1
private theorem mean14_054 : core data14 dataPacked14 54 = true :=
  numericU054 Numeric.ok_14_054_a4 Numeric.ok_14_054_a3 Numeric.ok_14_054_a2 Numeric.ok_14_054_a1
private theorem mean14_055 : core data14 dataPacked14 55 = true :=
  numericU055 Numeric.ok_14_055_a4 Numeric.ok_14_055_a3 Numeric.ok_14_055_a2 Numeric.ok_14_055_a1

theorem spanE14V048 : Segment data14 dataPacked14 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean14_048)
  (single mean14_049))
  (join 50 1 1
  (single mean14_050)
  (single mean14_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean14_052)
  (single mean14_053))
  (join 54 1 1
  (single mean14_054)
  (single mean14_055))))

private theorem mean14_056 : core data14 dataPacked14 56 = true :=
  numericU056 Numeric.ok_14_056_a4 Numeric.ok_14_056_a3 Numeric.ok_14_056_a2 Numeric.ok_14_056_a1
private theorem mean14_057 : core data14 dataPacked14 57 = true :=
  numericU057 Numeric.ok_14_057_a4 Numeric.ok_14_057_a3 Numeric.ok_14_057_a2 Numeric.ok_14_057_a1
private theorem mean14_058 : core data14 dataPacked14 58 = true :=
  numericU058 Numeric.ok_14_058_a4 Numeric.ok_14_058_a3 Numeric.ok_14_058_a2 Numeric.ok_14_058_a1
private theorem mean14_059 : core data14 dataPacked14 59 = true :=
  numericU059 Numeric.ok_14_059_a4 Numeric.ok_14_059_a3 Numeric.ok_14_059_a2 Numeric.ok_14_059_a1
private theorem mean14_060 : core data14 dataPacked14 60 = true :=
  numericU060 Numeric.ok_14_060_a4 Numeric.ok_14_060_a3 Numeric.ok_14_060_a2 Numeric.ok_14_060_a1
private theorem mean14_061 : core data14 dataPacked14 61 = true :=
  numericU061 Numeric.ok_14_061_a4 Numeric.ok_14_061_a3 Numeric.ok_14_061_a2 Numeric.ok_14_061_a1
private theorem mean14_062 : core data14 dataPacked14 62 = true :=
  numericU062 Numeric.ok_14_062_a4 Numeric.ok_14_062_a3 Numeric.ok_14_062_a2 Numeric.ok_14_062_a1
private theorem mean14_063 : core data14 dataPacked14 63 = true :=
  numericU063 Numeric.ok_14_063_a4 Numeric.ok_14_063_a3 Numeric.ok_14_063_a2 Numeric.ok_14_063_a1

theorem spanE14V056 : Segment data14 dataPacked14 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean14_056)
  (single mean14_057))
  (join 58 1 1
  (single mean14_058)
  (single mean14_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean14_060)
  (single mean14_061))
  (join 62 1 1
  (single mean14_062)
  (single mean14_063))))

private theorem mean14_064 : core data14 dataPacked14 64 = true :=
  numericU064 Numeric.ok_14_064_a4 Numeric.ok_14_064_a3 Numeric.ok_14_064_a2 Numeric.ok_14_064_a1
private theorem mean14_065 : core data14 dataPacked14 65 = true :=
  numericU065 Numeric.ok_14_065_a4 Numeric.ok_14_065_a3 Numeric.ok_14_065_a2 Numeric.ok_14_065_a1
private theorem mean14_066 : core data14 dataPacked14 66 = true :=
  numericU066 Numeric.ok_14_066_a4 Numeric.ok_14_066_a3 Numeric.ok_14_066_a2 Numeric.ok_14_066_a1
private theorem mean14_067 : core data14 dataPacked14 67 = true :=
  numericU067 Numeric.ok_14_067_a4 Numeric.ok_14_067_a3 Numeric.ok_14_067_a2 Numeric.ok_14_067_a1
private theorem mean14_068 : core data14 dataPacked14 68 = true :=
  numericU068 Numeric.ok_14_068_a4 Numeric.ok_14_068_a3 Numeric.ok_14_068_a2 Numeric.ok_14_068_a1
private theorem mean14_069 : core data14 dataPacked14 69 = true :=
  numericU069 Numeric.ok_14_069_a4 Numeric.ok_14_069_a3 Numeric.ok_14_069_a2 Numeric.ok_14_069_a1
private theorem mean14_070 : core data14 dataPacked14 70 = true :=
  numericU070 Numeric.ok_14_070_a4 Numeric.ok_14_070_a3 Numeric.ok_14_070_a2 Numeric.ok_14_070_a1
private theorem mean14_071 : core data14 dataPacked14 71 = true :=
  numericU071 Numeric.ok_14_071_a4 Numeric.ok_14_071_a3 Numeric.ok_14_071_a2 Numeric.ok_14_071_a1

theorem spanE14V064 : Segment data14 dataPacked14 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean14_064)
  (single mean14_065))
  (join 66 1 1
  (single mean14_066)
  (single mean14_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean14_068)
  (single mean14_069))
  (join 70 1 1
  (single mean14_070)
  (single mean14_071))))

private theorem mean14_072 : core data14 dataPacked14 72 = true :=
  numericU072 Numeric.ok_14_072_a4 Numeric.ok_14_072_a3 Numeric.ok_14_072_a2 Numeric.ok_14_072_a1
private theorem mean14_073 : core data14 dataPacked14 73 = true :=
  numericU073 Numeric.ok_14_073_a4 Numeric.ok_14_073_a3 Numeric.ok_14_073_a2 Numeric.ok_14_073_a1
private theorem mean14_074 : core data14 dataPacked14 74 = true :=
  numericU074 Numeric.ok_14_074_a4 Numeric.ok_14_074_a3 Numeric.ok_14_074_a2 Numeric.ok_14_074_a1
private theorem mean14_075 : core data14 dataPacked14 75 = true :=
  numericU075 Numeric.ok_14_075_a4 Numeric.ok_14_075_a3 Numeric.ok_14_075_a2 Numeric.ok_14_075_a1
private theorem mean14_076 : core data14 dataPacked14 76 = true :=
  numericU076 Numeric.ok_14_076_a4 Numeric.ok_14_076_a3 Numeric.ok_14_076_a2 Numeric.ok_14_076_a1
private theorem mean14_077 : core data14 dataPacked14 77 = true :=
  numericU077 Numeric.ok_14_077_a4 Numeric.ok_14_077_a3 Numeric.ok_14_077_a2 Numeric.ok_14_077_a1
private theorem mean14_078 : core data14 dataPacked14 78 = true :=
  numericU078 Numeric.ok_14_078_a4 Numeric.ok_14_078_a3 Numeric.ok_14_078_a2 Numeric.ok_14_078_a1
private theorem mean14_079 : core data14 dataPacked14 79 = true :=
  numericU079 Numeric.ok_14_079_a4 Numeric.ok_14_079_a3 Numeric.ok_14_079_a2 Numeric.ok_14_079_a1

theorem spanE14V072 : Segment data14 dataPacked14 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean14_072)
  (single mean14_073))
  (join 74 1 1
  (single mean14_074)
  (single mean14_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean14_076)
  (single mean14_077))
  (join 78 1 1
  (single mean14_078)
  (single mean14_079))))

private theorem mean14_080 : core data14 dataPacked14 80 = true :=
  numericU080 Numeric.ok_14_080_a4 Numeric.ok_14_080_a3 Numeric.ok_14_080_a2 Numeric.ok_14_080_a1
private theorem mean14_081 : core data14 dataPacked14 81 = true :=
  numericU081 Numeric.ok_14_081_a4 Numeric.ok_14_081_a3 Numeric.ok_14_081_a2 Numeric.ok_14_081_a1
private theorem mean14_082 : core data14 dataPacked14 82 = true :=
  numericU082 Numeric.ok_14_082_a4 Numeric.ok_14_082_a3 Numeric.ok_14_082_a2 Numeric.ok_14_082_a1
private theorem mean14_083 : core data14 dataPacked14 83 = true :=
  numericU083 Numeric.ok_14_083_a4 Numeric.ok_14_083_a3 Numeric.ok_14_083_a2 Numeric.ok_14_083_a1
private theorem mean14_084 : core data14 dataPacked14 84 = true :=
  numericU084 Numeric.ok_14_084_a4 Numeric.ok_14_084_a3 Numeric.ok_14_084_a2 Numeric.ok_14_084_a1
private theorem mean14_085 : core data14 dataPacked14 85 = true :=
  numericU085 Numeric.ok_14_085_a4 Numeric.ok_14_085_a3 Numeric.ok_14_085_a2 Numeric.ok_14_085_a1
private theorem mean14_086 : core data14 dataPacked14 86 = true :=
  numericU086 Numeric.ok_14_086_a4 Numeric.ok_14_086_a3 Numeric.ok_14_086_a2 Numeric.ok_14_086_a1
private theorem mean14_087 : core data14 dataPacked14 87 = true :=
  numericU087 Numeric.ok_14_087_a4 Numeric.ok_14_087_a3 Numeric.ok_14_087_a2 Numeric.ok_14_087_a1

theorem spanE14V080 : Segment data14 dataPacked14 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean14_080)
  (single mean14_081))
  (join 82 1 1
  (single mean14_082)
  (single mean14_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean14_084)
  (single mean14_085))
  (join 86 1 1
  (single mean14_086)
  (single mean14_087))))

private theorem mean14_088 : core data14 dataPacked14 88 = true :=
  numericU088 Numeric.ok_14_088_a4 Numeric.ok_14_088_a3 Numeric.ok_14_088_a2 Numeric.ok_14_088_a1
private theorem mean14_089 : core data14 dataPacked14 89 = true :=
  numericU089 Numeric.ok_14_089_a4 Numeric.ok_14_089_a3 Numeric.ok_14_089_a2 Numeric.ok_14_089_a1
private theorem mean14_090 : core data14 dataPacked14 90 = true :=
  numericU090 Numeric.ok_14_090_a4 Numeric.ok_14_090_a3 Numeric.ok_14_090_a2 Numeric.ok_14_090_a1
private theorem mean14_091 : core data14 dataPacked14 91 = true :=
  numericU091 Numeric.ok_14_091_a4 Numeric.ok_14_091_a3 Numeric.ok_14_091_a2 Numeric.ok_14_091_a1
private theorem mean14_092 : core data14 dataPacked14 92 = true :=
  numericU092 Numeric.ok_14_092_a4 Numeric.ok_14_092_a3 Numeric.ok_14_092_a2 Numeric.ok_14_092_a1
private theorem mean14_093 : core data14 dataPacked14 93 = true :=
  numericU093 Numeric.ok_14_093_a4 Numeric.ok_14_093_a3 Numeric.ok_14_093_a2 Numeric.ok_14_093_a1
private theorem mean14_094 : core data14 dataPacked14 94 = true :=
  numericU094 Numeric.ok_14_094_a4 Numeric.ok_14_094_a3 Numeric.ok_14_094_a2 Numeric.ok_14_094_a1
private theorem mean14_095 : core data14 dataPacked14 95 = true :=
  numericU095 Numeric.ok_14_095_a4 Numeric.ok_14_095_a3 Numeric.ok_14_095_a2 Numeric.ok_14_095_a1

theorem spanE14V088 : Segment data14 dataPacked14 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean14_088)
  (single mean14_089))
  (join 90 1 1
  (single mean14_090)
  (single mean14_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean14_092)
  (single mean14_093))
  (join 94 1 1
  (single mean14_094)
  (single mean14_095))))

private theorem mean14_096 : core data14 dataPacked14 96 = true :=
  numericU096 Numeric.ok_14_096_a4 Numeric.ok_14_096_a3 Numeric.ok_14_096_a2 Numeric.ok_14_096_a1
private theorem mean14_097 : core data14 dataPacked14 97 = true :=
  numericU097 Numeric.ok_14_097_a4 Numeric.ok_14_097_a3 Numeric.ok_14_097_a2 Numeric.ok_14_097_a1
private theorem mean14_098 : core data14 dataPacked14 98 = true :=
  numericU098 Numeric.ok_14_098_a4 Numeric.ok_14_098_a3 Numeric.ok_14_098_a2 Numeric.ok_14_098_a1
private theorem mean14_099 : core data14 dataPacked14 99 = true :=
  numericU099 Numeric.ok_14_099_a4 Numeric.ok_14_099_a3 Numeric.ok_14_099_a2 Numeric.ok_14_099_a1
private theorem mean14_100 : core data14 dataPacked14 100 = true :=
  numericU100 Numeric.ok_14_100_a4 Numeric.ok_14_100_a3 Numeric.ok_14_100_a2 Numeric.ok_14_100_b4 Numeric.ok_14_100_b3 Numeric.ok_14_100_b2
private theorem mean14_101 : core data14 dataPacked14 101 = true :=
  numericU101 Numeric.ok_14_101_a4 Numeric.ok_14_101_a3 Numeric.ok_14_101_a2 Numeric.ok_14_101_b4 Numeric.ok_14_101_b3 Numeric.ok_14_101_b2
private theorem mean14_102 : core data14 dataPacked14 102 = true :=
  numericU102 Numeric.ok_14_102_a4 Numeric.ok_14_102_a3 Numeric.ok_14_102_a2 Numeric.ok_14_102_b4 Numeric.ok_14_102_b3 Numeric.ok_14_102_b2
private theorem mean14_103 : core data14 dataPacked14 103 = true :=
  numericU103 Numeric.ok_14_103_a4 Numeric.ok_14_103_a3 Numeric.ok_14_103_a2 Numeric.ok_14_103_b4 Numeric.ok_14_103_b3 Numeric.ok_14_103_b2

theorem spanE14V096 : Segment data14 dataPacked14 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean14_096)
  (single mean14_097))
  (join 98 1 1
  (single mean14_098)
  (single mean14_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean14_100)
  (single mean14_101))
  (join 102 1 1
  (single mean14_102)
  (single mean14_103))))

private theorem mean14_104 : core data14 dataPacked14 104 = true :=
  numericU104 Numeric.ok_14_104_a4 Numeric.ok_14_104_a3 Numeric.ok_14_104_a2 Numeric.ok_14_104_b4 Numeric.ok_14_104_b3 Numeric.ok_14_104_b2
private theorem mean14_105 : core data14 dataPacked14 105 = true :=
  numericU105 Numeric.ok_14_105_a4 Numeric.ok_14_105_a3 Numeric.ok_14_105_a2 Numeric.ok_14_105_b4 Numeric.ok_14_105_b3 Numeric.ok_14_105_b2
private theorem mean14_106 : core data14 dataPacked14 106 = true :=
  numericU106 Numeric.ok_14_106_a4 Numeric.ok_14_106_a3 Numeric.ok_14_106_a2 Numeric.ok_14_106_b4 Numeric.ok_14_106_b3 Numeric.ok_14_106_b2
private theorem mean14_107 : core data14 dataPacked14 107 = true :=
  numericU107 Numeric.ok_14_107_a4 Numeric.ok_14_107_a3 Numeric.ok_14_107_a2 Numeric.ok_14_107_b4 Numeric.ok_14_107_b3 Numeric.ok_14_107_b2
private theorem mean14_108 : core data14 dataPacked14 108 = true :=
  numericU108 Numeric.ok_14_108_a4 Numeric.ok_14_108_a3 Numeric.ok_14_108_a2 Numeric.ok_14_108_b4 Numeric.ok_14_108_b3 Numeric.ok_14_108_b2
private theorem mean14_109 : core data14 dataPacked14 109 = true :=
  numericU109 Numeric.ok_14_109_a4 Numeric.ok_14_109_a3 Numeric.ok_14_109_a2 Numeric.ok_14_109_b4 Numeric.ok_14_109_b3 Numeric.ok_14_109_b2
private theorem mean14_110 : core data14 dataPacked14 110 = true :=
  numericU110 Numeric.ok_14_110_a4 Numeric.ok_14_110_a3 Numeric.ok_14_110_a2 Numeric.ok_14_110_b4 Numeric.ok_14_110_b3 Numeric.ok_14_110_b2
private theorem mean14_111 : core data14 dataPacked14 111 = true :=
  numericU111 Numeric.ok_14_111_a4 Numeric.ok_14_111_a3 Numeric.ok_14_111_a2 Numeric.ok_14_111_b4 Numeric.ok_14_111_b3 Numeric.ok_14_111_b2

theorem spanE14V104 : Segment data14 dataPacked14 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean14_104)
  (single mean14_105))
  (join 106 1 1
  (single mean14_106)
  (single mean14_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean14_108)
  (single mean14_109))
  (join 110 1 1
  (single mean14_110)
  (single mean14_111))))

private theorem mean14_112 : core data14 dataPacked14 112 = true :=
  numericU112 Numeric.ok_14_112_a4 Numeric.ok_14_112_a3 Numeric.ok_14_112_a2 Numeric.ok_14_112_b4 Numeric.ok_14_112_b3 Numeric.ok_14_112_b2
private theorem mean14_113 : core data14 dataPacked14 113 = true :=
  numericU113 Numeric.ok_14_113_a4 Numeric.ok_14_113_a3 Numeric.ok_14_113_a2 Numeric.ok_14_113_b4 Numeric.ok_14_113_b3 Numeric.ok_14_113_b2
private theorem mean14_114 : core data14 dataPacked14 114 = true :=
  numericU114 Numeric.ok_14_114_a4 Numeric.ok_14_114_a3 Numeric.ok_14_114_a2 Numeric.ok_14_114_b4 Numeric.ok_14_114_b3 Numeric.ok_14_114_b2
private theorem mean14_115 : core data14 dataPacked14 115 = true :=
  numericU115 Numeric.ok_14_115_a4 Numeric.ok_14_115_a3 Numeric.ok_14_115_a2 Numeric.ok_14_115_b4 Numeric.ok_14_115_b3 Numeric.ok_14_115_b2
private theorem mean14_116 : core data14 dataPacked14 116 = true :=
  numericU116 Numeric.ok_14_116_a4 Numeric.ok_14_116_a3 Numeric.ok_14_116_a2 Numeric.ok_14_116_b4 Numeric.ok_14_116_b3 Numeric.ok_14_116_b2
private theorem mean14_117 : core data14 dataPacked14 117 = true :=
  numericU117 Numeric.ok_14_117_a4 Numeric.ok_14_117_a3 Numeric.ok_14_117_a2 Numeric.ok_14_117_b4 Numeric.ok_14_117_b3 Numeric.ok_14_117_b2
private theorem mean14_118 : core data14 dataPacked14 118 = true :=
  numericU118 Numeric.ok_14_118_a4 Numeric.ok_14_118_a3 Numeric.ok_14_118_a2 Numeric.ok_14_118_b4 Numeric.ok_14_118_b3 Numeric.ok_14_118_b2
private theorem mean14_119 : core data14 dataPacked14 119 = true :=
  numericU119 Numeric.ok_14_119_a4 Numeric.ok_14_119_a3 Numeric.ok_14_119_a2 Numeric.ok_14_119_b4 Numeric.ok_14_119_b3 Numeric.ok_14_119_b2

theorem spanE14V112 : Segment data14 dataPacked14 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean14_112)
  (single mean14_113))
  (join 114 1 1
  (single mean14_114)
  (single mean14_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean14_116)
  (single mean14_117))
  (join 118 1 1
  (single mean14_118)
  (single mean14_119))))

private theorem mean14_120 : core data14 dataPacked14 120 = true :=
  numericU120 Numeric.ok_14_120_a4 Numeric.ok_14_120_a3 Numeric.ok_14_120_a2 Numeric.ok_14_120_b4 Numeric.ok_14_120_b3 Numeric.ok_14_120_b2
private theorem mean14_121 : core data14 dataPacked14 121 = true :=
  numericU121 Numeric.ok_14_121_a4 Numeric.ok_14_121_a3 Numeric.ok_14_121_a2 Numeric.ok_14_121_b4 Numeric.ok_14_121_b3 Numeric.ok_14_121_b2
private theorem mean14_122 : core data14 dataPacked14 122 = true :=
  numericU122 Numeric.ok_14_122_a4 Numeric.ok_14_122_a3 Numeric.ok_14_122_a2 Numeric.ok_14_122_b4 Numeric.ok_14_122_b3 Numeric.ok_14_122_b2
private theorem mean14_123 : core data14 dataPacked14 123 = true :=
  numericU123 Numeric.ok_14_123_a4 Numeric.ok_14_123_a3 Numeric.ok_14_123_a2 Numeric.ok_14_123_b4 Numeric.ok_14_123_b3 Numeric.ok_14_123_b2
private theorem mean14_124 : core data14 dataPacked14 124 = true :=
  numericU124 Numeric.ok_14_124_a4 Numeric.ok_14_124_a3 Numeric.ok_14_124_a2 Numeric.ok_14_124_b4 Numeric.ok_14_124_b3 Numeric.ok_14_124_b2
private theorem mean14_125 : core data14 dataPacked14 125 = true :=
  numericU125 Numeric.ok_14_125_a4 Numeric.ok_14_125_a3 Numeric.ok_14_125_a2 Numeric.ok_14_125_b4 Numeric.ok_14_125_b3 Numeric.ok_14_125_b2
private theorem mean14_126 : core data14 dataPacked14 126 = true :=
  numericU126 Numeric.ok_14_126_a4 Numeric.ok_14_126_a3 Numeric.ok_14_126_a2 Numeric.ok_14_126_b4 Numeric.ok_14_126_b3 Numeric.ok_14_126_b2
private theorem mean14_127 : core data14 dataPacked14 127 = true :=
  numericU127 Numeric.ok_14_127_a4 Numeric.ok_14_127_a3 Numeric.ok_14_127_a2 Numeric.ok_14_127_b4 Numeric.ok_14_127_b3 Numeric.ok_14_127_b2

theorem spanE14V120 : Segment data14 dataPacked14 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean14_120)
  (single mean14_121))
  (join 122 1 1
  (single mean14_122)
  (single mean14_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean14_124)
  (single mean14_125))
  (join 126 1 1
  (single mean14_126)
  (single mean14_127))))

private theorem mean14_128 : core data14 dataPacked14 128 = true :=
  numericU128 Numeric.ok_14_128_a4 Numeric.ok_14_128_a3 Numeric.ok_14_128_a2 Numeric.ok_14_128_b4 Numeric.ok_14_128_b3 Numeric.ok_14_128_b2
private theorem mean14_129 : core data14 dataPacked14 129 = true :=
  numericU129 Numeric.ok_14_129_a4 Numeric.ok_14_129_a3 Numeric.ok_14_129_a2 Numeric.ok_14_129_b4 Numeric.ok_14_129_b3 Numeric.ok_14_129_b2
private theorem mean14_130 : core data14 dataPacked14 130 = true :=
  numericU130 Numeric.ok_14_130_a4 Numeric.ok_14_130_a3 Numeric.ok_14_130_a2 Numeric.ok_14_130_b4 Numeric.ok_14_130_b3 Numeric.ok_14_130_b2
private theorem mean14_131 : core data14 dataPacked14 131 = true :=
  numericU131 Numeric.ok_14_131_a4 Numeric.ok_14_131_a3 Numeric.ok_14_131_a2 Numeric.ok_14_131_b4 Numeric.ok_14_131_b3 Numeric.ok_14_131_b2
private theorem mean14_132 : core data14 dataPacked14 132 = true :=
  numericU132 Numeric.ok_14_132_a4 Numeric.ok_14_132_a3 Numeric.ok_14_132_a2 Numeric.ok_14_132_b4 Numeric.ok_14_132_b3 Numeric.ok_14_132_b2
private theorem mean14_133 : core data14 dataPacked14 133 = true :=
  numericU133 Numeric.ok_14_133_a4 Numeric.ok_14_133_a3 Numeric.ok_14_133_a2 Numeric.ok_14_133_b4 Numeric.ok_14_133_b3 Numeric.ok_14_133_b2
private theorem mean14_134 : core data14 dataPacked14 134 = true :=
  numericU134 Numeric.ok_14_134_a4 Numeric.ok_14_134_a3 Numeric.ok_14_134_a2 Numeric.ok_14_134_b4 Numeric.ok_14_134_b3 Numeric.ok_14_134_b2
private theorem mean14_135 : core data14 dataPacked14 135 = true :=
  numericU135 Numeric.ok_14_135_a4 Numeric.ok_14_135_a3 Numeric.ok_14_135_a2 Numeric.ok_14_135_b4 Numeric.ok_14_135_b3 Numeric.ok_14_135_b2

theorem spanE14V128 : Segment data14 dataPacked14 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean14_128)
  (single mean14_129))
  (join 130 1 1
  (single mean14_130)
  (single mean14_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean14_132)
  (single mean14_133))
  (join 134 1 1
  (single mean14_134)
  (single mean14_135))))

private theorem mean14_136 : core data14 dataPacked14 136 = true :=
  numericU136 Numeric.ok_14_136_a4 Numeric.ok_14_136_a3 Numeric.ok_14_136_a2 Numeric.ok_14_136_b4 Numeric.ok_14_136_b3 Numeric.ok_14_136_b2
private theorem mean14_137 : core data14 dataPacked14 137 = true :=
  numericU137 Numeric.ok_14_137_a4 Numeric.ok_14_137_a3 Numeric.ok_14_137_a2 Numeric.ok_14_137_b4 Numeric.ok_14_137_b3 Numeric.ok_14_137_b2
private theorem mean14_138 : core data14 dataPacked14 138 = true :=
  numericU138 Numeric.ok_14_138_a4 Numeric.ok_14_138_a3 Numeric.ok_14_138_a2 Numeric.ok_14_138_b4 Numeric.ok_14_138_b3 Numeric.ok_14_138_b2
private theorem mean14_139 : core data14 dataPacked14 139 = true :=
  numericU139 Numeric.ok_14_139_a4 Numeric.ok_14_139_a3 Numeric.ok_14_139_a2 Numeric.ok_14_139_b4 Numeric.ok_14_139_b3 Numeric.ok_14_139_b2
private theorem mean14_140 : core data14 dataPacked14 140 = true :=
  numericU140 Numeric.ok_14_140_a4 Numeric.ok_14_140_a3 Numeric.ok_14_140_a2 Numeric.ok_14_140_b4 Numeric.ok_14_140_b3 Numeric.ok_14_140_b2
private theorem mean14_141 : core data14 dataPacked14 141 = true :=
  numericU141 Numeric.ok_14_141_a4 Numeric.ok_14_141_a3 Numeric.ok_14_141_a2 Numeric.ok_14_141_b4 Numeric.ok_14_141_b3 Numeric.ok_14_141_b2
private theorem mean14_142 : core data14 dataPacked14 142 = true :=
  numericU142 Numeric.ok_14_142_a4 Numeric.ok_14_142_a3 Numeric.ok_14_142_a2 Numeric.ok_14_142_b4 Numeric.ok_14_142_b3 Numeric.ok_14_142_b2
private theorem mean14_143 : core data14 dataPacked14 143 = true :=
  numericU143 Numeric.ok_14_143_a4 Numeric.ok_14_143_a3 Numeric.ok_14_143_a2 Numeric.ok_14_143_b4 Numeric.ok_14_143_b3 Numeric.ok_14_143_b2

theorem spanE14V136 : Segment data14 dataPacked14 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean14_136)
  (single mean14_137))
  (join 138 1 1
  (single mean14_138)
  (single mean14_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean14_140)
  (single mean14_141))
  (join 142 1 1
  (single mean14_142)
  (single mean14_143))))

private theorem mean14_144 : core data14 dataPacked14 144 = true :=
  numericU144 Numeric.ok_14_144_a4 Numeric.ok_14_144_a3 Numeric.ok_14_144_a2 Numeric.ok_14_144_b4 Numeric.ok_14_144_b3 Numeric.ok_14_144_b2
private theorem mean14_145 : core data14 dataPacked14 145 = true :=
  numericU145 Numeric.ok_14_145_a4 Numeric.ok_14_145_a3 Numeric.ok_14_145_a2 Numeric.ok_14_145_b4 Numeric.ok_14_145_b3 Numeric.ok_14_145_b2
private theorem mean14_146 : core data14 dataPacked14 146 = true :=
  numericU146 Numeric.ok_14_146_a4 Numeric.ok_14_146_a3 Numeric.ok_14_146_a2 Numeric.ok_14_146_b4 Numeric.ok_14_146_b3 Numeric.ok_14_146_b2
private theorem mean14_147 : core data14 dataPacked14 147 = true :=
  numericU147 Numeric.ok_14_147_a4 Numeric.ok_14_147_a3 Numeric.ok_14_147_a2 Numeric.ok_14_147_b4 Numeric.ok_14_147_b3 Numeric.ok_14_147_b2
private theorem mean14_148 : core data14 dataPacked14 148 = true :=
  numericU148 Numeric.ok_14_148_a4 Numeric.ok_14_148_a3 Numeric.ok_14_148_a2 Numeric.ok_14_148_b4 Numeric.ok_14_148_b3 Numeric.ok_14_148_b2
private theorem mean14_149 : core data14 dataPacked14 149 = true :=
  numericU149 Numeric.ok_14_149_a4 Numeric.ok_14_149_a3 Numeric.ok_14_149_a2 Numeric.ok_14_149_b4 Numeric.ok_14_149_b3 Numeric.ok_14_149_b2
private theorem mean14_150 : core data14 dataPacked14 150 = true :=
  numericU150 Numeric.ok_14_150_a4 Numeric.ok_14_150_a3 Numeric.ok_14_150_a2 Numeric.ok_14_150_b4 Numeric.ok_14_150_b3 Numeric.ok_14_150_b2
private theorem mean14_151 : core data14 dataPacked14 151 = true :=
  numericU151 Numeric.ok_14_151_a4 Numeric.ok_14_151_a3 Numeric.ok_14_151_a2 Numeric.ok_14_151_b4 Numeric.ok_14_151_b3 Numeric.ok_14_151_b2

theorem spanE14V144 : Segment data14 dataPacked14 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean14_144)
  (single mean14_145))
  (join 146 1 1
  (single mean14_146)
  (single mean14_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean14_148)
  (single mean14_149))
  (join 150 1 1
  (single mean14_150)
  (single mean14_151))))

private theorem mean14_152 : core data14 dataPacked14 152 = true :=
  numericU152 Numeric.ok_14_152_a4 Numeric.ok_14_152_a3 Numeric.ok_14_152_a2 Numeric.ok_14_152_b4 Numeric.ok_14_152_b3 Numeric.ok_14_152_b2
private theorem mean14_153 : core data14 dataPacked14 153 = true :=
  numericU153 Numeric.ok_14_153_a4 Numeric.ok_14_153_a3 Numeric.ok_14_153_a2 Numeric.ok_14_153_b4 Numeric.ok_14_153_b3 Numeric.ok_14_153_b2
private theorem mean14_154 : core data14 dataPacked14 154 = true :=
  numericU154 Numeric.ok_14_154_a4 Numeric.ok_14_154_a3 Numeric.ok_14_154_a2 Numeric.ok_14_154_b4 Numeric.ok_14_154_b3 Numeric.ok_14_154_b2
private theorem mean14_155 : core data14 dataPacked14 155 = true :=
  numericU155 Numeric.ok_14_155_a4 Numeric.ok_14_155_a3 Numeric.ok_14_155_a2 Numeric.ok_14_155_b4 Numeric.ok_14_155_b3 Numeric.ok_14_155_b2
private theorem mean14_156 : core data14 dataPacked14 156 = true :=
  numericU156 Numeric.ok_14_156_a4 Numeric.ok_14_156_a3 Numeric.ok_14_156_a2 Numeric.ok_14_156_b4 Numeric.ok_14_156_b3 Numeric.ok_14_156_b2
private theorem mean14_157 : core data14 dataPacked14 157 = true :=
  numericU157 Numeric.ok_14_157_a4 Numeric.ok_14_157_a3 Numeric.ok_14_157_a2 Numeric.ok_14_157_b4 Numeric.ok_14_157_b3 Numeric.ok_14_157_b2
private theorem mean14_158 : core data14 dataPacked14 158 = true :=
  numericU158 Numeric.ok_14_158_a4 Numeric.ok_14_158_a3 Numeric.ok_14_158_a2 Numeric.ok_14_158_b4 Numeric.ok_14_158_b3 Numeric.ok_14_158_b2
private theorem mean14_159 : core data14 dataPacked14 159 = true :=
  numericU159 Numeric.ok_14_159_a4 Numeric.ok_14_159_a3 Numeric.ok_14_159_a2 Numeric.ok_14_159_b4 Numeric.ok_14_159_b3 Numeric.ok_14_159_b2

theorem spanE14V152 : Segment data14 dataPacked14 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean14_152)
  (single mean14_153))
  (join 154 1 1
  (single mean14_154)
  (single mean14_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean14_156)
  (single mean14_157))
  (join 158 1 1
  (single mean14_158)
  (single mean14_159))))


end Reservations.Exterior.CertKernel.Ultra
