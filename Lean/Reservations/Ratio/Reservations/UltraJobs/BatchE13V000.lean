import Reservations.UltraData13
import Reservations.TestU000
import Reservations.TestU080
import Reservations.Numeric.E13V000
import Reservations.Numeric.E13V008
import Reservations.Numeric.E13V016
import Reservations.Numeric.E13V024
import Reservations.Numeric.E13V032
import Reservations.Numeric.E13V040
import Reservations.Numeric.E13V048
import Reservations.Numeric.E13V056
import Reservations.Numeric.E13V064
import Reservations.Numeric.E13V072
import Reservations.Numeric.E13V080
import Reservations.Numeric.E13V088
import Reservations.Numeric.E13V096
import Reservations.Numeric.E13V104
import Reservations.Numeric.E13V112
import Reservations.Numeric.E13V120
import Reservations.Numeric.E13V128
import Reservations.Numeric.E13V136

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean13_000 : core data13 dataPacked13 0 = true :=
  numericU000 Numeric.ok_13_000_a4 Numeric.ok_13_000_a3 Numeric.ok_13_000_a2 Numeric.ok_13_000_a1
private theorem mean13_001 : core data13 dataPacked13 1 = true :=
  numericU001 Numeric.ok_13_001_a4 Numeric.ok_13_001_a3 Numeric.ok_13_001_a2 Numeric.ok_13_001_a1
private theorem mean13_002 : core data13 dataPacked13 2 = true :=
  numericU002 Numeric.ok_13_002_a4 Numeric.ok_13_002_a3 Numeric.ok_13_002_a2 Numeric.ok_13_002_a1
private theorem mean13_003 : core data13 dataPacked13 3 = true :=
  numericU003 Numeric.ok_13_003_a4 Numeric.ok_13_003_a3 Numeric.ok_13_003_a2 Numeric.ok_13_003_a1
private theorem mean13_004 : core data13 dataPacked13 4 = true :=
  numericU004 Numeric.ok_13_004_a4 Numeric.ok_13_004_a3 Numeric.ok_13_004_a2 Numeric.ok_13_004_a1
private theorem mean13_005 : core data13 dataPacked13 5 = true :=
  numericU005 Numeric.ok_13_005_a4 Numeric.ok_13_005_a3 Numeric.ok_13_005_a2 Numeric.ok_13_005_a1
private theorem mean13_006 : core data13 dataPacked13 6 = true :=
  numericU006 Numeric.ok_13_006_a4 Numeric.ok_13_006_a3 Numeric.ok_13_006_a2 Numeric.ok_13_006_a1
private theorem mean13_007 : core data13 dataPacked13 7 = true :=
  numericU007 Numeric.ok_13_007_a4 Numeric.ok_13_007_a3 Numeric.ok_13_007_a2 Numeric.ok_13_007_a1

theorem spanE13V000 : Segment data13 dataPacked13 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean13_000)
  (single mean13_001))
  (join 2 1 1
  (single mean13_002)
  (single mean13_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean13_004)
  (single mean13_005))
  (join 6 1 1
  (single mean13_006)
  (single mean13_007))))

private theorem mean13_008 : core data13 dataPacked13 8 = true :=
  numericU008 Numeric.ok_13_008_a4 Numeric.ok_13_008_a3 Numeric.ok_13_008_a2 Numeric.ok_13_008_a1
private theorem mean13_009 : core data13 dataPacked13 9 = true :=
  numericU009 Numeric.ok_13_009_a4 Numeric.ok_13_009_a3 Numeric.ok_13_009_a2 Numeric.ok_13_009_a1
private theorem mean13_010 : core data13 dataPacked13 10 = true :=
  numericU010 Numeric.ok_13_010_a4 Numeric.ok_13_010_a3 Numeric.ok_13_010_a2 Numeric.ok_13_010_a1
private theorem mean13_011 : core data13 dataPacked13 11 = true :=
  numericU011 Numeric.ok_13_011_a4 Numeric.ok_13_011_a3 Numeric.ok_13_011_a2 Numeric.ok_13_011_a1
private theorem mean13_012 : core data13 dataPacked13 12 = true :=
  numericU012 Numeric.ok_13_012_a4 Numeric.ok_13_012_a3 Numeric.ok_13_012_a2 Numeric.ok_13_012_a1
private theorem mean13_013 : core data13 dataPacked13 13 = true :=
  numericU013 Numeric.ok_13_013_a4 Numeric.ok_13_013_a3 Numeric.ok_13_013_a2 Numeric.ok_13_013_a1
private theorem mean13_014 : core data13 dataPacked13 14 = true :=
  numericU014 Numeric.ok_13_014_a4 Numeric.ok_13_014_a3 Numeric.ok_13_014_a2 Numeric.ok_13_014_a1
private theorem mean13_015 : core data13 dataPacked13 15 = true :=
  numericU015 Numeric.ok_13_015_a4 Numeric.ok_13_015_a3 Numeric.ok_13_015_a2 Numeric.ok_13_015_a1

theorem spanE13V008 : Segment data13 dataPacked13 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean13_008)
  (single mean13_009))
  (join 10 1 1
  (single mean13_010)
  (single mean13_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean13_012)
  (single mean13_013))
  (join 14 1 1
  (single mean13_014)
  (single mean13_015))))

private theorem mean13_016 : core data13 dataPacked13 16 = true :=
  numericU016 Numeric.ok_13_016_a4 Numeric.ok_13_016_a3 Numeric.ok_13_016_a2 Numeric.ok_13_016_a1
private theorem mean13_017 : core data13 dataPacked13 17 = true :=
  numericU017 Numeric.ok_13_017_a4 Numeric.ok_13_017_a3 Numeric.ok_13_017_a2 Numeric.ok_13_017_a1
private theorem mean13_018 : core data13 dataPacked13 18 = true :=
  numericU018 Numeric.ok_13_018_a4 Numeric.ok_13_018_a3 Numeric.ok_13_018_a2 Numeric.ok_13_018_a1
private theorem mean13_019 : core data13 dataPacked13 19 = true :=
  numericU019 Numeric.ok_13_019_a4 Numeric.ok_13_019_a3 Numeric.ok_13_019_a2 Numeric.ok_13_019_a1
private theorem mean13_020 : core data13 dataPacked13 20 = true :=
  numericU020 Numeric.ok_13_020_a4 Numeric.ok_13_020_a3 Numeric.ok_13_020_a2 Numeric.ok_13_020_a1
private theorem mean13_021 : core data13 dataPacked13 21 = true :=
  numericU021 Numeric.ok_13_021_a4 Numeric.ok_13_021_a3 Numeric.ok_13_021_a2 Numeric.ok_13_021_a1
private theorem mean13_022 : core data13 dataPacked13 22 = true :=
  numericU022 Numeric.ok_13_022_a4 Numeric.ok_13_022_a3 Numeric.ok_13_022_a2 Numeric.ok_13_022_a1
private theorem mean13_023 : core data13 dataPacked13 23 = true :=
  numericU023 Numeric.ok_13_023_a4 Numeric.ok_13_023_a3 Numeric.ok_13_023_a2 Numeric.ok_13_023_a1

theorem spanE13V016 : Segment data13 dataPacked13 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean13_016)
  (single mean13_017))
  (join 18 1 1
  (single mean13_018)
  (single mean13_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean13_020)
  (single mean13_021))
  (join 22 1 1
  (single mean13_022)
  (single mean13_023))))

private theorem mean13_024 : core data13 dataPacked13 24 = true :=
  numericU024 Numeric.ok_13_024_a4 Numeric.ok_13_024_a3 Numeric.ok_13_024_a2 Numeric.ok_13_024_a1
private theorem mean13_025 : core data13 dataPacked13 25 = true :=
  numericU025 Numeric.ok_13_025_a4 Numeric.ok_13_025_a3 Numeric.ok_13_025_a2 Numeric.ok_13_025_a1
private theorem mean13_026 : core data13 dataPacked13 26 = true :=
  numericU026 Numeric.ok_13_026_a4 Numeric.ok_13_026_a3 Numeric.ok_13_026_a2 Numeric.ok_13_026_a1
private theorem mean13_027 : core data13 dataPacked13 27 = true :=
  numericU027 Numeric.ok_13_027_a4 Numeric.ok_13_027_a3 Numeric.ok_13_027_a2 Numeric.ok_13_027_a1
private theorem mean13_028 : core data13 dataPacked13 28 = true :=
  numericU028 Numeric.ok_13_028_a4 Numeric.ok_13_028_a3 Numeric.ok_13_028_a2 Numeric.ok_13_028_a1
private theorem mean13_029 : core data13 dataPacked13 29 = true :=
  numericU029 Numeric.ok_13_029_a4 Numeric.ok_13_029_a3 Numeric.ok_13_029_a2 Numeric.ok_13_029_a1
private theorem mean13_030 : core data13 dataPacked13 30 = true :=
  numericU030 Numeric.ok_13_030_a4 Numeric.ok_13_030_a3 Numeric.ok_13_030_a2 Numeric.ok_13_030_a1
private theorem mean13_031 : core data13 dataPacked13 31 = true :=
  numericU031 Numeric.ok_13_031_a4 Numeric.ok_13_031_a3 Numeric.ok_13_031_a2 Numeric.ok_13_031_a1

theorem spanE13V024 : Segment data13 dataPacked13 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean13_024)
  (single mean13_025))
  (join 26 1 1
  (single mean13_026)
  (single mean13_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean13_028)
  (single mean13_029))
  (join 30 1 1
  (single mean13_030)
  (single mean13_031))))

private theorem mean13_032 : core data13 dataPacked13 32 = true :=
  numericU032 Numeric.ok_13_032_a4 Numeric.ok_13_032_a3 Numeric.ok_13_032_a2 Numeric.ok_13_032_a1
private theorem mean13_033 : core data13 dataPacked13 33 = true :=
  numericU033 Numeric.ok_13_033_a4 Numeric.ok_13_033_a3 Numeric.ok_13_033_a2 Numeric.ok_13_033_a1
private theorem mean13_034 : core data13 dataPacked13 34 = true :=
  numericU034 Numeric.ok_13_034_a4 Numeric.ok_13_034_a3 Numeric.ok_13_034_a2 Numeric.ok_13_034_a1
private theorem mean13_035 : core data13 dataPacked13 35 = true :=
  numericU035 Numeric.ok_13_035_a4 Numeric.ok_13_035_a3 Numeric.ok_13_035_a2 Numeric.ok_13_035_a1
private theorem mean13_036 : core data13 dataPacked13 36 = true :=
  numericU036 Numeric.ok_13_036_a4 Numeric.ok_13_036_a3 Numeric.ok_13_036_a2 Numeric.ok_13_036_a1
private theorem mean13_037 : core data13 dataPacked13 37 = true :=
  numericU037 Numeric.ok_13_037_a4 Numeric.ok_13_037_a3 Numeric.ok_13_037_a2 Numeric.ok_13_037_a1
private theorem mean13_038 : core data13 dataPacked13 38 = true :=
  numericU038 Numeric.ok_13_038_a4 Numeric.ok_13_038_a3 Numeric.ok_13_038_a2 Numeric.ok_13_038_a1
private theorem mean13_039 : core data13 dataPacked13 39 = true :=
  numericU039 Numeric.ok_13_039_a4 Numeric.ok_13_039_a3 Numeric.ok_13_039_a2 Numeric.ok_13_039_a1

theorem spanE13V032 : Segment data13 dataPacked13 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean13_032)
  (single mean13_033))
  (join 34 1 1
  (single mean13_034)
  (single mean13_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean13_036)
  (single mean13_037))
  (join 38 1 1
  (single mean13_038)
  (single mean13_039))))

private theorem mean13_040 : core data13 dataPacked13 40 = true :=
  numericU040 Numeric.ok_13_040_a4 Numeric.ok_13_040_a3 Numeric.ok_13_040_a2 Numeric.ok_13_040_a1
private theorem mean13_041 : core data13 dataPacked13 41 = true :=
  numericU041 Numeric.ok_13_041_a4 Numeric.ok_13_041_a3 Numeric.ok_13_041_a2 Numeric.ok_13_041_a1
private theorem mean13_042 : core data13 dataPacked13 42 = true :=
  numericU042 Numeric.ok_13_042_a4 Numeric.ok_13_042_a3 Numeric.ok_13_042_a2 Numeric.ok_13_042_a1
private theorem mean13_043 : core data13 dataPacked13 43 = true :=
  numericU043 Numeric.ok_13_043_a4 Numeric.ok_13_043_a3 Numeric.ok_13_043_a2 Numeric.ok_13_043_a1
private theorem mean13_044 : core data13 dataPacked13 44 = true :=
  numericU044 Numeric.ok_13_044_a4 Numeric.ok_13_044_a3 Numeric.ok_13_044_a2 Numeric.ok_13_044_a1
private theorem mean13_045 : core data13 dataPacked13 45 = true :=
  numericU045 Numeric.ok_13_045_a4 Numeric.ok_13_045_a3 Numeric.ok_13_045_a2 Numeric.ok_13_045_a1
private theorem mean13_046 : core data13 dataPacked13 46 = true :=
  numericU046 Numeric.ok_13_046_a4 Numeric.ok_13_046_a3 Numeric.ok_13_046_a2 Numeric.ok_13_046_a1
private theorem mean13_047 : core data13 dataPacked13 47 = true :=
  numericU047 Numeric.ok_13_047_a4 Numeric.ok_13_047_a3 Numeric.ok_13_047_a2 Numeric.ok_13_047_a1

theorem spanE13V040 : Segment data13 dataPacked13 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean13_040)
  (single mean13_041))
  (join 42 1 1
  (single mean13_042)
  (single mean13_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean13_044)
  (single mean13_045))
  (join 46 1 1
  (single mean13_046)
  (single mean13_047))))

private theorem mean13_048 : core data13 dataPacked13 48 = true :=
  numericU048 Numeric.ok_13_048_a4 Numeric.ok_13_048_a3 Numeric.ok_13_048_a2 Numeric.ok_13_048_a1
private theorem mean13_049 : core data13 dataPacked13 49 = true :=
  numericU049 Numeric.ok_13_049_a4 Numeric.ok_13_049_a3 Numeric.ok_13_049_a2 Numeric.ok_13_049_a1
private theorem mean13_050 : core data13 dataPacked13 50 = true :=
  numericU050 Numeric.ok_13_050_a4 Numeric.ok_13_050_a3 Numeric.ok_13_050_a2 Numeric.ok_13_050_a1
private theorem mean13_051 : core data13 dataPacked13 51 = true :=
  numericU051 Numeric.ok_13_051_a4 Numeric.ok_13_051_a3 Numeric.ok_13_051_a2 Numeric.ok_13_051_a1
private theorem mean13_052 : core data13 dataPacked13 52 = true :=
  numericU052 Numeric.ok_13_052_a4 Numeric.ok_13_052_a3 Numeric.ok_13_052_a2 Numeric.ok_13_052_a1
private theorem mean13_053 : core data13 dataPacked13 53 = true :=
  numericU053 Numeric.ok_13_053_a4 Numeric.ok_13_053_a3 Numeric.ok_13_053_a2 Numeric.ok_13_053_a1
private theorem mean13_054 : core data13 dataPacked13 54 = true :=
  numericU054 Numeric.ok_13_054_a4 Numeric.ok_13_054_a3 Numeric.ok_13_054_a2 Numeric.ok_13_054_a1
private theorem mean13_055 : core data13 dataPacked13 55 = true :=
  numericU055 Numeric.ok_13_055_a4 Numeric.ok_13_055_a3 Numeric.ok_13_055_a2 Numeric.ok_13_055_a1

theorem spanE13V048 : Segment data13 dataPacked13 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean13_048)
  (single mean13_049))
  (join 50 1 1
  (single mean13_050)
  (single mean13_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean13_052)
  (single mean13_053))
  (join 54 1 1
  (single mean13_054)
  (single mean13_055))))

private theorem mean13_056 : core data13 dataPacked13 56 = true :=
  numericU056 Numeric.ok_13_056_a4 Numeric.ok_13_056_a3 Numeric.ok_13_056_a2 Numeric.ok_13_056_a1
private theorem mean13_057 : core data13 dataPacked13 57 = true :=
  numericU057 Numeric.ok_13_057_a4 Numeric.ok_13_057_a3 Numeric.ok_13_057_a2 Numeric.ok_13_057_a1
private theorem mean13_058 : core data13 dataPacked13 58 = true :=
  numericU058 Numeric.ok_13_058_a4 Numeric.ok_13_058_a3 Numeric.ok_13_058_a2 Numeric.ok_13_058_a1
private theorem mean13_059 : core data13 dataPacked13 59 = true :=
  numericU059 Numeric.ok_13_059_a4 Numeric.ok_13_059_a3 Numeric.ok_13_059_a2 Numeric.ok_13_059_a1
private theorem mean13_060 : core data13 dataPacked13 60 = true :=
  numericU060 Numeric.ok_13_060_a4 Numeric.ok_13_060_a3 Numeric.ok_13_060_a2 Numeric.ok_13_060_a1
private theorem mean13_061 : core data13 dataPacked13 61 = true :=
  numericU061 Numeric.ok_13_061_a4 Numeric.ok_13_061_a3 Numeric.ok_13_061_a2 Numeric.ok_13_061_a1
private theorem mean13_062 : core data13 dataPacked13 62 = true :=
  numericU062 Numeric.ok_13_062_a4 Numeric.ok_13_062_a3 Numeric.ok_13_062_a2 Numeric.ok_13_062_a1
private theorem mean13_063 : core data13 dataPacked13 63 = true :=
  numericU063 Numeric.ok_13_063_a4 Numeric.ok_13_063_a3 Numeric.ok_13_063_a2 Numeric.ok_13_063_a1

theorem spanE13V056 : Segment data13 dataPacked13 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean13_056)
  (single mean13_057))
  (join 58 1 1
  (single mean13_058)
  (single mean13_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean13_060)
  (single mean13_061))
  (join 62 1 1
  (single mean13_062)
  (single mean13_063))))

private theorem mean13_064 : core data13 dataPacked13 64 = true :=
  numericU064 Numeric.ok_13_064_a4 Numeric.ok_13_064_a3 Numeric.ok_13_064_a2 Numeric.ok_13_064_a1
private theorem mean13_065 : core data13 dataPacked13 65 = true :=
  numericU065 Numeric.ok_13_065_a4 Numeric.ok_13_065_a3 Numeric.ok_13_065_a2 Numeric.ok_13_065_a1
private theorem mean13_066 : core data13 dataPacked13 66 = true :=
  numericU066 Numeric.ok_13_066_a4 Numeric.ok_13_066_a3 Numeric.ok_13_066_a2 Numeric.ok_13_066_a1
private theorem mean13_067 : core data13 dataPacked13 67 = true :=
  numericU067 Numeric.ok_13_067_a4 Numeric.ok_13_067_a3 Numeric.ok_13_067_a2 Numeric.ok_13_067_a1
private theorem mean13_068 : core data13 dataPacked13 68 = true :=
  numericU068 Numeric.ok_13_068_a4 Numeric.ok_13_068_a3 Numeric.ok_13_068_a2 Numeric.ok_13_068_a1
private theorem mean13_069 : core data13 dataPacked13 69 = true :=
  numericU069 Numeric.ok_13_069_a4 Numeric.ok_13_069_a3 Numeric.ok_13_069_a2 Numeric.ok_13_069_a1
private theorem mean13_070 : core data13 dataPacked13 70 = true :=
  numericU070 Numeric.ok_13_070_a4 Numeric.ok_13_070_a3 Numeric.ok_13_070_a2 Numeric.ok_13_070_a1
private theorem mean13_071 : core data13 dataPacked13 71 = true :=
  numericU071 Numeric.ok_13_071_a4 Numeric.ok_13_071_a3 Numeric.ok_13_071_a2 Numeric.ok_13_071_a1

theorem spanE13V064 : Segment data13 dataPacked13 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean13_064)
  (single mean13_065))
  (join 66 1 1
  (single mean13_066)
  (single mean13_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean13_068)
  (single mean13_069))
  (join 70 1 1
  (single mean13_070)
  (single mean13_071))))

private theorem mean13_072 : core data13 dataPacked13 72 = true :=
  numericU072 Numeric.ok_13_072_a4 Numeric.ok_13_072_a3 Numeric.ok_13_072_a2 Numeric.ok_13_072_a1
private theorem mean13_073 : core data13 dataPacked13 73 = true :=
  numericU073 Numeric.ok_13_073_a4 Numeric.ok_13_073_a3 Numeric.ok_13_073_a2 Numeric.ok_13_073_a1
private theorem mean13_074 : core data13 dataPacked13 74 = true :=
  numericU074 Numeric.ok_13_074_a4 Numeric.ok_13_074_a3 Numeric.ok_13_074_a2 Numeric.ok_13_074_a1
private theorem mean13_075 : core data13 dataPacked13 75 = true :=
  numericU075 Numeric.ok_13_075_a4 Numeric.ok_13_075_a3 Numeric.ok_13_075_a2 Numeric.ok_13_075_a1
private theorem mean13_076 : core data13 dataPacked13 76 = true :=
  numericU076 Numeric.ok_13_076_a4 Numeric.ok_13_076_a3 Numeric.ok_13_076_a2 Numeric.ok_13_076_a1
private theorem mean13_077 : core data13 dataPacked13 77 = true :=
  numericU077 Numeric.ok_13_077_a4 Numeric.ok_13_077_a3 Numeric.ok_13_077_a2 Numeric.ok_13_077_a1
private theorem mean13_078 : core data13 dataPacked13 78 = true :=
  numericU078 Numeric.ok_13_078_a4 Numeric.ok_13_078_a3 Numeric.ok_13_078_a2 Numeric.ok_13_078_a1
private theorem mean13_079 : core data13 dataPacked13 79 = true :=
  numericU079 Numeric.ok_13_079_a4 Numeric.ok_13_079_a3 Numeric.ok_13_079_a2 Numeric.ok_13_079_a1

theorem spanE13V072 : Segment data13 dataPacked13 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean13_072)
  (single mean13_073))
  (join 74 1 1
  (single mean13_074)
  (single mean13_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean13_076)
  (single mean13_077))
  (join 78 1 1
  (single mean13_078)
  (single mean13_079))))

private theorem mean13_080 : core data13 dataPacked13 80 = true :=
  numericU080 Numeric.ok_13_080_a4 Numeric.ok_13_080_a3 Numeric.ok_13_080_a2 Numeric.ok_13_080_a1
private theorem mean13_081 : core data13 dataPacked13 81 = true :=
  numericU081 Numeric.ok_13_081_a4 Numeric.ok_13_081_a3 Numeric.ok_13_081_a2 Numeric.ok_13_081_a1
private theorem mean13_082 : core data13 dataPacked13 82 = true :=
  numericU082 Numeric.ok_13_082_a4 Numeric.ok_13_082_a3 Numeric.ok_13_082_a2 Numeric.ok_13_082_a1
private theorem mean13_083 : core data13 dataPacked13 83 = true :=
  numericU083 Numeric.ok_13_083_a4 Numeric.ok_13_083_a3 Numeric.ok_13_083_a2 Numeric.ok_13_083_a1
private theorem mean13_084 : core data13 dataPacked13 84 = true :=
  numericU084 Numeric.ok_13_084_a4 Numeric.ok_13_084_a3 Numeric.ok_13_084_a2 Numeric.ok_13_084_a1
private theorem mean13_085 : core data13 dataPacked13 85 = true :=
  numericU085 Numeric.ok_13_085_a4 Numeric.ok_13_085_a3 Numeric.ok_13_085_a2 Numeric.ok_13_085_a1
private theorem mean13_086 : core data13 dataPacked13 86 = true :=
  numericU086 Numeric.ok_13_086_a4 Numeric.ok_13_086_a3 Numeric.ok_13_086_a2 Numeric.ok_13_086_a1
private theorem mean13_087 : core data13 dataPacked13 87 = true :=
  numericU087 Numeric.ok_13_087_a4 Numeric.ok_13_087_a3 Numeric.ok_13_087_a2 Numeric.ok_13_087_a1

theorem spanE13V080 : Segment data13 dataPacked13 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean13_080)
  (single mean13_081))
  (join 82 1 1
  (single mean13_082)
  (single mean13_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean13_084)
  (single mean13_085))
  (join 86 1 1
  (single mean13_086)
  (single mean13_087))))

private theorem mean13_088 : core data13 dataPacked13 88 = true :=
  numericU088 Numeric.ok_13_088_a4 Numeric.ok_13_088_a3 Numeric.ok_13_088_a2 Numeric.ok_13_088_a1
private theorem mean13_089 : core data13 dataPacked13 89 = true :=
  numericU089 Numeric.ok_13_089_a4 Numeric.ok_13_089_a3 Numeric.ok_13_089_a2 Numeric.ok_13_089_a1
private theorem mean13_090 : core data13 dataPacked13 90 = true :=
  numericU090 Numeric.ok_13_090_a4 Numeric.ok_13_090_a3 Numeric.ok_13_090_a2 Numeric.ok_13_090_a1
private theorem mean13_091 : core data13 dataPacked13 91 = true :=
  numericU091 Numeric.ok_13_091_a4 Numeric.ok_13_091_a3 Numeric.ok_13_091_a2 Numeric.ok_13_091_a1
private theorem mean13_092 : core data13 dataPacked13 92 = true :=
  numericU092 Numeric.ok_13_092_a4 Numeric.ok_13_092_a3 Numeric.ok_13_092_a2 Numeric.ok_13_092_a1
private theorem mean13_093 : core data13 dataPacked13 93 = true :=
  numericU093 Numeric.ok_13_093_a4 Numeric.ok_13_093_a3 Numeric.ok_13_093_a2 Numeric.ok_13_093_a1
private theorem mean13_094 : core data13 dataPacked13 94 = true :=
  numericU094 Numeric.ok_13_094_a4 Numeric.ok_13_094_a3 Numeric.ok_13_094_a2 Numeric.ok_13_094_a1
private theorem mean13_095 : core data13 dataPacked13 95 = true :=
  numericU095 Numeric.ok_13_095_a4 Numeric.ok_13_095_a3 Numeric.ok_13_095_a2 Numeric.ok_13_095_a1

theorem spanE13V088 : Segment data13 dataPacked13 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean13_088)
  (single mean13_089))
  (join 90 1 1
  (single mean13_090)
  (single mean13_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean13_092)
  (single mean13_093))
  (join 94 1 1
  (single mean13_094)
  (single mean13_095))))

private theorem mean13_096 : core data13 dataPacked13 96 = true :=
  numericU096 Numeric.ok_13_096_a4 Numeric.ok_13_096_a3 Numeric.ok_13_096_a2 Numeric.ok_13_096_a1
private theorem mean13_097 : core data13 dataPacked13 97 = true :=
  numericU097 Numeric.ok_13_097_a4 Numeric.ok_13_097_a3 Numeric.ok_13_097_a2 Numeric.ok_13_097_a1
private theorem mean13_098 : core data13 dataPacked13 98 = true :=
  numericU098 Numeric.ok_13_098_a4 Numeric.ok_13_098_a3 Numeric.ok_13_098_a2 Numeric.ok_13_098_a1
private theorem mean13_099 : core data13 dataPacked13 99 = true :=
  numericU099 Numeric.ok_13_099_a4 Numeric.ok_13_099_a3 Numeric.ok_13_099_a2 Numeric.ok_13_099_a1
private theorem mean13_100 : core data13 dataPacked13 100 = true :=
  numericU100 Numeric.ok_13_100_a4 Numeric.ok_13_100_a3 Numeric.ok_13_100_a2 Numeric.ok_13_100_b4 Numeric.ok_13_100_b3 Numeric.ok_13_100_b2
private theorem mean13_101 : core data13 dataPacked13 101 = true :=
  numericU101 Numeric.ok_13_101_a4 Numeric.ok_13_101_a3 Numeric.ok_13_101_a2 Numeric.ok_13_101_b4 Numeric.ok_13_101_b3 Numeric.ok_13_101_b2
private theorem mean13_102 : core data13 dataPacked13 102 = true :=
  numericU102 Numeric.ok_13_102_a4 Numeric.ok_13_102_a3 Numeric.ok_13_102_a2 Numeric.ok_13_102_b4 Numeric.ok_13_102_b3 Numeric.ok_13_102_b2
private theorem mean13_103 : core data13 dataPacked13 103 = true :=
  numericU103 Numeric.ok_13_103_a4 Numeric.ok_13_103_a3 Numeric.ok_13_103_a2 Numeric.ok_13_103_b4 Numeric.ok_13_103_b3 Numeric.ok_13_103_b2

theorem spanE13V096 : Segment data13 dataPacked13 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean13_096)
  (single mean13_097))
  (join 98 1 1
  (single mean13_098)
  (single mean13_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean13_100)
  (single mean13_101))
  (join 102 1 1
  (single mean13_102)
  (single mean13_103))))

private theorem mean13_104 : core data13 dataPacked13 104 = true :=
  numericU104 Numeric.ok_13_104_a4 Numeric.ok_13_104_a3 Numeric.ok_13_104_a2 Numeric.ok_13_104_b4 Numeric.ok_13_104_b3 Numeric.ok_13_104_b2
private theorem mean13_105 : core data13 dataPacked13 105 = true :=
  numericU105 Numeric.ok_13_105_a4 Numeric.ok_13_105_a3 Numeric.ok_13_105_a2 Numeric.ok_13_105_b4 Numeric.ok_13_105_b3 Numeric.ok_13_105_b2
private theorem mean13_106 : core data13 dataPacked13 106 = true :=
  numericU106 Numeric.ok_13_106_a4 Numeric.ok_13_106_a3 Numeric.ok_13_106_a2 Numeric.ok_13_106_b4 Numeric.ok_13_106_b3 Numeric.ok_13_106_b2
private theorem mean13_107 : core data13 dataPacked13 107 = true :=
  numericU107 Numeric.ok_13_107_a4 Numeric.ok_13_107_a3 Numeric.ok_13_107_a2 Numeric.ok_13_107_b4 Numeric.ok_13_107_b3 Numeric.ok_13_107_b2
private theorem mean13_108 : core data13 dataPacked13 108 = true :=
  numericU108 Numeric.ok_13_108_a4 Numeric.ok_13_108_a3 Numeric.ok_13_108_a2 Numeric.ok_13_108_b4 Numeric.ok_13_108_b3 Numeric.ok_13_108_b2
private theorem mean13_109 : core data13 dataPacked13 109 = true :=
  numericU109 Numeric.ok_13_109_a4 Numeric.ok_13_109_a3 Numeric.ok_13_109_a2 Numeric.ok_13_109_b4 Numeric.ok_13_109_b3 Numeric.ok_13_109_b2
private theorem mean13_110 : core data13 dataPacked13 110 = true :=
  numericU110 Numeric.ok_13_110_a4 Numeric.ok_13_110_a3 Numeric.ok_13_110_a2 Numeric.ok_13_110_b4 Numeric.ok_13_110_b3 Numeric.ok_13_110_b2
private theorem mean13_111 : core data13 dataPacked13 111 = true :=
  numericU111 Numeric.ok_13_111_a4 Numeric.ok_13_111_a3 Numeric.ok_13_111_a2 Numeric.ok_13_111_b4 Numeric.ok_13_111_b3 Numeric.ok_13_111_b2

theorem spanE13V104 : Segment data13 dataPacked13 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean13_104)
  (single mean13_105))
  (join 106 1 1
  (single mean13_106)
  (single mean13_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean13_108)
  (single mean13_109))
  (join 110 1 1
  (single mean13_110)
  (single mean13_111))))

private theorem mean13_112 : core data13 dataPacked13 112 = true :=
  numericU112 Numeric.ok_13_112_a4 Numeric.ok_13_112_a3 Numeric.ok_13_112_a2 Numeric.ok_13_112_b4 Numeric.ok_13_112_b3 Numeric.ok_13_112_b2
private theorem mean13_113 : core data13 dataPacked13 113 = true :=
  numericU113 Numeric.ok_13_113_a4 Numeric.ok_13_113_a3 Numeric.ok_13_113_a2 Numeric.ok_13_113_b4 Numeric.ok_13_113_b3 Numeric.ok_13_113_b2
private theorem mean13_114 : core data13 dataPacked13 114 = true :=
  numericU114 Numeric.ok_13_114_a4 Numeric.ok_13_114_a3 Numeric.ok_13_114_a2 Numeric.ok_13_114_b4 Numeric.ok_13_114_b3 Numeric.ok_13_114_b2
private theorem mean13_115 : core data13 dataPacked13 115 = true :=
  numericU115 Numeric.ok_13_115_a4 Numeric.ok_13_115_a3 Numeric.ok_13_115_a2 Numeric.ok_13_115_b4 Numeric.ok_13_115_b3 Numeric.ok_13_115_b2
private theorem mean13_116 : core data13 dataPacked13 116 = true :=
  numericU116 Numeric.ok_13_116_a4 Numeric.ok_13_116_a3 Numeric.ok_13_116_a2 Numeric.ok_13_116_b4 Numeric.ok_13_116_b3 Numeric.ok_13_116_b2
private theorem mean13_117 : core data13 dataPacked13 117 = true :=
  numericU117 Numeric.ok_13_117_a4 Numeric.ok_13_117_a3 Numeric.ok_13_117_a2 Numeric.ok_13_117_b4 Numeric.ok_13_117_b3 Numeric.ok_13_117_b2
private theorem mean13_118 : core data13 dataPacked13 118 = true :=
  numericU118 Numeric.ok_13_118_a4 Numeric.ok_13_118_a3 Numeric.ok_13_118_a2 Numeric.ok_13_118_b4 Numeric.ok_13_118_b3 Numeric.ok_13_118_b2
private theorem mean13_119 : core data13 dataPacked13 119 = true :=
  numericU119 Numeric.ok_13_119_a4 Numeric.ok_13_119_a3 Numeric.ok_13_119_a2 Numeric.ok_13_119_b4 Numeric.ok_13_119_b3 Numeric.ok_13_119_b2

theorem spanE13V112 : Segment data13 dataPacked13 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean13_112)
  (single mean13_113))
  (join 114 1 1
  (single mean13_114)
  (single mean13_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean13_116)
  (single mean13_117))
  (join 118 1 1
  (single mean13_118)
  (single mean13_119))))

private theorem mean13_120 : core data13 dataPacked13 120 = true :=
  numericU120 Numeric.ok_13_120_a4 Numeric.ok_13_120_a3 Numeric.ok_13_120_a2 Numeric.ok_13_120_b4 Numeric.ok_13_120_b3 Numeric.ok_13_120_b2
private theorem mean13_121 : core data13 dataPacked13 121 = true :=
  numericU121 Numeric.ok_13_121_a4 Numeric.ok_13_121_a3 Numeric.ok_13_121_a2 Numeric.ok_13_121_b4 Numeric.ok_13_121_b3 Numeric.ok_13_121_b2
private theorem mean13_122 : core data13 dataPacked13 122 = true :=
  numericU122 Numeric.ok_13_122_a4 Numeric.ok_13_122_a3 Numeric.ok_13_122_a2 Numeric.ok_13_122_b4 Numeric.ok_13_122_b3 Numeric.ok_13_122_b2
private theorem mean13_123 : core data13 dataPacked13 123 = true :=
  numericU123 Numeric.ok_13_123_a4 Numeric.ok_13_123_a3 Numeric.ok_13_123_a2 Numeric.ok_13_123_b4 Numeric.ok_13_123_b3 Numeric.ok_13_123_b2
private theorem mean13_124 : core data13 dataPacked13 124 = true :=
  numericU124 Numeric.ok_13_124_a4 Numeric.ok_13_124_a3 Numeric.ok_13_124_a2 Numeric.ok_13_124_b4 Numeric.ok_13_124_b3 Numeric.ok_13_124_b2
private theorem mean13_125 : core data13 dataPacked13 125 = true :=
  numericU125 Numeric.ok_13_125_a4 Numeric.ok_13_125_a3 Numeric.ok_13_125_a2 Numeric.ok_13_125_b4 Numeric.ok_13_125_b3 Numeric.ok_13_125_b2
private theorem mean13_126 : core data13 dataPacked13 126 = true :=
  numericU126 Numeric.ok_13_126_a4 Numeric.ok_13_126_a3 Numeric.ok_13_126_a2 Numeric.ok_13_126_b4 Numeric.ok_13_126_b3 Numeric.ok_13_126_b2
private theorem mean13_127 : core data13 dataPacked13 127 = true :=
  numericU127 Numeric.ok_13_127_a4 Numeric.ok_13_127_a3 Numeric.ok_13_127_a2 Numeric.ok_13_127_b4 Numeric.ok_13_127_b3 Numeric.ok_13_127_b2

theorem spanE13V120 : Segment data13 dataPacked13 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean13_120)
  (single mean13_121))
  (join 122 1 1
  (single mean13_122)
  (single mean13_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean13_124)
  (single mean13_125))
  (join 126 1 1
  (single mean13_126)
  (single mean13_127))))

private theorem mean13_128 : core data13 dataPacked13 128 = true :=
  numericU128 Numeric.ok_13_128_a4 Numeric.ok_13_128_a3 Numeric.ok_13_128_a2 Numeric.ok_13_128_b4 Numeric.ok_13_128_b3 Numeric.ok_13_128_b2
private theorem mean13_129 : core data13 dataPacked13 129 = true :=
  numericU129 Numeric.ok_13_129_a4 Numeric.ok_13_129_a3 Numeric.ok_13_129_a2 Numeric.ok_13_129_b4 Numeric.ok_13_129_b3 Numeric.ok_13_129_b2
private theorem mean13_130 : core data13 dataPacked13 130 = true :=
  numericU130 Numeric.ok_13_130_a4 Numeric.ok_13_130_a3 Numeric.ok_13_130_a2 Numeric.ok_13_130_b4 Numeric.ok_13_130_b3 Numeric.ok_13_130_b2
private theorem mean13_131 : core data13 dataPacked13 131 = true :=
  numericU131 Numeric.ok_13_131_a4 Numeric.ok_13_131_a3 Numeric.ok_13_131_a2 Numeric.ok_13_131_b4 Numeric.ok_13_131_b3 Numeric.ok_13_131_b2
private theorem mean13_132 : core data13 dataPacked13 132 = true :=
  numericU132 Numeric.ok_13_132_a4 Numeric.ok_13_132_a3 Numeric.ok_13_132_a2 Numeric.ok_13_132_b4 Numeric.ok_13_132_b3 Numeric.ok_13_132_b2
private theorem mean13_133 : core data13 dataPacked13 133 = true :=
  numericU133 Numeric.ok_13_133_a4 Numeric.ok_13_133_a3 Numeric.ok_13_133_a2 Numeric.ok_13_133_b4 Numeric.ok_13_133_b3 Numeric.ok_13_133_b2
private theorem mean13_134 : core data13 dataPacked13 134 = true :=
  numericU134 Numeric.ok_13_134_a4 Numeric.ok_13_134_a3 Numeric.ok_13_134_a2 Numeric.ok_13_134_b4 Numeric.ok_13_134_b3 Numeric.ok_13_134_b2
private theorem mean13_135 : core data13 dataPacked13 135 = true :=
  numericU135 Numeric.ok_13_135_a4 Numeric.ok_13_135_a3 Numeric.ok_13_135_a2 Numeric.ok_13_135_b4 Numeric.ok_13_135_b3 Numeric.ok_13_135_b2

theorem spanE13V128 : Segment data13 dataPacked13 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean13_128)
  (single mean13_129))
  (join 130 1 1
  (single mean13_130)
  (single mean13_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean13_132)
  (single mean13_133))
  (join 134 1 1
  (single mean13_134)
  (single mean13_135))))

private theorem mean13_136 : core data13 dataPacked13 136 = true :=
  numericU136 Numeric.ok_13_136_a4 Numeric.ok_13_136_a3 Numeric.ok_13_136_a2 Numeric.ok_13_136_b4 Numeric.ok_13_136_b3 Numeric.ok_13_136_b2
private theorem mean13_137 : core data13 dataPacked13 137 = true :=
  numericU137 Numeric.ok_13_137_a4 Numeric.ok_13_137_a3 Numeric.ok_13_137_a2 Numeric.ok_13_137_b4 Numeric.ok_13_137_b3 Numeric.ok_13_137_b2
private theorem mean13_138 : core data13 dataPacked13 138 = true :=
  numericU138 Numeric.ok_13_138_a4 Numeric.ok_13_138_a3 Numeric.ok_13_138_a2 Numeric.ok_13_138_b4 Numeric.ok_13_138_b3 Numeric.ok_13_138_b2
private theorem mean13_139 : core data13 dataPacked13 139 = true :=
  numericU139 Numeric.ok_13_139_a4 Numeric.ok_13_139_a3 Numeric.ok_13_139_a2 Numeric.ok_13_139_b4 Numeric.ok_13_139_b3 Numeric.ok_13_139_b2
private theorem mean13_140 : core data13 dataPacked13 140 = true :=
  numericU140 Numeric.ok_13_140_a4 Numeric.ok_13_140_a3 Numeric.ok_13_140_a2 Numeric.ok_13_140_b4 Numeric.ok_13_140_b3 Numeric.ok_13_140_b2
private theorem mean13_141 : core data13 dataPacked13 141 = true :=
  numericU141 Numeric.ok_13_141_a4 Numeric.ok_13_141_a3 Numeric.ok_13_141_a2 Numeric.ok_13_141_b4 Numeric.ok_13_141_b3 Numeric.ok_13_141_b2
private theorem mean13_142 : core data13 dataPacked13 142 = true :=
  numericU142 Numeric.ok_13_142_a4 Numeric.ok_13_142_a3 Numeric.ok_13_142_a2 Numeric.ok_13_142_b4 Numeric.ok_13_142_b3 Numeric.ok_13_142_b2
private theorem mean13_143 : core data13 dataPacked13 143 = true :=
  numericU143 Numeric.ok_13_143_a4 Numeric.ok_13_143_a3 Numeric.ok_13_143_a2 Numeric.ok_13_143_b4 Numeric.ok_13_143_b3 Numeric.ok_13_143_b2

theorem spanE13V136 : Segment data13 dataPacked13 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean13_136)
  (single mean13_137))
  (join 138 1 1
  (single mean13_138)
  (single mean13_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean13_140)
  (single mean13_141))
  (join 142 1 1
  (single mean13_142)
  (single mean13_143))))


end Reservations.Exterior.CertKernel.Ultra
