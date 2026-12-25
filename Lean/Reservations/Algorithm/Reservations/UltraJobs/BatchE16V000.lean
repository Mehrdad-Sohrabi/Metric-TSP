import Reservations.UltraData16
import Reservations.TestU000
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E16V000
import Reservations.Numeric.E16V008
import Reservations.Numeric.E16V016
import Reservations.Numeric.E16V024
import Reservations.Numeric.E16V032
import Reservations.Numeric.E16V040
import Reservations.Numeric.E16V048
import Reservations.Numeric.E16V056
import Reservations.Numeric.E16V064
import Reservations.Numeric.E16V072
import Reservations.Numeric.E16V080
import Reservations.Numeric.E16V088
import Reservations.Numeric.E16V096
import Reservations.Numeric.E16V104
import Reservations.Numeric.E16V112
import Reservations.Numeric.E16V120
import Reservations.Numeric.E16V128
import Reservations.Numeric.E16V136
import Reservations.Numeric.E16V144
import Reservations.Numeric.E16V152
import Reservations.Numeric.E16V160
import Reservations.Numeric.E16V168

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean16_000 : core data16 dataPacked16 0 = true :=
  numericU000 Numeric.ok_16_000_a4 Numeric.ok_16_000_a3 Numeric.ok_16_000_a2 Numeric.ok_16_000_a1
private theorem mean16_001 : core data16 dataPacked16 1 = true :=
  numericU001 Numeric.ok_16_001_a4 Numeric.ok_16_001_a3 Numeric.ok_16_001_a2 Numeric.ok_16_001_a1
private theorem mean16_002 : core data16 dataPacked16 2 = true :=
  numericU002 Numeric.ok_16_002_a4 Numeric.ok_16_002_a3 Numeric.ok_16_002_a2 Numeric.ok_16_002_a1
private theorem mean16_003 : core data16 dataPacked16 3 = true :=
  numericU003 Numeric.ok_16_003_a4 Numeric.ok_16_003_a3 Numeric.ok_16_003_a2 Numeric.ok_16_003_a1
private theorem mean16_004 : core data16 dataPacked16 4 = true :=
  numericU004 Numeric.ok_16_004_a4 Numeric.ok_16_004_a3 Numeric.ok_16_004_a2 Numeric.ok_16_004_a1
private theorem mean16_005 : core data16 dataPacked16 5 = true :=
  numericU005 Numeric.ok_16_005_a4 Numeric.ok_16_005_a3 Numeric.ok_16_005_a2 Numeric.ok_16_005_a1
private theorem mean16_006 : core data16 dataPacked16 6 = true :=
  numericU006 Numeric.ok_16_006_a4 Numeric.ok_16_006_a3 Numeric.ok_16_006_a2 Numeric.ok_16_006_a1
private theorem mean16_007 : core data16 dataPacked16 7 = true :=
  numericU007 Numeric.ok_16_007_a4 Numeric.ok_16_007_a3 Numeric.ok_16_007_a2 Numeric.ok_16_007_a1

theorem spanE16V000 : Segment data16 dataPacked16 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean16_000)
  (single mean16_001))
  (join 2 1 1
  (single mean16_002)
  (single mean16_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean16_004)
  (single mean16_005))
  (join 6 1 1
  (single mean16_006)
  (single mean16_007))))

private theorem mean16_008 : core data16 dataPacked16 8 = true :=
  numericU008 Numeric.ok_16_008_a4 Numeric.ok_16_008_a3 Numeric.ok_16_008_a2 Numeric.ok_16_008_a1
private theorem mean16_009 : core data16 dataPacked16 9 = true :=
  numericU009 Numeric.ok_16_009_a4 Numeric.ok_16_009_a3 Numeric.ok_16_009_a2 Numeric.ok_16_009_a1
private theorem mean16_010 : core data16 dataPacked16 10 = true :=
  numericU010 Numeric.ok_16_010_a4 Numeric.ok_16_010_a3 Numeric.ok_16_010_a2 Numeric.ok_16_010_a1
private theorem mean16_011 : core data16 dataPacked16 11 = true :=
  numericU011 Numeric.ok_16_011_a4 Numeric.ok_16_011_a3 Numeric.ok_16_011_a2 Numeric.ok_16_011_a1
private theorem mean16_012 : core data16 dataPacked16 12 = true :=
  numericU012 Numeric.ok_16_012_a4 Numeric.ok_16_012_a3 Numeric.ok_16_012_a2 Numeric.ok_16_012_a1
private theorem mean16_013 : core data16 dataPacked16 13 = true :=
  numericU013 Numeric.ok_16_013_a4 Numeric.ok_16_013_a3 Numeric.ok_16_013_a2 Numeric.ok_16_013_a1
private theorem mean16_014 : core data16 dataPacked16 14 = true :=
  numericU014 Numeric.ok_16_014_a4 Numeric.ok_16_014_a3 Numeric.ok_16_014_a2 Numeric.ok_16_014_a1
private theorem mean16_015 : core data16 dataPacked16 15 = true :=
  numericU015 Numeric.ok_16_015_a4 Numeric.ok_16_015_a3 Numeric.ok_16_015_a2 Numeric.ok_16_015_a1

theorem spanE16V008 : Segment data16 dataPacked16 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean16_008)
  (single mean16_009))
  (join 10 1 1
  (single mean16_010)
  (single mean16_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean16_012)
  (single mean16_013))
  (join 14 1 1
  (single mean16_014)
  (single mean16_015))))

private theorem mean16_016 : core data16 dataPacked16 16 = true :=
  numericU016 Numeric.ok_16_016_a4 Numeric.ok_16_016_a3 Numeric.ok_16_016_a2 Numeric.ok_16_016_a1
private theorem mean16_017 : core data16 dataPacked16 17 = true :=
  numericU017 Numeric.ok_16_017_a4 Numeric.ok_16_017_a3 Numeric.ok_16_017_a2 Numeric.ok_16_017_a1
private theorem mean16_018 : core data16 dataPacked16 18 = true :=
  numericU018 Numeric.ok_16_018_a4 Numeric.ok_16_018_a3 Numeric.ok_16_018_a2 Numeric.ok_16_018_a1
private theorem mean16_019 : core data16 dataPacked16 19 = true :=
  numericU019 Numeric.ok_16_019_a4 Numeric.ok_16_019_a3 Numeric.ok_16_019_a2 Numeric.ok_16_019_a1
private theorem mean16_020 : core data16 dataPacked16 20 = true :=
  numericU020 Numeric.ok_16_020_a4 Numeric.ok_16_020_a3 Numeric.ok_16_020_a2 Numeric.ok_16_020_a1
private theorem mean16_021 : core data16 dataPacked16 21 = true :=
  numericU021 Numeric.ok_16_021_a4 Numeric.ok_16_021_a3 Numeric.ok_16_021_a2 Numeric.ok_16_021_a1
private theorem mean16_022 : core data16 dataPacked16 22 = true :=
  numericU022 Numeric.ok_16_022_a4 Numeric.ok_16_022_a3 Numeric.ok_16_022_a2 Numeric.ok_16_022_a1
private theorem mean16_023 : core data16 dataPacked16 23 = true :=
  numericU023 Numeric.ok_16_023_a4 Numeric.ok_16_023_a3 Numeric.ok_16_023_a2 Numeric.ok_16_023_a1

theorem spanE16V016 : Segment data16 dataPacked16 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean16_016)
  (single mean16_017))
  (join 18 1 1
  (single mean16_018)
  (single mean16_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean16_020)
  (single mean16_021))
  (join 22 1 1
  (single mean16_022)
  (single mean16_023))))

private theorem mean16_024 : core data16 dataPacked16 24 = true :=
  numericU024 Numeric.ok_16_024_a4 Numeric.ok_16_024_a3 Numeric.ok_16_024_a2 Numeric.ok_16_024_a1
private theorem mean16_025 : core data16 dataPacked16 25 = true :=
  numericU025 Numeric.ok_16_025_a4 Numeric.ok_16_025_a3 Numeric.ok_16_025_a2 Numeric.ok_16_025_a1
private theorem mean16_026 : core data16 dataPacked16 26 = true :=
  numericU026 Numeric.ok_16_026_a4 Numeric.ok_16_026_a3 Numeric.ok_16_026_a2 Numeric.ok_16_026_a1
private theorem mean16_027 : core data16 dataPacked16 27 = true :=
  numericU027 Numeric.ok_16_027_a4 Numeric.ok_16_027_a3 Numeric.ok_16_027_a2 Numeric.ok_16_027_a1
private theorem mean16_028 : core data16 dataPacked16 28 = true :=
  numericU028 Numeric.ok_16_028_a4 Numeric.ok_16_028_a3 Numeric.ok_16_028_a2 Numeric.ok_16_028_a1
private theorem mean16_029 : core data16 dataPacked16 29 = true :=
  numericU029 Numeric.ok_16_029_a4 Numeric.ok_16_029_a3 Numeric.ok_16_029_a2 Numeric.ok_16_029_a1
private theorem mean16_030 : core data16 dataPacked16 30 = true :=
  numericU030 Numeric.ok_16_030_a4 Numeric.ok_16_030_a3 Numeric.ok_16_030_a2 Numeric.ok_16_030_a1
private theorem mean16_031 : core data16 dataPacked16 31 = true :=
  numericU031 Numeric.ok_16_031_a4 Numeric.ok_16_031_a3 Numeric.ok_16_031_a2 Numeric.ok_16_031_a1

theorem spanE16V024 : Segment data16 dataPacked16 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean16_024)
  (single mean16_025))
  (join 26 1 1
  (single mean16_026)
  (single mean16_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean16_028)
  (single mean16_029))
  (join 30 1 1
  (single mean16_030)
  (single mean16_031))))

private theorem mean16_032 : core data16 dataPacked16 32 = true :=
  numericU032 Numeric.ok_16_032_a4 Numeric.ok_16_032_a3 Numeric.ok_16_032_a2 Numeric.ok_16_032_a1
private theorem mean16_033 : core data16 dataPacked16 33 = true :=
  numericU033 Numeric.ok_16_033_a4 Numeric.ok_16_033_a3 Numeric.ok_16_033_a2 Numeric.ok_16_033_a1
private theorem mean16_034 : core data16 dataPacked16 34 = true :=
  numericU034 Numeric.ok_16_034_a4 Numeric.ok_16_034_a3 Numeric.ok_16_034_a2 Numeric.ok_16_034_a1
private theorem mean16_035 : core data16 dataPacked16 35 = true :=
  numericU035 Numeric.ok_16_035_a4 Numeric.ok_16_035_a3 Numeric.ok_16_035_a2 Numeric.ok_16_035_a1
private theorem mean16_036 : core data16 dataPacked16 36 = true :=
  numericU036 Numeric.ok_16_036_a4 Numeric.ok_16_036_a3 Numeric.ok_16_036_a2 Numeric.ok_16_036_a1
private theorem mean16_037 : core data16 dataPacked16 37 = true :=
  numericU037 Numeric.ok_16_037_a4 Numeric.ok_16_037_a3 Numeric.ok_16_037_a2 Numeric.ok_16_037_a1
private theorem mean16_038 : core data16 dataPacked16 38 = true :=
  numericU038 Numeric.ok_16_038_a4 Numeric.ok_16_038_a3 Numeric.ok_16_038_a2 Numeric.ok_16_038_a1
private theorem mean16_039 : core data16 dataPacked16 39 = true :=
  numericU039 Numeric.ok_16_039_a4 Numeric.ok_16_039_a3 Numeric.ok_16_039_a2 Numeric.ok_16_039_a1

theorem spanE16V032 : Segment data16 dataPacked16 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean16_032)
  (single mean16_033))
  (join 34 1 1
  (single mean16_034)
  (single mean16_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean16_036)
  (single mean16_037))
  (join 38 1 1
  (single mean16_038)
  (single mean16_039))))

private theorem mean16_040 : core data16 dataPacked16 40 = true :=
  numericU040 Numeric.ok_16_040_a4 Numeric.ok_16_040_a3 Numeric.ok_16_040_a2 Numeric.ok_16_040_a1
private theorem mean16_041 : core data16 dataPacked16 41 = true :=
  numericU041 Numeric.ok_16_041_a4 Numeric.ok_16_041_a3 Numeric.ok_16_041_a2 Numeric.ok_16_041_a1
private theorem mean16_042 : core data16 dataPacked16 42 = true :=
  numericU042 Numeric.ok_16_042_a4 Numeric.ok_16_042_a3 Numeric.ok_16_042_a2 Numeric.ok_16_042_a1
private theorem mean16_043 : core data16 dataPacked16 43 = true :=
  numericU043 Numeric.ok_16_043_a4 Numeric.ok_16_043_a3 Numeric.ok_16_043_a2 Numeric.ok_16_043_a1
private theorem mean16_044 : core data16 dataPacked16 44 = true :=
  numericU044 Numeric.ok_16_044_a4 Numeric.ok_16_044_a3 Numeric.ok_16_044_a2 Numeric.ok_16_044_a1
private theorem mean16_045 : core data16 dataPacked16 45 = true :=
  numericU045 Numeric.ok_16_045_a4 Numeric.ok_16_045_a3 Numeric.ok_16_045_a2 Numeric.ok_16_045_a1
private theorem mean16_046 : core data16 dataPacked16 46 = true :=
  numericU046 Numeric.ok_16_046_a4 Numeric.ok_16_046_a3 Numeric.ok_16_046_a2 Numeric.ok_16_046_a1
private theorem mean16_047 : core data16 dataPacked16 47 = true :=
  numericU047 Numeric.ok_16_047_a4 Numeric.ok_16_047_a3 Numeric.ok_16_047_a2 Numeric.ok_16_047_a1

theorem spanE16V040 : Segment data16 dataPacked16 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean16_040)
  (single mean16_041))
  (join 42 1 1
  (single mean16_042)
  (single mean16_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean16_044)
  (single mean16_045))
  (join 46 1 1
  (single mean16_046)
  (single mean16_047))))

private theorem mean16_048 : core data16 dataPacked16 48 = true :=
  numericU048 Numeric.ok_16_048_a4 Numeric.ok_16_048_a3 Numeric.ok_16_048_a2 Numeric.ok_16_048_a1
private theorem mean16_049 : core data16 dataPacked16 49 = true :=
  numericU049 Numeric.ok_16_049_a4 Numeric.ok_16_049_a3 Numeric.ok_16_049_a2 Numeric.ok_16_049_a1
private theorem mean16_050 : core data16 dataPacked16 50 = true :=
  numericU050 Numeric.ok_16_050_a4 Numeric.ok_16_050_a3 Numeric.ok_16_050_a2 Numeric.ok_16_050_a1
private theorem mean16_051 : core data16 dataPacked16 51 = true :=
  numericU051 Numeric.ok_16_051_a4 Numeric.ok_16_051_a3 Numeric.ok_16_051_a2 Numeric.ok_16_051_a1
private theorem mean16_052 : core data16 dataPacked16 52 = true :=
  numericU052 Numeric.ok_16_052_a4 Numeric.ok_16_052_a3 Numeric.ok_16_052_a2 Numeric.ok_16_052_a1
private theorem mean16_053 : core data16 dataPacked16 53 = true :=
  numericU053 Numeric.ok_16_053_a4 Numeric.ok_16_053_a3 Numeric.ok_16_053_a2 Numeric.ok_16_053_a1
private theorem mean16_054 : core data16 dataPacked16 54 = true :=
  numericU054 Numeric.ok_16_054_a4 Numeric.ok_16_054_a3 Numeric.ok_16_054_a2 Numeric.ok_16_054_a1
private theorem mean16_055 : core data16 dataPacked16 55 = true :=
  numericU055 Numeric.ok_16_055_a4 Numeric.ok_16_055_a3 Numeric.ok_16_055_a2 Numeric.ok_16_055_a1

theorem spanE16V048 : Segment data16 dataPacked16 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean16_048)
  (single mean16_049))
  (join 50 1 1
  (single mean16_050)
  (single mean16_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean16_052)
  (single mean16_053))
  (join 54 1 1
  (single mean16_054)
  (single mean16_055))))

private theorem mean16_056 : core data16 dataPacked16 56 = true :=
  numericU056 Numeric.ok_16_056_a4 Numeric.ok_16_056_a3 Numeric.ok_16_056_a2 Numeric.ok_16_056_a1
private theorem mean16_057 : core data16 dataPacked16 57 = true :=
  numericU057 Numeric.ok_16_057_a4 Numeric.ok_16_057_a3 Numeric.ok_16_057_a2 Numeric.ok_16_057_a1
private theorem mean16_058 : core data16 dataPacked16 58 = true :=
  numericU058 Numeric.ok_16_058_a4 Numeric.ok_16_058_a3 Numeric.ok_16_058_a2 Numeric.ok_16_058_a1
private theorem mean16_059 : core data16 dataPacked16 59 = true :=
  numericU059 Numeric.ok_16_059_a4 Numeric.ok_16_059_a3 Numeric.ok_16_059_a2 Numeric.ok_16_059_a1
private theorem mean16_060 : core data16 dataPacked16 60 = true :=
  numericU060 Numeric.ok_16_060_a4 Numeric.ok_16_060_a3 Numeric.ok_16_060_a2 Numeric.ok_16_060_a1
private theorem mean16_061 : core data16 dataPacked16 61 = true :=
  numericU061 Numeric.ok_16_061_a4 Numeric.ok_16_061_a3 Numeric.ok_16_061_a2 Numeric.ok_16_061_a1
private theorem mean16_062 : core data16 dataPacked16 62 = true :=
  numericU062 Numeric.ok_16_062_a4 Numeric.ok_16_062_a3 Numeric.ok_16_062_a2 Numeric.ok_16_062_a1
private theorem mean16_063 : core data16 dataPacked16 63 = true :=
  numericU063 Numeric.ok_16_063_a4 Numeric.ok_16_063_a3 Numeric.ok_16_063_a2 Numeric.ok_16_063_a1

theorem spanE16V056 : Segment data16 dataPacked16 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean16_056)
  (single mean16_057))
  (join 58 1 1
  (single mean16_058)
  (single mean16_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean16_060)
  (single mean16_061))
  (join 62 1 1
  (single mean16_062)
  (single mean16_063))))

private theorem mean16_064 : core data16 dataPacked16 64 = true :=
  numericU064 Numeric.ok_16_064_a4 Numeric.ok_16_064_a3 Numeric.ok_16_064_a2 Numeric.ok_16_064_a1
private theorem mean16_065 : core data16 dataPacked16 65 = true :=
  numericU065 Numeric.ok_16_065_a4 Numeric.ok_16_065_a3 Numeric.ok_16_065_a2 Numeric.ok_16_065_a1
private theorem mean16_066 : core data16 dataPacked16 66 = true :=
  numericU066 Numeric.ok_16_066_a4 Numeric.ok_16_066_a3 Numeric.ok_16_066_a2 Numeric.ok_16_066_a1
private theorem mean16_067 : core data16 dataPacked16 67 = true :=
  numericU067 Numeric.ok_16_067_a4 Numeric.ok_16_067_a3 Numeric.ok_16_067_a2 Numeric.ok_16_067_a1
private theorem mean16_068 : core data16 dataPacked16 68 = true :=
  numericU068 Numeric.ok_16_068_a4 Numeric.ok_16_068_a3 Numeric.ok_16_068_a2 Numeric.ok_16_068_a1
private theorem mean16_069 : core data16 dataPacked16 69 = true :=
  numericU069 Numeric.ok_16_069_a4 Numeric.ok_16_069_a3 Numeric.ok_16_069_a2 Numeric.ok_16_069_a1
private theorem mean16_070 : core data16 dataPacked16 70 = true :=
  numericU070 Numeric.ok_16_070_a4 Numeric.ok_16_070_a3 Numeric.ok_16_070_a2 Numeric.ok_16_070_a1
private theorem mean16_071 : core data16 dataPacked16 71 = true :=
  numericU071 Numeric.ok_16_071_a4 Numeric.ok_16_071_a3 Numeric.ok_16_071_a2 Numeric.ok_16_071_a1

theorem spanE16V064 : Segment data16 dataPacked16 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean16_064)
  (single mean16_065))
  (join 66 1 1
  (single mean16_066)
  (single mean16_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean16_068)
  (single mean16_069))
  (join 70 1 1
  (single mean16_070)
  (single mean16_071))))

private theorem mean16_072 : core data16 dataPacked16 72 = true :=
  numericU072 Numeric.ok_16_072_a4 Numeric.ok_16_072_a3 Numeric.ok_16_072_a2 Numeric.ok_16_072_a1
private theorem mean16_073 : core data16 dataPacked16 73 = true :=
  numericU073 Numeric.ok_16_073_a4 Numeric.ok_16_073_a3 Numeric.ok_16_073_a2 Numeric.ok_16_073_a1
private theorem mean16_074 : core data16 dataPacked16 74 = true :=
  numericU074 Numeric.ok_16_074_a4 Numeric.ok_16_074_a3 Numeric.ok_16_074_a2 Numeric.ok_16_074_a1
private theorem mean16_075 : core data16 dataPacked16 75 = true :=
  numericU075 Numeric.ok_16_075_a4 Numeric.ok_16_075_a3 Numeric.ok_16_075_a2 Numeric.ok_16_075_a1
private theorem mean16_076 : core data16 dataPacked16 76 = true :=
  numericU076 Numeric.ok_16_076_a4 Numeric.ok_16_076_a3 Numeric.ok_16_076_a2 Numeric.ok_16_076_a1
private theorem mean16_077 : core data16 dataPacked16 77 = true :=
  numericU077 Numeric.ok_16_077_a4 Numeric.ok_16_077_a3 Numeric.ok_16_077_a2 Numeric.ok_16_077_a1
private theorem mean16_078 : core data16 dataPacked16 78 = true :=
  numericU078 Numeric.ok_16_078_a4 Numeric.ok_16_078_a3 Numeric.ok_16_078_a2 Numeric.ok_16_078_a1
private theorem mean16_079 : core data16 dataPacked16 79 = true :=
  numericU079 Numeric.ok_16_079_a4 Numeric.ok_16_079_a3 Numeric.ok_16_079_a2 Numeric.ok_16_079_a1

theorem spanE16V072 : Segment data16 dataPacked16 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean16_072)
  (single mean16_073))
  (join 74 1 1
  (single mean16_074)
  (single mean16_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean16_076)
  (single mean16_077))
  (join 78 1 1
  (single mean16_078)
  (single mean16_079))))

private theorem mean16_080 : core data16 dataPacked16 80 = true :=
  numericU080 Numeric.ok_16_080_a4 Numeric.ok_16_080_a3 Numeric.ok_16_080_a2 Numeric.ok_16_080_a1
private theorem mean16_081 : core data16 dataPacked16 81 = true :=
  numericU081 Numeric.ok_16_081_a4 Numeric.ok_16_081_a3 Numeric.ok_16_081_a2 Numeric.ok_16_081_a1
private theorem mean16_082 : core data16 dataPacked16 82 = true :=
  numericU082 Numeric.ok_16_082_a4 Numeric.ok_16_082_a3 Numeric.ok_16_082_a2 Numeric.ok_16_082_a1
private theorem mean16_083 : core data16 dataPacked16 83 = true :=
  numericU083 Numeric.ok_16_083_a4 Numeric.ok_16_083_a3 Numeric.ok_16_083_a2 Numeric.ok_16_083_a1
private theorem mean16_084 : core data16 dataPacked16 84 = true :=
  numericU084 Numeric.ok_16_084_a4 Numeric.ok_16_084_a3 Numeric.ok_16_084_a2 Numeric.ok_16_084_a1
private theorem mean16_085 : core data16 dataPacked16 85 = true :=
  numericU085 Numeric.ok_16_085_a4 Numeric.ok_16_085_a3 Numeric.ok_16_085_a2 Numeric.ok_16_085_a1
private theorem mean16_086 : core data16 dataPacked16 86 = true :=
  numericU086 Numeric.ok_16_086_a4 Numeric.ok_16_086_a3 Numeric.ok_16_086_a2 Numeric.ok_16_086_a1
private theorem mean16_087 : core data16 dataPacked16 87 = true :=
  numericU087 Numeric.ok_16_087_a4 Numeric.ok_16_087_a3 Numeric.ok_16_087_a2 Numeric.ok_16_087_a1

theorem spanE16V080 : Segment data16 dataPacked16 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean16_080)
  (single mean16_081))
  (join 82 1 1
  (single mean16_082)
  (single mean16_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean16_084)
  (single mean16_085))
  (join 86 1 1
  (single mean16_086)
  (single mean16_087))))

private theorem mean16_088 : core data16 dataPacked16 88 = true :=
  numericU088 Numeric.ok_16_088_a4 Numeric.ok_16_088_a3 Numeric.ok_16_088_a2 Numeric.ok_16_088_a1
private theorem mean16_089 : core data16 dataPacked16 89 = true :=
  numericU089 Numeric.ok_16_089_a4 Numeric.ok_16_089_a3 Numeric.ok_16_089_a2 Numeric.ok_16_089_a1
private theorem mean16_090 : core data16 dataPacked16 90 = true :=
  numericU090 Numeric.ok_16_090_a4 Numeric.ok_16_090_a3 Numeric.ok_16_090_a2 Numeric.ok_16_090_a1
private theorem mean16_091 : core data16 dataPacked16 91 = true :=
  numericU091 Numeric.ok_16_091_a4 Numeric.ok_16_091_a3 Numeric.ok_16_091_a2 Numeric.ok_16_091_a1
private theorem mean16_092 : core data16 dataPacked16 92 = true :=
  numericU092 Numeric.ok_16_092_a4 Numeric.ok_16_092_a3 Numeric.ok_16_092_a2 Numeric.ok_16_092_a1
private theorem mean16_093 : core data16 dataPacked16 93 = true :=
  numericU093 Numeric.ok_16_093_a4 Numeric.ok_16_093_a3 Numeric.ok_16_093_a2 Numeric.ok_16_093_a1
private theorem mean16_094 : core data16 dataPacked16 94 = true :=
  numericU094 Numeric.ok_16_094_a4 Numeric.ok_16_094_a3 Numeric.ok_16_094_a2 Numeric.ok_16_094_a1
private theorem mean16_095 : core data16 dataPacked16 95 = true :=
  numericU095 Numeric.ok_16_095_a4 Numeric.ok_16_095_a3 Numeric.ok_16_095_a2 Numeric.ok_16_095_a1

theorem spanE16V088 : Segment data16 dataPacked16 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean16_088)
  (single mean16_089))
  (join 90 1 1
  (single mean16_090)
  (single mean16_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean16_092)
  (single mean16_093))
  (join 94 1 1
  (single mean16_094)
  (single mean16_095))))

private theorem mean16_096 : core data16 dataPacked16 96 = true :=
  numericU096 Numeric.ok_16_096_a4 Numeric.ok_16_096_a3 Numeric.ok_16_096_a2 Numeric.ok_16_096_a1
private theorem mean16_097 : core data16 dataPacked16 97 = true :=
  numericU097 Numeric.ok_16_097_a4 Numeric.ok_16_097_a3 Numeric.ok_16_097_a2 Numeric.ok_16_097_a1
private theorem mean16_098 : core data16 dataPacked16 98 = true :=
  numericU098 Numeric.ok_16_098_a4 Numeric.ok_16_098_a3 Numeric.ok_16_098_a2 Numeric.ok_16_098_a1
private theorem mean16_099 : core data16 dataPacked16 99 = true :=
  numericU099 Numeric.ok_16_099_a4 Numeric.ok_16_099_a3 Numeric.ok_16_099_a2 Numeric.ok_16_099_a1
private theorem mean16_100 : core data16 dataPacked16 100 = true :=
  numericU100 Numeric.ok_16_100_a4 Numeric.ok_16_100_a3 Numeric.ok_16_100_a2 Numeric.ok_16_100_b4 Numeric.ok_16_100_b3 Numeric.ok_16_100_b2
private theorem mean16_101 : core data16 dataPacked16 101 = true :=
  numericU101 Numeric.ok_16_101_a4 Numeric.ok_16_101_a3 Numeric.ok_16_101_a2 Numeric.ok_16_101_b4 Numeric.ok_16_101_b3 Numeric.ok_16_101_b2
private theorem mean16_102 : core data16 dataPacked16 102 = true :=
  numericU102 Numeric.ok_16_102_a4 Numeric.ok_16_102_a3 Numeric.ok_16_102_a2 Numeric.ok_16_102_b4 Numeric.ok_16_102_b3 Numeric.ok_16_102_b2
private theorem mean16_103 : core data16 dataPacked16 103 = true :=
  numericU103 Numeric.ok_16_103_a4 Numeric.ok_16_103_a3 Numeric.ok_16_103_a2 Numeric.ok_16_103_b4 Numeric.ok_16_103_b3 Numeric.ok_16_103_b2

theorem spanE16V096 : Segment data16 dataPacked16 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean16_096)
  (single mean16_097))
  (join 98 1 1
  (single mean16_098)
  (single mean16_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean16_100)
  (single mean16_101))
  (join 102 1 1
  (single mean16_102)
  (single mean16_103))))

private theorem mean16_104 : core data16 dataPacked16 104 = true :=
  numericU104 Numeric.ok_16_104_a4 Numeric.ok_16_104_a3 Numeric.ok_16_104_a2 Numeric.ok_16_104_b4 Numeric.ok_16_104_b3 Numeric.ok_16_104_b2
private theorem mean16_105 : core data16 dataPacked16 105 = true :=
  numericU105 Numeric.ok_16_105_a4 Numeric.ok_16_105_a3 Numeric.ok_16_105_a2 Numeric.ok_16_105_b4 Numeric.ok_16_105_b3 Numeric.ok_16_105_b2
private theorem mean16_106 : core data16 dataPacked16 106 = true :=
  numericU106 Numeric.ok_16_106_a4 Numeric.ok_16_106_a3 Numeric.ok_16_106_a2 Numeric.ok_16_106_b4 Numeric.ok_16_106_b3 Numeric.ok_16_106_b2
private theorem mean16_107 : core data16 dataPacked16 107 = true :=
  numericU107 Numeric.ok_16_107_a4 Numeric.ok_16_107_a3 Numeric.ok_16_107_a2 Numeric.ok_16_107_b4 Numeric.ok_16_107_b3 Numeric.ok_16_107_b2
private theorem mean16_108 : core data16 dataPacked16 108 = true :=
  numericU108 Numeric.ok_16_108_a4 Numeric.ok_16_108_a3 Numeric.ok_16_108_a2 Numeric.ok_16_108_b4 Numeric.ok_16_108_b3 Numeric.ok_16_108_b2
private theorem mean16_109 : core data16 dataPacked16 109 = true :=
  numericU109 Numeric.ok_16_109_a4 Numeric.ok_16_109_a3 Numeric.ok_16_109_a2 Numeric.ok_16_109_b4 Numeric.ok_16_109_b3 Numeric.ok_16_109_b2
private theorem mean16_110 : core data16 dataPacked16 110 = true :=
  numericU110 Numeric.ok_16_110_a4 Numeric.ok_16_110_a3 Numeric.ok_16_110_a2 Numeric.ok_16_110_b4 Numeric.ok_16_110_b3 Numeric.ok_16_110_b2
private theorem mean16_111 : core data16 dataPacked16 111 = true :=
  numericU111 Numeric.ok_16_111_a4 Numeric.ok_16_111_a3 Numeric.ok_16_111_a2 Numeric.ok_16_111_b4 Numeric.ok_16_111_b3 Numeric.ok_16_111_b2

theorem spanE16V104 : Segment data16 dataPacked16 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean16_104)
  (single mean16_105))
  (join 106 1 1
  (single mean16_106)
  (single mean16_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean16_108)
  (single mean16_109))
  (join 110 1 1
  (single mean16_110)
  (single mean16_111))))

private theorem mean16_112 : core data16 dataPacked16 112 = true :=
  numericU112 Numeric.ok_16_112_a4 Numeric.ok_16_112_a3 Numeric.ok_16_112_a2 Numeric.ok_16_112_b4 Numeric.ok_16_112_b3 Numeric.ok_16_112_b2
private theorem mean16_113 : core data16 dataPacked16 113 = true :=
  numericU113 Numeric.ok_16_113_a4 Numeric.ok_16_113_a3 Numeric.ok_16_113_a2 Numeric.ok_16_113_b4 Numeric.ok_16_113_b3 Numeric.ok_16_113_b2
private theorem mean16_114 : core data16 dataPacked16 114 = true :=
  numericU114 Numeric.ok_16_114_a4 Numeric.ok_16_114_a3 Numeric.ok_16_114_a2 Numeric.ok_16_114_b4 Numeric.ok_16_114_b3 Numeric.ok_16_114_b2
private theorem mean16_115 : core data16 dataPacked16 115 = true :=
  numericU115 Numeric.ok_16_115_a4 Numeric.ok_16_115_a3 Numeric.ok_16_115_a2 Numeric.ok_16_115_b4 Numeric.ok_16_115_b3 Numeric.ok_16_115_b2
private theorem mean16_116 : core data16 dataPacked16 116 = true :=
  numericU116 Numeric.ok_16_116_a4 Numeric.ok_16_116_a3 Numeric.ok_16_116_a2 Numeric.ok_16_116_b4 Numeric.ok_16_116_b3 Numeric.ok_16_116_b2
private theorem mean16_117 : core data16 dataPacked16 117 = true :=
  numericU117 Numeric.ok_16_117_a4 Numeric.ok_16_117_a3 Numeric.ok_16_117_a2 Numeric.ok_16_117_b4 Numeric.ok_16_117_b3 Numeric.ok_16_117_b2
private theorem mean16_118 : core data16 dataPacked16 118 = true :=
  numericU118 Numeric.ok_16_118_a4 Numeric.ok_16_118_a3 Numeric.ok_16_118_a2 Numeric.ok_16_118_b4 Numeric.ok_16_118_b3 Numeric.ok_16_118_b2
private theorem mean16_119 : core data16 dataPacked16 119 = true :=
  numericU119 Numeric.ok_16_119_a4 Numeric.ok_16_119_a3 Numeric.ok_16_119_a2 Numeric.ok_16_119_b4 Numeric.ok_16_119_b3 Numeric.ok_16_119_b2

theorem spanE16V112 : Segment data16 dataPacked16 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean16_112)
  (single mean16_113))
  (join 114 1 1
  (single mean16_114)
  (single mean16_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean16_116)
  (single mean16_117))
  (join 118 1 1
  (single mean16_118)
  (single mean16_119))))

private theorem mean16_120 : core data16 dataPacked16 120 = true :=
  numericU120 Numeric.ok_16_120_a4 Numeric.ok_16_120_a3 Numeric.ok_16_120_a2 Numeric.ok_16_120_b4 Numeric.ok_16_120_b3 Numeric.ok_16_120_b2
private theorem mean16_121 : core data16 dataPacked16 121 = true :=
  numericU121 Numeric.ok_16_121_a4 Numeric.ok_16_121_a3 Numeric.ok_16_121_a2 Numeric.ok_16_121_b4 Numeric.ok_16_121_b3 Numeric.ok_16_121_b2
private theorem mean16_122 : core data16 dataPacked16 122 = true :=
  numericU122 Numeric.ok_16_122_a4 Numeric.ok_16_122_a3 Numeric.ok_16_122_a2 Numeric.ok_16_122_b4 Numeric.ok_16_122_b3 Numeric.ok_16_122_b2
private theorem mean16_123 : core data16 dataPacked16 123 = true :=
  numericU123 Numeric.ok_16_123_a4 Numeric.ok_16_123_a3 Numeric.ok_16_123_a2 Numeric.ok_16_123_b4 Numeric.ok_16_123_b3 Numeric.ok_16_123_b2
private theorem mean16_124 : core data16 dataPacked16 124 = true :=
  numericU124 Numeric.ok_16_124_a4 Numeric.ok_16_124_a3 Numeric.ok_16_124_a2 Numeric.ok_16_124_b4 Numeric.ok_16_124_b3 Numeric.ok_16_124_b2
private theorem mean16_125 : core data16 dataPacked16 125 = true :=
  numericU125 Numeric.ok_16_125_a4 Numeric.ok_16_125_a3 Numeric.ok_16_125_a2 Numeric.ok_16_125_b4 Numeric.ok_16_125_b3 Numeric.ok_16_125_b2
private theorem mean16_126 : core data16 dataPacked16 126 = true :=
  numericU126 Numeric.ok_16_126_a4 Numeric.ok_16_126_a3 Numeric.ok_16_126_a2 Numeric.ok_16_126_b4 Numeric.ok_16_126_b3 Numeric.ok_16_126_b2
private theorem mean16_127 : core data16 dataPacked16 127 = true :=
  numericU127 Numeric.ok_16_127_a4 Numeric.ok_16_127_a3 Numeric.ok_16_127_a2 Numeric.ok_16_127_b4 Numeric.ok_16_127_b3 Numeric.ok_16_127_b2

theorem spanE16V120 : Segment data16 dataPacked16 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean16_120)
  (single mean16_121))
  (join 122 1 1
  (single mean16_122)
  (single mean16_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean16_124)
  (single mean16_125))
  (join 126 1 1
  (single mean16_126)
  (single mean16_127))))

private theorem mean16_128 : core data16 dataPacked16 128 = true :=
  numericU128 Numeric.ok_16_128_a4 Numeric.ok_16_128_a3 Numeric.ok_16_128_a2 Numeric.ok_16_128_b4 Numeric.ok_16_128_b3 Numeric.ok_16_128_b2
private theorem mean16_129 : core data16 dataPacked16 129 = true :=
  numericU129 Numeric.ok_16_129_a4 Numeric.ok_16_129_a3 Numeric.ok_16_129_a2 Numeric.ok_16_129_b4 Numeric.ok_16_129_b3 Numeric.ok_16_129_b2
private theorem mean16_130 : core data16 dataPacked16 130 = true :=
  numericU130 Numeric.ok_16_130_a4 Numeric.ok_16_130_a3 Numeric.ok_16_130_a2 Numeric.ok_16_130_b4 Numeric.ok_16_130_b3 Numeric.ok_16_130_b2
private theorem mean16_131 : core data16 dataPacked16 131 = true :=
  numericU131 Numeric.ok_16_131_a4 Numeric.ok_16_131_a3 Numeric.ok_16_131_a2 Numeric.ok_16_131_b4 Numeric.ok_16_131_b3 Numeric.ok_16_131_b2
private theorem mean16_132 : core data16 dataPacked16 132 = true :=
  numericU132 Numeric.ok_16_132_a4 Numeric.ok_16_132_a3 Numeric.ok_16_132_a2 Numeric.ok_16_132_b4 Numeric.ok_16_132_b3 Numeric.ok_16_132_b2
private theorem mean16_133 : core data16 dataPacked16 133 = true :=
  numericU133 Numeric.ok_16_133_a4 Numeric.ok_16_133_a3 Numeric.ok_16_133_a2 Numeric.ok_16_133_b4 Numeric.ok_16_133_b3 Numeric.ok_16_133_b2
private theorem mean16_134 : core data16 dataPacked16 134 = true :=
  numericU134 Numeric.ok_16_134_a4 Numeric.ok_16_134_a3 Numeric.ok_16_134_a2 Numeric.ok_16_134_b4 Numeric.ok_16_134_b3 Numeric.ok_16_134_b2
private theorem mean16_135 : core data16 dataPacked16 135 = true :=
  numericU135 Numeric.ok_16_135_a4 Numeric.ok_16_135_a3 Numeric.ok_16_135_a2 Numeric.ok_16_135_b4 Numeric.ok_16_135_b3 Numeric.ok_16_135_b2

theorem spanE16V128 : Segment data16 dataPacked16 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean16_128)
  (single mean16_129))
  (join 130 1 1
  (single mean16_130)
  (single mean16_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean16_132)
  (single mean16_133))
  (join 134 1 1
  (single mean16_134)
  (single mean16_135))))

private theorem mean16_136 : core data16 dataPacked16 136 = true :=
  numericU136 Numeric.ok_16_136_a4 Numeric.ok_16_136_a3 Numeric.ok_16_136_a2 Numeric.ok_16_136_b4 Numeric.ok_16_136_b3 Numeric.ok_16_136_b2
private theorem mean16_137 : core data16 dataPacked16 137 = true :=
  numericU137 Numeric.ok_16_137_a4 Numeric.ok_16_137_a3 Numeric.ok_16_137_a2 Numeric.ok_16_137_b4 Numeric.ok_16_137_b3 Numeric.ok_16_137_b2
private theorem mean16_138 : core data16 dataPacked16 138 = true :=
  numericU138 Numeric.ok_16_138_a4 Numeric.ok_16_138_a3 Numeric.ok_16_138_a2 Numeric.ok_16_138_b4 Numeric.ok_16_138_b3 Numeric.ok_16_138_b2
private theorem mean16_139 : core data16 dataPacked16 139 = true :=
  numericU139 Numeric.ok_16_139_a4 Numeric.ok_16_139_a3 Numeric.ok_16_139_a2 Numeric.ok_16_139_b4 Numeric.ok_16_139_b3 Numeric.ok_16_139_b2
private theorem mean16_140 : core data16 dataPacked16 140 = true :=
  numericU140 Numeric.ok_16_140_a4 Numeric.ok_16_140_a3 Numeric.ok_16_140_a2 Numeric.ok_16_140_b4 Numeric.ok_16_140_b3 Numeric.ok_16_140_b2
private theorem mean16_141 : core data16 dataPacked16 141 = true :=
  numericU141 Numeric.ok_16_141_a4 Numeric.ok_16_141_a3 Numeric.ok_16_141_a2 Numeric.ok_16_141_b4 Numeric.ok_16_141_b3 Numeric.ok_16_141_b2
private theorem mean16_142 : core data16 dataPacked16 142 = true :=
  numericU142 Numeric.ok_16_142_a4 Numeric.ok_16_142_a3 Numeric.ok_16_142_a2 Numeric.ok_16_142_b4 Numeric.ok_16_142_b3 Numeric.ok_16_142_b2
private theorem mean16_143 : core data16 dataPacked16 143 = true :=
  numericU143 Numeric.ok_16_143_a4 Numeric.ok_16_143_a3 Numeric.ok_16_143_a2 Numeric.ok_16_143_b4 Numeric.ok_16_143_b3 Numeric.ok_16_143_b2

theorem spanE16V136 : Segment data16 dataPacked16 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean16_136)
  (single mean16_137))
  (join 138 1 1
  (single mean16_138)
  (single mean16_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean16_140)
  (single mean16_141))
  (join 142 1 1
  (single mean16_142)
  (single mean16_143))))

private theorem mean16_144 : core data16 dataPacked16 144 = true :=
  numericU144 Numeric.ok_16_144_a4 Numeric.ok_16_144_a3 Numeric.ok_16_144_a2 Numeric.ok_16_144_b4 Numeric.ok_16_144_b3 Numeric.ok_16_144_b2
private theorem mean16_145 : core data16 dataPacked16 145 = true :=
  numericU145 Numeric.ok_16_145_a4 Numeric.ok_16_145_a3 Numeric.ok_16_145_a2 Numeric.ok_16_145_b4 Numeric.ok_16_145_b3 Numeric.ok_16_145_b2
private theorem mean16_146 : core data16 dataPacked16 146 = true :=
  numericU146 Numeric.ok_16_146_a4 Numeric.ok_16_146_a3 Numeric.ok_16_146_a2 Numeric.ok_16_146_b4 Numeric.ok_16_146_b3 Numeric.ok_16_146_b2
private theorem mean16_147 : core data16 dataPacked16 147 = true :=
  numericU147 Numeric.ok_16_147_a4 Numeric.ok_16_147_a3 Numeric.ok_16_147_a2 Numeric.ok_16_147_b4 Numeric.ok_16_147_b3 Numeric.ok_16_147_b2
private theorem mean16_148 : core data16 dataPacked16 148 = true :=
  numericU148 Numeric.ok_16_148_a4 Numeric.ok_16_148_a3 Numeric.ok_16_148_a2 Numeric.ok_16_148_b4 Numeric.ok_16_148_b3 Numeric.ok_16_148_b2
private theorem mean16_149 : core data16 dataPacked16 149 = true :=
  numericU149 Numeric.ok_16_149_a4 Numeric.ok_16_149_a3 Numeric.ok_16_149_a2 Numeric.ok_16_149_b4 Numeric.ok_16_149_b3 Numeric.ok_16_149_b2
private theorem mean16_150 : core data16 dataPacked16 150 = true :=
  numericU150 Numeric.ok_16_150_a4 Numeric.ok_16_150_a3 Numeric.ok_16_150_a2 Numeric.ok_16_150_b4 Numeric.ok_16_150_b3 Numeric.ok_16_150_b2
private theorem mean16_151 : core data16 dataPacked16 151 = true :=
  numericU151 Numeric.ok_16_151_a4 Numeric.ok_16_151_a3 Numeric.ok_16_151_a2 Numeric.ok_16_151_b4 Numeric.ok_16_151_b3 Numeric.ok_16_151_b2

theorem spanE16V144 : Segment data16 dataPacked16 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean16_144)
  (single mean16_145))
  (join 146 1 1
  (single mean16_146)
  (single mean16_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean16_148)
  (single mean16_149))
  (join 150 1 1
  (single mean16_150)
  (single mean16_151))))

private theorem mean16_152 : core data16 dataPacked16 152 = true :=
  numericU152 Numeric.ok_16_152_a4 Numeric.ok_16_152_a3 Numeric.ok_16_152_a2 Numeric.ok_16_152_b4 Numeric.ok_16_152_b3 Numeric.ok_16_152_b2
private theorem mean16_153 : core data16 dataPacked16 153 = true :=
  numericU153 Numeric.ok_16_153_a4 Numeric.ok_16_153_a3 Numeric.ok_16_153_a2 Numeric.ok_16_153_b4 Numeric.ok_16_153_b3 Numeric.ok_16_153_b2
private theorem mean16_154 : core data16 dataPacked16 154 = true :=
  numericU154 Numeric.ok_16_154_a4 Numeric.ok_16_154_a3 Numeric.ok_16_154_a2 Numeric.ok_16_154_b4 Numeric.ok_16_154_b3 Numeric.ok_16_154_b2
private theorem mean16_155 : core data16 dataPacked16 155 = true :=
  numericU155 Numeric.ok_16_155_a4 Numeric.ok_16_155_a3 Numeric.ok_16_155_a2 Numeric.ok_16_155_b4 Numeric.ok_16_155_b3 Numeric.ok_16_155_b2
private theorem mean16_156 : core data16 dataPacked16 156 = true :=
  numericU156 Numeric.ok_16_156_a4 Numeric.ok_16_156_a3 Numeric.ok_16_156_a2 Numeric.ok_16_156_b4 Numeric.ok_16_156_b3 Numeric.ok_16_156_b2
private theorem mean16_157 : core data16 dataPacked16 157 = true :=
  numericU157 Numeric.ok_16_157_a4 Numeric.ok_16_157_a3 Numeric.ok_16_157_a2 Numeric.ok_16_157_b4 Numeric.ok_16_157_b3 Numeric.ok_16_157_b2
private theorem mean16_158 : core data16 dataPacked16 158 = true :=
  numericU158 Numeric.ok_16_158_a4 Numeric.ok_16_158_a3 Numeric.ok_16_158_a2 Numeric.ok_16_158_b4 Numeric.ok_16_158_b3 Numeric.ok_16_158_b2
private theorem mean16_159 : core data16 dataPacked16 159 = true :=
  numericU159 Numeric.ok_16_159_a4 Numeric.ok_16_159_a3 Numeric.ok_16_159_a2 Numeric.ok_16_159_b4 Numeric.ok_16_159_b3 Numeric.ok_16_159_b2

theorem spanE16V152 : Segment data16 dataPacked16 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean16_152)
  (single mean16_153))
  (join 154 1 1
  (single mean16_154)
  (single mean16_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean16_156)
  (single mean16_157))
  (join 158 1 1
  (single mean16_158)
  (single mean16_159))))

private theorem mean16_160 : core data16 dataPacked16 160 = true :=
  numericU160 Numeric.ok_16_160_a4 Numeric.ok_16_160_a3 Numeric.ok_16_160_a2 Numeric.ok_16_160_b4 Numeric.ok_16_160_b3 Numeric.ok_16_160_b2
private theorem mean16_161 : core data16 dataPacked16 161 = true :=
  numericU161 Numeric.ok_16_161_a4 Numeric.ok_16_161_a3 Numeric.ok_16_161_a2 Numeric.ok_16_161_b4 Numeric.ok_16_161_b3 Numeric.ok_16_161_b2
private theorem mean16_162 : core data16 dataPacked16 162 = true :=
  numericU162 Numeric.ok_16_162_a4 Numeric.ok_16_162_a3 Numeric.ok_16_162_a2 Numeric.ok_16_162_b4 Numeric.ok_16_162_b3 Numeric.ok_16_162_b2
private theorem mean16_163 : core data16 dataPacked16 163 = true :=
  numericU163 Numeric.ok_16_163_a4 Numeric.ok_16_163_a3 Numeric.ok_16_163_a2 Numeric.ok_16_163_b4 Numeric.ok_16_163_b3 Numeric.ok_16_163_b2
private theorem mean16_164 : core data16 dataPacked16 164 = true :=
  numericU164 Numeric.ok_16_164_a4 Numeric.ok_16_164_a3 Numeric.ok_16_164_a2 Numeric.ok_16_164_b4 Numeric.ok_16_164_b3 Numeric.ok_16_164_b2
private theorem mean16_165 : core data16 dataPacked16 165 = true :=
  numericU165 Numeric.ok_16_165_a4 Numeric.ok_16_165_a3 Numeric.ok_16_165_a2 Numeric.ok_16_165_b4 Numeric.ok_16_165_b3 Numeric.ok_16_165_b2
private theorem mean16_166 : core data16 dataPacked16 166 = true :=
  numericU166 Numeric.ok_16_166_a4 Numeric.ok_16_166_a3 Numeric.ok_16_166_a2 Numeric.ok_16_166_b4 Numeric.ok_16_166_b3 Numeric.ok_16_166_b2
private theorem mean16_167 : core data16 dataPacked16 167 = true :=
  numericU167 Numeric.ok_16_167_a4 Numeric.ok_16_167_a3 Numeric.ok_16_167_a2 Numeric.ok_16_167_b4 Numeric.ok_16_167_b3 Numeric.ok_16_167_b2

theorem spanE16V160 : Segment data16 dataPacked16 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean16_160)
  (single mean16_161))
  (join 162 1 1
  (single mean16_162)
  (single mean16_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean16_164)
  (single mean16_165))
  (join 166 1 1
  (single mean16_166)
  (single mean16_167))))

private theorem mean16_168 : core data16 dataPacked16 168 = true :=
  numericU168 Numeric.ok_16_168_a4 Numeric.ok_16_168_a3 Numeric.ok_16_168_a2 Numeric.ok_16_168_b4 Numeric.ok_16_168_b3 Numeric.ok_16_168_b2
private theorem mean16_169 : core data16 dataPacked16 169 = true :=
  numericU169 Numeric.ok_16_169_a4 Numeric.ok_16_169_a3 Numeric.ok_16_169_a2 Numeric.ok_16_169_b4 Numeric.ok_16_169_b3 Numeric.ok_16_169_b2
private theorem mean16_170 : core data16 dataPacked16 170 = true :=
  numericU170 Numeric.ok_16_170_a4 Numeric.ok_16_170_a3 Numeric.ok_16_170_a2 Numeric.ok_16_170_b4 Numeric.ok_16_170_b3 Numeric.ok_16_170_b2
private theorem mean16_171 : core data16 dataPacked16 171 = true :=
  numericU171 Numeric.ok_16_171_a4 Numeric.ok_16_171_a3 Numeric.ok_16_171_a2 Numeric.ok_16_171_b4 Numeric.ok_16_171_b3 Numeric.ok_16_171_b2
private theorem mean16_172 : core data16 dataPacked16 172 = true :=
  numericU172 Numeric.ok_16_172_a4 Numeric.ok_16_172_a3 Numeric.ok_16_172_a2 Numeric.ok_16_172_b4 Numeric.ok_16_172_b3 Numeric.ok_16_172_b2
private theorem mean16_173 : core data16 dataPacked16 173 = true :=
  numericU173 Numeric.ok_16_173_a4 Numeric.ok_16_173_a3 Numeric.ok_16_173_a2 Numeric.ok_16_173_b4 Numeric.ok_16_173_b3 Numeric.ok_16_173_b2
private theorem mean16_174 : core data16 dataPacked16 174 = true :=
  numericU174 Numeric.ok_16_174_a4 Numeric.ok_16_174_a3 Numeric.ok_16_174_a2 Numeric.ok_16_174_b4 Numeric.ok_16_174_b3 Numeric.ok_16_174_b2
private theorem mean16_175 : core data16 dataPacked16 175 = true :=
  numericU175 Numeric.ok_16_175_a4 Numeric.ok_16_175_a3 Numeric.ok_16_175_a2 Numeric.ok_16_175_b4 Numeric.ok_16_175_b3 Numeric.ok_16_175_b2

theorem spanE16V168 : Segment data16 dataPacked16 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean16_168)
  (single mean16_169))
  (join 170 1 1
  (single mean16_170)
  (single mean16_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean16_172)
  (single mean16_173))
  (join 174 1 1
  (single mean16_174)
  (single mean16_175))))


end Reservations.Exterior.CertKernel.Ultra
