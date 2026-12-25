import Reservations.UltraData17
import Reservations.TestU000
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E17V000
import Reservations.Numeric.E17V008
import Reservations.Numeric.E17V016
import Reservations.Numeric.E17V024
import Reservations.Numeric.E17V032
import Reservations.Numeric.E17V040
import Reservations.Numeric.E17V048
import Reservations.Numeric.E17V056
import Reservations.Numeric.E17V064
import Reservations.Numeric.E17V072
import Reservations.Numeric.E17V080
import Reservations.Numeric.E17V088
import Reservations.Numeric.E17V096
import Reservations.Numeric.E17V104
import Reservations.Numeric.E17V112
import Reservations.Numeric.E17V120
import Reservations.Numeric.E17V128
import Reservations.Numeric.E17V136
import Reservations.Numeric.E17V144
import Reservations.Numeric.E17V152
import Reservations.Numeric.E17V160
import Reservations.Numeric.E17V168
import Reservations.Numeric.E17V176

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean17_000 : core data17 dataPacked17 0 = true :=
  numericU000 Numeric.ok_17_000_a4 Numeric.ok_17_000_a3 Numeric.ok_17_000_a2 Numeric.ok_17_000_a1
private theorem mean17_001 : core data17 dataPacked17 1 = true :=
  numericU001 Numeric.ok_17_001_a4 Numeric.ok_17_001_a3 Numeric.ok_17_001_a2 Numeric.ok_17_001_a1
private theorem mean17_002 : core data17 dataPacked17 2 = true :=
  numericU002 Numeric.ok_17_002_a4 Numeric.ok_17_002_a3 Numeric.ok_17_002_a2 Numeric.ok_17_002_a1
private theorem mean17_003 : core data17 dataPacked17 3 = true :=
  numericU003 Numeric.ok_17_003_a4 Numeric.ok_17_003_a3 Numeric.ok_17_003_a2 Numeric.ok_17_003_a1
private theorem mean17_004 : core data17 dataPacked17 4 = true :=
  numericU004 Numeric.ok_17_004_a4 Numeric.ok_17_004_a3 Numeric.ok_17_004_a2 Numeric.ok_17_004_a1
private theorem mean17_005 : core data17 dataPacked17 5 = true :=
  numericU005 Numeric.ok_17_005_a4 Numeric.ok_17_005_a3 Numeric.ok_17_005_a2 Numeric.ok_17_005_a1
private theorem mean17_006 : core data17 dataPacked17 6 = true :=
  numericU006 Numeric.ok_17_006_a4 Numeric.ok_17_006_a3 Numeric.ok_17_006_a2 Numeric.ok_17_006_a1
private theorem mean17_007 : core data17 dataPacked17 7 = true :=
  numericU007 Numeric.ok_17_007_a4 Numeric.ok_17_007_a3 Numeric.ok_17_007_a2 Numeric.ok_17_007_a1

theorem spanE17V000 : Segment data17 dataPacked17 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean17_000)
  (single mean17_001))
  (join 2 1 1
  (single mean17_002)
  (single mean17_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean17_004)
  (single mean17_005))
  (join 6 1 1
  (single mean17_006)
  (single mean17_007))))

private theorem mean17_008 : core data17 dataPacked17 8 = true :=
  numericU008 Numeric.ok_17_008_a4 Numeric.ok_17_008_a3 Numeric.ok_17_008_a2 Numeric.ok_17_008_a1
private theorem mean17_009 : core data17 dataPacked17 9 = true :=
  numericU009 Numeric.ok_17_009_a4 Numeric.ok_17_009_a3 Numeric.ok_17_009_a2 Numeric.ok_17_009_a1
private theorem mean17_010 : core data17 dataPacked17 10 = true :=
  numericU010 Numeric.ok_17_010_a4 Numeric.ok_17_010_a3 Numeric.ok_17_010_a2 Numeric.ok_17_010_a1
private theorem mean17_011 : core data17 dataPacked17 11 = true :=
  numericU011 Numeric.ok_17_011_a4 Numeric.ok_17_011_a3 Numeric.ok_17_011_a2 Numeric.ok_17_011_a1
private theorem mean17_012 : core data17 dataPacked17 12 = true :=
  numericU012 Numeric.ok_17_012_a4 Numeric.ok_17_012_a3 Numeric.ok_17_012_a2 Numeric.ok_17_012_a1
private theorem mean17_013 : core data17 dataPacked17 13 = true :=
  numericU013 Numeric.ok_17_013_a4 Numeric.ok_17_013_a3 Numeric.ok_17_013_a2 Numeric.ok_17_013_a1
private theorem mean17_014 : core data17 dataPacked17 14 = true :=
  numericU014 Numeric.ok_17_014_a4 Numeric.ok_17_014_a3 Numeric.ok_17_014_a2 Numeric.ok_17_014_a1
private theorem mean17_015 : core data17 dataPacked17 15 = true :=
  numericU015 Numeric.ok_17_015_a4 Numeric.ok_17_015_a3 Numeric.ok_17_015_a2 Numeric.ok_17_015_a1

theorem spanE17V008 : Segment data17 dataPacked17 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean17_008)
  (single mean17_009))
  (join 10 1 1
  (single mean17_010)
  (single mean17_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean17_012)
  (single mean17_013))
  (join 14 1 1
  (single mean17_014)
  (single mean17_015))))

private theorem mean17_016 : core data17 dataPacked17 16 = true :=
  numericU016 Numeric.ok_17_016_a4 Numeric.ok_17_016_a3 Numeric.ok_17_016_a2 Numeric.ok_17_016_a1
private theorem mean17_017 : core data17 dataPacked17 17 = true :=
  numericU017 Numeric.ok_17_017_a4 Numeric.ok_17_017_a3 Numeric.ok_17_017_a2 Numeric.ok_17_017_a1
private theorem mean17_018 : core data17 dataPacked17 18 = true :=
  numericU018 Numeric.ok_17_018_a4 Numeric.ok_17_018_a3 Numeric.ok_17_018_a2 Numeric.ok_17_018_a1
private theorem mean17_019 : core data17 dataPacked17 19 = true :=
  numericU019 Numeric.ok_17_019_a4 Numeric.ok_17_019_a3 Numeric.ok_17_019_a2 Numeric.ok_17_019_a1
private theorem mean17_020 : core data17 dataPacked17 20 = true :=
  numericU020 Numeric.ok_17_020_a4 Numeric.ok_17_020_a3 Numeric.ok_17_020_a2 Numeric.ok_17_020_a1
private theorem mean17_021 : core data17 dataPacked17 21 = true :=
  numericU021 Numeric.ok_17_021_a4 Numeric.ok_17_021_a3 Numeric.ok_17_021_a2 Numeric.ok_17_021_a1
private theorem mean17_022 : core data17 dataPacked17 22 = true :=
  numericU022 Numeric.ok_17_022_a4 Numeric.ok_17_022_a3 Numeric.ok_17_022_a2 Numeric.ok_17_022_a1
private theorem mean17_023 : core data17 dataPacked17 23 = true :=
  numericU023 Numeric.ok_17_023_a4 Numeric.ok_17_023_a3 Numeric.ok_17_023_a2 Numeric.ok_17_023_a1

theorem spanE17V016 : Segment data17 dataPacked17 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean17_016)
  (single mean17_017))
  (join 18 1 1
  (single mean17_018)
  (single mean17_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean17_020)
  (single mean17_021))
  (join 22 1 1
  (single mean17_022)
  (single mean17_023))))

private theorem mean17_024 : core data17 dataPacked17 24 = true :=
  numericU024 Numeric.ok_17_024_a4 Numeric.ok_17_024_a3 Numeric.ok_17_024_a2 Numeric.ok_17_024_a1
private theorem mean17_025 : core data17 dataPacked17 25 = true :=
  numericU025 Numeric.ok_17_025_a4 Numeric.ok_17_025_a3 Numeric.ok_17_025_a2 Numeric.ok_17_025_a1
private theorem mean17_026 : core data17 dataPacked17 26 = true :=
  numericU026 Numeric.ok_17_026_a4 Numeric.ok_17_026_a3 Numeric.ok_17_026_a2 Numeric.ok_17_026_a1
private theorem mean17_027 : core data17 dataPacked17 27 = true :=
  numericU027 Numeric.ok_17_027_a4 Numeric.ok_17_027_a3 Numeric.ok_17_027_a2 Numeric.ok_17_027_a1
private theorem mean17_028 : core data17 dataPacked17 28 = true :=
  numericU028 Numeric.ok_17_028_a4 Numeric.ok_17_028_a3 Numeric.ok_17_028_a2 Numeric.ok_17_028_a1
private theorem mean17_029 : core data17 dataPacked17 29 = true :=
  numericU029 Numeric.ok_17_029_a4 Numeric.ok_17_029_a3 Numeric.ok_17_029_a2 Numeric.ok_17_029_a1
private theorem mean17_030 : core data17 dataPacked17 30 = true :=
  numericU030 Numeric.ok_17_030_a4 Numeric.ok_17_030_a3 Numeric.ok_17_030_a2 Numeric.ok_17_030_a1
private theorem mean17_031 : core data17 dataPacked17 31 = true :=
  numericU031 Numeric.ok_17_031_a4 Numeric.ok_17_031_a3 Numeric.ok_17_031_a2 Numeric.ok_17_031_a1

theorem spanE17V024 : Segment data17 dataPacked17 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean17_024)
  (single mean17_025))
  (join 26 1 1
  (single mean17_026)
  (single mean17_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean17_028)
  (single mean17_029))
  (join 30 1 1
  (single mean17_030)
  (single mean17_031))))

private theorem mean17_032 : core data17 dataPacked17 32 = true :=
  numericU032 Numeric.ok_17_032_a4 Numeric.ok_17_032_a3 Numeric.ok_17_032_a2 Numeric.ok_17_032_a1
private theorem mean17_033 : core data17 dataPacked17 33 = true :=
  numericU033 Numeric.ok_17_033_a4 Numeric.ok_17_033_a3 Numeric.ok_17_033_a2 Numeric.ok_17_033_a1
private theorem mean17_034 : core data17 dataPacked17 34 = true :=
  numericU034 Numeric.ok_17_034_a4 Numeric.ok_17_034_a3 Numeric.ok_17_034_a2 Numeric.ok_17_034_a1
private theorem mean17_035 : core data17 dataPacked17 35 = true :=
  numericU035 Numeric.ok_17_035_a4 Numeric.ok_17_035_a3 Numeric.ok_17_035_a2 Numeric.ok_17_035_a1
private theorem mean17_036 : core data17 dataPacked17 36 = true :=
  numericU036 Numeric.ok_17_036_a4 Numeric.ok_17_036_a3 Numeric.ok_17_036_a2 Numeric.ok_17_036_a1
private theorem mean17_037 : core data17 dataPacked17 37 = true :=
  numericU037 Numeric.ok_17_037_a4 Numeric.ok_17_037_a3 Numeric.ok_17_037_a2 Numeric.ok_17_037_a1
private theorem mean17_038 : core data17 dataPacked17 38 = true :=
  numericU038 Numeric.ok_17_038_a4 Numeric.ok_17_038_a3 Numeric.ok_17_038_a2 Numeric.ok_17_038_a1
private theorem mean17_039 : core data17 dataPacked17 39 = true :=
  numericU039 Numeric.ok_17_039_a4 Numeric.ok_17_039_a3 Numeric.ok_17_039_a2 Numeric.ok_17_039_a1

theorem spanE17V032 : Segment data17 dataPacked17 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean17_032)
  (single mean17_033))
  (join 34 1 1
  (single mean17_034)
  (single mean17_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean17_036)
  (single mean17_037))
  (join 38 1 1
  (single mean17_038)
  (single mean17_039))))

private theorem mean17_040 : core data17 dataPacked17 40 = true :=
  numericU040 Numeric.ok_17_040_a4 Numeric.ok_17_040_a3 Numeric.ok_17_040_a2 Numeric.ok_17_040_a1
private theorem mean17_041 : core data17 dataPacked17 41 = true :=
  numericU041 Numeric.ok_17_041_a4 Numeric.ok_17_041_a3 Numeric.ok_17_041_a2 Numeric.ok_17_041_a1
private theorem mean17_042 : core data17 dataPacked17 42 = true :=
  numericU042 Numeric.ok_17_042_a4 Numeric.ok_17_042_a3 Numeric.ok_17_042_a2 Numeric.ok_17_042_a1
private theorem mean17_043 : core data17 dataPacked17 43 = true :=
  numericU043 Numeric.ok_17_043_a4 Numeric.ok_17_043_a3 Numeric.ok_17_043_a2 Numeric.ok_17_043_a1
private theorem mean17_044 : core data17 dataPacked17 44 = true :=
  numericU044 Numeric.ok_17_044_a4 Numeric.ok_17_044_a3 Numeric.ok_17_044_a2 Numeric.ok_17_044_a1
private theorem mean17_045 : core data17 dataPacked17 45 = true :=
  numericU045 Numeric.ok_17_045_a4 Numeric.ok_17_045_a3 Numeric.ok_17_045_a2 Numeric.ok_17_045_a1
private theorem mean17_046 : core data17 dataPacked17 46 = true :=
  numericU046 Numeric.ok_17_046_a4 Numeric.ok_17_046_a3 Numeric.ok_17_046_a2 Numeric.ok_17_046_a1
private theorem mean17_047 : core data17 dataPacked17 47 = true :=
  numericU047 Numeric.ok_17_047_a4 Numeric.ok_17_047_a3 Numeric.ok_17_047_a2 Numeric.ok_17_047_a1

theorem spanE17V040 : Segment data17 dataPacked17 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean17_040)
  (single mean17_041))
  (join 42 1 1
  (single mean17_042)
  (single mean17_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean17_044)
  (single mean17_045))
  (join 46 1 1
  (single mean17_046)
  (single mean17_047))))

private theorem mean17_048 : core data17 dataPacked17 48 = true :=
  numericU048 Numeric.ok_17_048_a4 Numeric.ok_17_048_a3 Numeric.ok_17_048_a2 Numeric.ok_17_048_a1
private theorem mean17_049 : core data17 dataPacked17 49 = true :=
  numericU049 Numeric.ok_17_049_a4 Numeric.ok_17_049_a3 Numeric.ok_17_049_a2 Numeric.ok_17_049_a1
private theorem mean17_050 : core data17 dataPacked17 50 = true :=
  numericU050 Numeric.ok_17_050_a4 Numeric.ok_17_050_a3 Numeric.ok_17_050_a2 Numeric.ok_17_050_a1
private theorem mean17_051 : core data17 dataPacked17 51 = true :=
  numericU051 Numeric.ok_17_051_a4 Numeric.ok_17_051_a3 Numeric.ok_17_051_a2 Numeric.ok_17_051_a1
private theorem mean17_052 : core data17 dataPacked17 52 = true :=
  numericU052 Numeric.ok_17_052_a4 Numeric.ok_17_052_a3 Numeric.ok_17_052_a2 Numeric.ok_17_052_a1
private theorem mean17_053 : core data17 dataPacked17 53 = true :=
  numericU053 Numeric.ok_17_053_a4 Numeric.ok_17_053_a3 Numeric.ok_17_053_a2 Numeric.ok_17_053_a1
private theorem mean17_054 : core data17 dataPacked17 54 = true :=
  numericU054 Numeric.ok_17_054_a4 Numeric.ok_17_054_a3 Numeric.ok_17_054_a2 Numeric.ok_17_054_a1
private theorem mean17_055 : core data17 dataPacked17 55 = true :=
  numericU055 Numeric.ok_17_055_a4 Numeric.ok_17_055_a3 Numeric.ok_17_055_a2 Numeric.ok_17_055_a1

theorem spanE17V048 : Segment data17 dataPacked17 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean17_048)
  (single mean17_049))
  (join 50 1 1
  (single mean17_050)
  (single mean17_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean17_052)
  (single mean17_053))
  (join 54 1 1
  (single mean17_054)
  (single mean17_055))))

private theorem mean17_056 : core data17 dataPacked17 56 = true :=
  numericU056 Numeric.ok_17_056_a4 Numeric.ok_17_056_a3 Numeric.ok_17_056_a2 Numeric.ok_17_056_a1
private theorem mean17_057 : core data17 dataPacked17 57 = true :=
  numericU057 Numeric.ok_17_057_a4 Numeric.ok_17_057_a3 Numeric.ok_17_057_a2 Numeric.ok_17_057_a1
private theorem mean17_058 : core data17 dataPacked17 58 = true :=
  numericU058 Numeric.ok_17_058_a4 Numeric.ok_17_058_a3 Numeric.ok_17_058_a2 Numeric.ok_17_058_a1
private theorem mean17_059 : core data17 dataPacked17 59 = true :=
  numericU059 Numeric.ok_17_059_a4 Numeric.ok_17_059_a3 Numeric.ok_17_059_a2 Numeric.ok_17_059_a1
private theorem mean17_060 : core data17 dataPacked17 60 = true :=
  numericU060 Numeric.ok_17_060_a4 Numeric.ok_17_060_a3 Numeric.ok_17_060_a2 Numeric.ok_17_060_a1
private theorem mean17_061 : core data17 dataPacked17 61 = true :=
  numericU061 Numeric.ok_17_061_a4 Numeric.ok_17_061_a3 Numeric.ok_17_061_a2 Numeric.ok_17_061_a1
private theorem mean17_062 : core data17 dataPacked17 62 = true :=
  numericU062 Numeric.ok_17_062_a4 Numeric.ok_17_062_a3 Numeric.ok_17_062_a2 Numeric.ok_17_062_a1
private theorem mean17_063 : core data17 dataPacked17 63 = true :=
  numericU063 Numeric.ok_17_063_a4 Numeric.ok_17_063_a3 Numeric.ok_17_063_a2 Numeric.ok_17_063_a1

theorem spanE17V056 : Segment data17 dataPacked17 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean17_056)
  (single mean17_057))
  (join 58 1 1
  (single mean17_058)
  (single mean17_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean17_060)
  (single mean17_061))
  (join 62 1 1
  (single mean17_062)
  (single mean17_063))))

private theorem mean17_064 : core data17 dataPacked17 64 = true :=
  numericU064 Numeric.ok_17_064_a4 Numeric.ok_17_064_a3 Numeric.ok_17_064_a2 Numeric.ok_17_064_a1
private theorem mean17_065 : core data17 dataPacked17 65 = true :=
  numericU065 Numeric.ok_17_065_a4 Numeric.ok_17_065_a3 Numeric.ok_17_065_a2 Numeric.ok_17_065_a1
private theorem mean17_066 : core data17 dataPacked17 66 = true :=
  numericU066 Numeric.ok_17_066_a4 Numeric.ok_17_066_a3 Numeric.ok_17_066_a2 Numeric.ok_17_066_a1
private theorem mean17_067 : core data17 dataPacked17 67 = true :=
  numericU067 Numeric.ok_17_067_a4 Numeric.ok_17_067_a3 Numeric.ok_17_067_a2 Numeric.ok_17_067_a1
private theorem mean17_068 : core data17 dataPacked17 68 = true :=
  numericU068 Numeric.ok_17_068_a4 Numeric.ok_17_068_a3 Numeric.ok_17_068_a2 Numeric.ok_17_068_a1
private theorem mean17_069 : core data17 dataPacked17 69 = true :=
  numericU069 Numeric.ok_17_069_a4 Numeric.ok_17_069_a3 Numeric.ok_17_069_a2 Numeric.ok_17_069_a1
private theorem mean17_070 : core data17 dataPacked17 70 = true :=
  numericU070 Numeric.ok_17_070_a4 Numeric.ok_17_070_a3 Numeric.ok_17_070_a2 Numeric.ok_17_070_a1
private theorem mean17_071 : core data17 dataPacked17 71 = true :=
  numericU071 Numeric.ok_17_071_a4 Numeric.ok_17_071_a3 Numeric.ok_17_071_a2 Numeric.ok_17_071_a1

theorem spanE17V064 : Segment data17 dataPacked17 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean17_064)
  (single mean17_065))
  (join 66 1 1
  (single mean17_066)
  (single mean17_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean17_068)
  (single mean17_069))
  (join 70 1 1
  (single mean17_070)
  (single mean17_071))))

private theorem mean17_072 : core data17 dataPacked17 72 = true :=
  numericU072 Numeric.ok_17_072_a4 Numeric.ok_17_072_a3 Numeric.ok_17_072_a2 Numeric.ok_17_072_a1
private theorem mean17_073 : core data17 dataPacked17 73 = true :=
  numericU073 Numeric.ok_17_073_a4 Numeric.ok_17_073_a3 Numeric.ok_17_073_a2 Numeric.ok_17_073_a1
private theorem mean17_074 : core data17 dataPacked17 74 = true :=
  numericU074 Numeric.ok_17_074_a4 Numeric.ok_17_074_a3 Numeric.ok_17_074_a2 Numeric.ok_17_074_a1
private theorem mean17_075 : core data17 dataPacked17 75 = true :=
  numericU075 Numeric.ok_17_075_a4 Numeric.ok_17_075_a3 Numeric.ok_17_075_a2 Numeric.ok_17_075_a1
private theorem mean17_076 : core data17 dataPacked17 76 = true :=
  numericU076 Numeric.ok_17_076_a4 Numeric.ok_17_076_a3 Numeric.ok_17_076_a2 Numeric.ok_17_076_a1
private theorem mean17_077 : core data17 dataPacked17 77 = true :=
  numericU077 Numeric.ok_17_077_a4 Numeric.ok_17_077_a3 Numeric.ok_17_077_a2 Numeric.ok_17_077_a1
private theorem mean17_078 : core data17 dataPacked17 78 = true :=
  numericU078 Numeric.ok_17_078_a4 Numeric.ok_17_078_a3 Numeric.ok_17_078_a2 Numeric.ok_17_078_a1
private theorem mean17_079 : core data17 dataPacked17 79 = true :=
  numericU079 Numeric.ok_17_079_a4 Numeric.ok_17_079_a3 Numeric.ok_17_079_a2 Numeric.ok_17_079_a1

theorem spanE17V072 : Segment data17 dataPacked17 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean17_072)
  (single mean17_073))
  (join 74 1 1
  (single mean17_074)
  (single mean17_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean17_076)
  (single mean17_077))
  (join 78 1 1
  (single mean17_078)
  (single mean17_079))))

private theorem mean17_080 : core data17 dataPacked17 80 = true :=
  numericU080 Numeric.ok_17_080_a4 Numeric.ok_17_080_a3 Numeric.ok_17_080_a2 Numeric.ok_17_080_a1
private theorem mean17_081 : core data17 dataPacked17 81 = true :=
  numericU081 Numeric.ok_17_081_a4 Numeric.ok_17_081_a3 Numeric.ok_17_081_a2 Numeric.ok_17_081_a1
private theorem mean17_082 : core data17 dataPacked17 82 = true :=
  numericU082 Numeric.ok_17_082_a4 Numeric.ok_17_082_a3 Numeric.ok_17_082_a2 Numeric.ok_17_082_a1
private theorem mean17_083 : core data17 dataPacked17 83 = true :=
  numericU083 Numeric.ok_17_083_a4 Numeric.ok_17_083_a3 Numeric.ok_17_083_a2 Numeric.ok_17_083_a1
private theorem mean17_084 : core data17 dataPacked17 84 = true :=
  numericU084 Numeric.ok_17_084_a4 Numeric.ok_17_084_a3 Numeric.ok_17_084_a2 Numeric.ok_17_084_a1
private theorem mean17_085 : core data17 dataPacked17 85 = true :=
  numericU085 Numeric.ok_17_085_a4 Numeric.ok_17_085_a3 Numeric.ok_17_085_a2 Numeric.ok_17_085_a1
private theorem mean17_086 : core data17 dataPacked17 86 = true :=
  numericU086 Numeric.ok_17_086_a4 Numeric.ok_17_086_a3 Numeric.ok_17_086_a2 Numeric.ok_17_086_a1
private theorem mean17_087 : core data17 dataPacked17 87 = true :=
  numericU087 Numeric.ok_17_087_a4 Numeric.ok_17_087_a3 Numeric.ok_17_087_a2 Numeric.ok_17_087_a1

theorem spanE17V080 : Segment data17 dataPacked17 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean17_080)
  (single mean17_081))
  (join 82 1 1
  (single mean17_082)
  (single mean17_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean17_084)
  (single mean17_085))
  (join 86 1 1
  (single mean17_086)
  (single mean17_087))))

private theorem mean17_088 : core data17 dataPacked17 88 = true :=
  numericU088 Numeric.ok_17_088_a4 Numeric.ok_17_088_a3 Numeric.ok_17_088_a2 Numeric.ok_17_088_a1
private theorem mean17_089 : core data17 dataPacked17 89 = true :=
  numericU089 Numeric.ok_17_089_a4 Numeric.ok_17_089_a3 Numeric.ok_17_089_a2 Numeric.ok_17_089_a1
private theorem mean17_090 : core data17 dataPacked17 90 = true :=
  numericU090 Numeric.ok_17_090_a4 Numeric.ok_17_090_a3 Numeric.ok_17_090_a2 Numeric.ok_17_090_a1
private theorem mean17_091 : core data17 dataPacked17 91 = true :=
  numericU091 Numeric.ok_17_091_a4 Numeric.ok_17_091_a3 Numeric.ok_17_091_a2 Numeric.ok_17_091_a1
private theorem mean17_092 : core data17 dataPacked17 92 = true :=
  numericU092 Numeric.ok_17_092_a4 Numeric.ok_17_092_a3 Numeric.ok_17_092_a2 Numeric.ok_17_092_a1
private theorem mean17_093 : core data17 dataPacked17 93 = true :=
  numericU093 Numeric.ok_17_093_a4 Numeric.ok_17_093_a3 Numeric.ok_17_093_a2 Numeric.ok_17_093_a1
private theorem mean17_094 : core data17 dataPacked17 94 = true :=
  numericU094 Numeric.ok_17_094_a4 Numeric.ok_17_094_a3 Numeric.ok_17_094_a2 Numeric.ok_17_094_a1
private theorem mean17_095 : core data17 dataPacked17 95 = true :=
  numericU095 Numeric.ok_17_095_a4 Numeric.ok_17_095_a3 Numeric.ok_17_095_a2 Numeric.ok_17_095_a1

theorem spanE17V088 : Segment data17 dataPacked17 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean17_088)
  (single mean17_089))
  (join 90 1 1
  (single mean17_090)
  (single mean17_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean17_092)
  (single mean17_093))
  (join 94 1 1
  (single mean17_094)
  (single mean17_095))))

private theorem mean17_096 : core data17 dataPacked17 96 = true :=
  numericU096 Numeric.ok_17_096_a4 Numeric.ok_17_096_a3 Numeric.ok_17_096_a2 Numeric.ok_17_096_a1
private theorem mean17_097 : core data17 dataPacked17 97 = true :=
  numericU097 Numeric.ok_17_097_a4 Numeric.ok_17_097_a3 Numeric.ok_17_097_a2 Numeric.ok_17_097_a1
private theorem mean17_098 : core data17 dataPacked17 98 = true :=
  numericU098 Numeric.ok_17_098_a4 Numeric.ok_17_098_a3 Numeric.ok_17_098_a2 Numeric.ok_17_098_a1
private theorem mean17_099 : core data17 dataPacked17 99 = true :=
  numericU099 Numeric.ok_17_099_a4 Numeric.ok_17_099_a3 Numeric.ok_17_099_a2 Numeric.ok_17_099_a1
private theorem mean17_100 : core data17 dataPacked17 100 = true :=
  numericU100 Numeric.ok_17_100_a4 Numeric.ok_17_100_a3 Numeric.ok_17_100_a2 Numeric.ok_17_100_b4 Numeric.ok_17_100_b3 Numeric.ok_17_100_b2
private theorem mean17_101 : core data17 dataPacked17 101 = true :=
  numericU101 Numeric.ok_17_101_a4 Numeric.ok_17_101_a3 Numeric.ok_17_101_a2 Numeric.ok_17_101_b4 Numeric.ok_17_101_b3 Numeric.ok_17_101_b2
private theorem mean17_102 : core data17 dataPacked17 102 = true :=
  numericU102 Numeric.ok_17_102_a4 Numeric.ok_17_102_a3 Numeric.ok_17_102_a2 Numeric.ok_17_102_b4 Numeric.ok_17_102_b3 Numeric.ok_17_102_b2
private theorem mean17_103 : core data17 dataPacked17 103 = true :=
  numericU103 Numeric.ok_17_103_a4 Numeric.ok_17_103_a3 Numeric.ok_17_103_a2 Numeric.ok_17_103_b4 Numeric.ok_17_103_b3 Numeric.ok_17_103_b2

theorem spanE17V096 : Segment data17 dataPacked17 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean17_096)
  (single mean17_097))
  (join 98 1 1
  (single mean17_098)
  (single mean17_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean17_100)
  (single mean17_101))
  (join 102 1 1
  (single mean17_102)
  (single mean17_103))))

private theorem mean17_104 : core data17 dataPacked17 104 = true :=
  numericU104 Numeric.ok_17_104_a4 Numeric.ok_17_104_a3 Numeric.ok_17_104_a2 Numeric.ok_17_104_b4 Numeric.ok_17_104_b3 Numeric.ok_17_104_b2
private theorem mean17_105 : core data17 dataPacked17 105 = true :=
  numericU105 Numeric.ok_17_105_a4 Numeric.ok_17_105_a3 Numeric.ok_17_105_a2 Numeric.ok_17_105_b4 Numeric.ok_17_105_b3 Numeric.ok_17_105_b2
private theorem mean17_106 : core data17 dataPacked17 106 = true :=
  numericU106 Numeric.ok_17_106_a4 Numeric.ok_17_106_a3 Numeric.ok_17_106_a2 Numeric.ok_17_106_b4 Numeric.ok_17_106_b3 Numeric.ok_17_106_b2
private theorem mean17_107 : core data17 dataPacked17 107 = true :=
  numericU107 Numeric.ok_17_107_a4 Numeric.ok_17_107_a3 Numeric.ok_17_107_a2 Numeric.ok_17_107_b4 Numeric.ok_17_107_b3 Numeric.ok_17_107_b2
private theorem mean17_108 : core data17 dataPacked17 108 = true :=
  numericU108 Numeric.ok_17_108_a4 Numeric.ok_17_108_a3 Numeric.ok_17_108_a2 Numeric.ok_17_108_b4 Numeric.ok_17_108_b3 Numeric.ok_17_108_b2
private theorem mean17_109 : core data17 dataPacked17 109 = true :=
  numericU109 Numeric.ok_17_109_a4 Numeric.ok_17_109_a3 Numeric.ok_17_109_a2 Numeric.ok_17_109_b4 Numeric.ok_17_109_b3 Numeric.ok_17_109_b2
private theorem mean17_110 : core data17 dataPacked17 110 = true :=
  numericU110 Numeric.ok_17_110_a4 Numeric.ok_17_110_a3 Numeric.ok_17_110_a2 Numeric.ok_17_110_b4 Numeric.ok_17_110_b3 Numeric.ok_17_110_b2
private theorem mean17_111 : core data17 dataPacked17 111 = true :=
  numericU111 Numeric.ok_17_111_a4 Numeric.ok_17_111_a3 Numeric.ok_17_111_a2 Numeric.ok_17_111_b4 Numeric.ok_17_111_b3 Numeric.ok_17_111_b2

theorem spanE17V104 : Segment data17 dataPacked17 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean17_104)
  (single mean17_105))
  (join 106 1 1
  (single mean17_106)
  (single mean17_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean17_108)
  (single mean17_109))
  (join 110 1 1
  (single mean17_110)
  (single mean17_111))))

private theorem mean17_112 : core data17 dataPacked17 112 = true :=
  numericU112 Numeric.ok_17_112_a4 Numeric.ok_17_112_a3 Numeric.ok_17_112_a2 Numeric.ok_17_112_b4 Numeric.ok_17_112_b3 Numeric.ok_17_112_b2
private theorem mean17_113 : core data17 dataPacked17 113 = true :=
  numericU113 Numeric.ok_17_113_a4 Numeric.ok_17_113_a3 Numeric.ok_17_113_a2 Numeric.ok_17_113_b4 Numeric.ok_17_113_b3 Numeric.ok_17_113_b2
private theorem mean17_114 : core data17 dataPacked17 114 = true :=
  numericU114 Numeric.ok_17_114_a4 Numeric.ok_17_114_a3 Numeric.ok_17_114_a2 Numeric.ok_17_114_b4 Numeric.ok_17_114_b3 Numeric.ok_17_114_b2
private theorem mean17_115 : core data17 dataPacked17 115 = true :=
  numericU115 Numeric.ok_17_115_a4 Numeric.ok_17_115_a3 Numeric.ok_17_115_a2 Numeric.ok_17_115_b4 Numeric.ok_17_115_b3 Numeric.ok_17_115_b2
private theorem mean17_116 : core data17 dataPacked17 116 = true :=
  numericU116 Numeric.ok_17_116_a4 Numeric.ok_17_116_a3 Numeric.ok_17_116_a2 Numeric.ok_17_116_b4 Numeric.ok_17_116_b3 Numeric.ok_17_116_b2
private theorem mean17_117 : core data17 dataPacked17 117 = true :=
  numericU117 Numeric.ok_17_117_a4 Numeric.ok_17_117_a3 Numeric.ok_17_117_a2 Numeric.ok_17_117_b4 Numeric.ok_17_117_b3 Numeric.ok_17_117_b2
private theorem mean17_118 : core data17 dataPacked17 118 = true :=
  numericU118 Numeric.ok_17_118_a4 Numeric.ok_17_118_a3 Numeric.ok_17_118_a2 Numeric.ok_17_118_b4 Numeric.ok_17_118_b3 Numeric.ok_17_118_b2
private theorem mean17_119 : core data17 dataPacked17 119 = true :=
  numericU119 Numeric.ok_17_119_a4 Numeric.ok_17_119_a3 Numeric.ok_17_119_a2 Numeric.ok_17_119_b4 Numeric.ok_17_119_b3 Numeric.ok_17_119_b2

theorem spanE17V112 : Segment data17 dataPacked17 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean17_112)
  (single mean17_113))
  (join 114 1 1
  (single mean17_114)
  (single mean17_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean17_116)
  (single mean17_117))
  (join 118 1 1
  (single mean17_118)
  (single mean17_119))))

private theorem mean17_120 : core data17 dataPacked17 120 = true :=
  numericU120 Numeric.ok_17_120_a4 Numeric.ok_17_120_a3 Numeric.ok_17_120_a2 Numeric.ok_17_120_b4 Numeric.ok_17_120_b3 Numeric.ok_17_120_b2
private theorem mean17_121 : core data17 dataPacked17 121 = true :=
  numericU121 Numeric.ok_17_121_a4 Numeric.ok_17_121_a3 Numeric.ok_17_121_a2 Numeric.ok_17_121_b4 Numeric.ok_17_121_b3 Numeric.ok_17_121_b2
private theorem mean17_122 : core data17 dataPacked17 122 = true :=
  numericU122 Numeric.ok_17_122_a4 Numeric.ok_17_122_a3 Numeric.ok_17_122_a2 Numeric.ok_17_122_b4 Numeric.ok_17_122_b3 Numeric.ok_17_122_b2
private theorem mean17_123 : core data17 dataPacked17 123 = true :=
  numericU123 Numeric.ok_17_123_a4 Numeric.ok_17_123_a3 Numeric.ok_17_123_a2 Numeric.ok_17_123_b4 Numeric.ok_17_123_b3 Numeric.ok_17_123_b2
private theorem mean17_124 : core data17 dataPacked17 124 = true :=
  numericU124 Numeric.ok_17_124_a4 Numeric.ok_17_124_a3 Numeric.ok_17_124_a2 Numeric.ok_17_124_b4 Numeric.ok_17_124_b3 Numeric.ok_17_124_b2
private theorem mean17_125 : core data17 dataPacked17 125 = true :=
  numericU125 Numeric.ok_17_125_a4 Numeric.ok_17_125_a3 Numeric.ok_17_125_a2 Numeric.ok_17_125_b4 Numeric.ok_17_125_b3 Numeric.ok_17_125_b2
private theorem mean17_126 : core data17 dataPacked17 126 = true :=
  numericU126 Numeric.ok_17_126_a4 Numeric.ok_17_126_a3 Numeric.ok_17_126_a2 Numeric.ok_17_126_b4 Numeric.ok_17_126_b3 Numeric.ok_17_126_b2
private theorem mean17_127 : core data17 dataPacked17 127 = true :=
  numericU127 Numeric.ok_17_127_a4 Numeric.ok_17_127_a3 Numeric.ok_17_127_a2 Numeric.ok_17_127_b4 Numeric.ok_17_127_b3 Numeric.ok_17_127_b2

theorem spanE17V120 : Segment data17 dataPacked17 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean17_120)
  (single mean17_121))
  (join 122 1 1
  (single mean17_122)
  (single mean17_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean17_124)
  (single mean17_125))
  (join 126 1 1
  (single mean17_126)
  (single mean17_127))))

private theorem mean17_128 : core data17 dataPacked17 128 = true :=
  numericU128 Numeric.ok_17_128_a4 Numeric.ok_17_128_a3 Numeric.ok_17_128_a2 Numeric.ok_17_128_b4 Numeric.ok_17_128_b3 Numeric.ok_17_128_b2
private theorem mean17_129 : core data17 dataPacked17 129 = true :=
  numericU129 Numeric.ok_17_129_a4 Numeric.ok_17_129_a3 Numeric.ok_17_129_a2 Numeric.ok_17_129_b4 Numeric.ok_17_129_b3 Numeric.ok_17_129_b2
private theorem mean17_130 : core data17 dataPacked17 130 = true :=
  numericU130 Numeric.ok_17_130_a4 Numeric.ok_17_130_a3 Numeric.ok_17_130_a2 Numeric.ok_17_130_b4 Numeric.ok_17_130_b3 Numeric.ok_17_130_b2
private theorem mean17_131 : core data17 dataPacked17 131 = true :=
  numericU131 Numeric.ok_17_131_a4 Numeric.ok_17_131_a3 Numeric.ok_17_131_a2 Numeric.ok_17_131_b4 Numeric.ok_17_131_b3 Numeric.ok_17_131_b2
private theorem mean17_132 : core data17 dataPacked17 132 = true :=
  numericU132 Numeric.ok_17_132_a4 Numeric.ok_17_132_a3 Numeric.ok_17_132_a2 Numeric.ok_17_132_b4 Numeric.ok_17_132_b3 Numeric.ok_17_132_b2
private theorem mean17_133 : core data17 dataPacked17 133 = true :=
  numericU133 Numeric.ok_17_133_a4 Numeric.ok_17_133_a3 Numeric.ok_17_133_a2 Numeric.ok_17_133_b4 Numeric.ok_17_133_b3 Numeric.ok_17_133_b2
private theorem mean17_134 : core data17 dataPacked17 134 = true :=
  numericU134 Numeric.ok_17_134_a4 Numeric.ok_17_134_a3 Numeric.ok_17_134_a2 Numeric.ok_17_134_b4 Numeric.ok_17_134_b3 Numeric.ok_17_134_b2
private theorem mean17_135 : core data17 dataPacked17 135 = true :=
  numericU135 Numeric.ok_17_135_a4 Numeric.ok_17_135_a3 Numeric.ok_17_135_a2 Numeric.ok_17_135_b4 Numeric.ok_17_135_b3 Numeric.ok_17_135_b2

theorem spanE17V128 : Segment data17 dataPacked17 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean17_128)
  (single mean17_129))
  (join 130 1 1
  (single mean17_130)
  (single mean17_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean17_132)
  (single mean17_133))
  (join 134 1 1
  (single mean17_134)
  (single mean17_135))))

private theorem mean17_136 : core data17 dataPacked17 136 = true :=
  numericU136 Numeric.ok_17_136_a4 Numeric.ok_17_136_a3 Numeric.ok_17_136_a2 Numeric.ok_17_136_b4 Numeric.ok_17_136_b3 Numeric.ok_17_136_b2
private theorem mean17_137 : core data17 dataPacked17 137 = true :=
  numericU137 Numeric.ok_17_137_a4 Numeric.ok_17_137_a3 Numeric.ok_17_137_a2 Numeric.ok_17_137_b4 Numeric.ok_17_137_b3 Numeric.ok_17_137_b2
private theorem mean17_138 : core data17 dataPacked17 138 = true :=
  numericU138 Numeric.ok_17_138_a4 Numeric.ok_17_138_a3 Numeric.ok_17_138_a2 Numeric.ok_17_138_b4 Numeric.ok_17_138_b3 Numeric.ok_17_138_b2
private theorem mean17_139 : core data17 dataPacked17 139 = true :=
  numericU139 Numeric.ok_17_139_a4 Numeric.ok_17_139_a3 Numeric.ok_17_139_a2 Numeric.ok_17_139_b4 Numeric.ok_17_139_b3 Numeric.ok_17_139_b2
private theorem mean17_140 : core data17 dataPacked17 140 = true :=
  numericU140 Numeric.ok_17_140_a4 Numeric.ok_17_140_a3 Numeric.ok_17_140_a2 Numeric.ok_17_140_b4 Numeric.ok_17_140_b3 Numeric.ok_17_140_b2
private theorem mean17_141 : core data17 dataPacked17 141 = true :=
  numericU141 Numeric.ok_17_141_a4 Numeric.ok_17_141_a3 Numeric.ok_17_141_a2 Numeric.ok_17_141_b4 Numeric.ok_17_141_b3 Numeric.ok_17_141_b2
private theorem mean17_142 : core data17 dataPacked17 142 = true :=
  numericU142 Numeric.ok_17_142_a4 Numeric.ok_17_142_a3 Numeric.ok_17_142_a2 Numeric.ok_17_142_b4 Numeric.ok_17_142_b3 Numeric.ok_17_142_b2
private theorem mean17_143 : core data17 dataPacked17 143 = true :=
  numericU143 Numeric.ok_17_143_a4 Numeric.ok_17_143_a3 Numeric.ok_17_143_a2 Numeric.ok_17_143_b4 Numeric.ok_17_143_b3 Numeric.ok_17_143_b2

theorem spanE17V136 : Segment data17 dataPacked17 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean17_136)
  (single mean17_137))
  (join 138 1 1
  (single mean17_138)
  (single mean17_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean17_140)
  (single mean17_141))
  (join 142 1 1
  (single mean17_142)
  (single mean17_143))))

private theorem mean17_144 : core data17 dataPacked17 144 = true :=
  numericU144 Numeric.ok_17_144_a4 Numeric.ok_17_144_a3 Numeric.ok_17_144_a2 Numeric.ok_17_144_b4 Numeric.ok_17_144_b3 Numeric.ok_17_144_b2
private theorem mean17_145 : core data17 dataPacked17 145 = true :=
  numericU145 Numeric.ok_17_145_a4 Numeric.ok_17_145_a3 Numeric.ok_17_145_a2 Numeric.ok_17_145_b4 Numeric.ok_17_145_b3 Numeric.ok_17_145_b2
private theorem mean17_146 : core data17 dataPacked17 146 = true :=
  numericU146 Numeric.ok_17_146_a4 Numeric.ok_17_146_a3 Numeric.ok_17_146_a2 Numeric.ok_17_146_b4 Numeric.ok_17_146_b3 Numeric.ok_17_146_b2
private theorem mean17_147 : core data17 dataPacked17 147 = true :=
  numericU147 Numeric.ok_17_147_a4 Numeric.ok_17_147_a3 Numeric.ok_17_147_a2 Numeric.ok_17_147_b4 Numeric.ok_17_147_b3 Numeric.ok_17_147_b2
private theorem mean17_148 : core data17 dataPacked17 148 = true :=
  numericU148 Numeric.ok_17_148_a4 Numeric.ok_17_148_a3 Numeric.ok_17_148_a2 Numeric.ok_17_148_b4 Numeric.ok_17_148_b3 Numeric.ok_17_148_b2
private theorem mean17_149 : core data17 dataPacked17 149 = true :=
  numericU149 Numeric.ok_17_149_a4 Numeric.ok_17_149_a3 Numeric.ok_17_149_a2 Numeric.ok_17_149_b4 Numeric.ok_17_149_b3 Numeric.ok_17_149_b2
private theorem mean17_150 : core data17 dataPacked17 150 = true :=
  numericU150 Numeric.ok_17_150_a4 Numeric.ok_17_150_a3 Numeric.ok_17_150_a2 Numeric.ok_17_150_b4 Numeric.ok_17_150_b3 Numeric.ok_17_150_b2
private theorem mean17_151 : core data17 dataPacked17 151 = true :=
  numericU151 Numeric.ok_17_151_a4 Numeric.ok_17_151_a3 Numeric.ok_17_151_a2 Numeric.ok_17_151_b4 Numeric.ok_17_151_b3 Numeric.ok_17_151_b2

theorem spanE17V144 : Segment data17 dataPacked17 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean17_144)
  (single mean17_145))
  (join 146 1 1
  (single mean17_146)
  (single mean17_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean17_148)
  (single mean17_149))
  (join 150 1 1
  (single mean17_150)
  (single mean17_151))))

private theorem mean17_152 : core data17 dataPacked17 152 = true :=
  numericU152 Numeric.ok_17_152_a4 Numeric.ok_17_152_a3 Numeric.ok_17_152_a2 Numeric.ok_17_152_b4 Numeric.ok_17_152_b3 Numeric.ok_17_152_b2
private theorem mean17_153 : core data17 dataPacked17 153 = true :=
  numericU153 Numeric.ok_17_153_a4 Numeric.ok_17_153_a3 Numeric.ok_17_153_a2 Numeric.ok_17_153_b4 Numeric.ok_17_153_b3 Numeric.ok_17_153_b2
private theorem mean17_154 : core data17 dataPacked17 154 = true :=
  numericU154 Numeric.ok_17_154_a4 Numeric.ok_17_154_a3 Numeric.ok_17_154_a2 Numeric.ok_17_154_b4 Numeric.ok_17_154_b3 Numeric.ok_17_154_b2
private theorem mean17_155 : core data17 dataPacked17 155 = true :=
  numericU155 Numeric.ok_17_155_a4 Numeric.ok_17_155_a3 Numeric.ok_17_155_a2 Numeric.ok_17_155_b4 Numeric.ok_17_155_b3 Numeric.ok_17_155_b2
private theorem mean17_156 : core data17 dataPacked17 156 = true :=
  numericU156 Numeric.ok_17_156_a4 Numeric.ok_17_156_a3 Numeric.ok_17_156_a2 Numeric.ok_17_156_b4 Numeric.ok_17_156_b3 Numeric.ok_17_156_b2
private theorem mean17_157 : core data17 dataPacked17 157 = true :=
  numericU157 Numeric.ok_17_157_a4 Numeric.ok_17_157_a3 Numeric.ok_17_157_a2 Numeric.ok_17_157_b4 Numeric.ok_17_157_b3 Numeric.ok_17_157_b2
private theorem mean17_158 : core data17 dataPacked17 158 = true :=
  numericU158 Numeric.ok_17_158_a4 Numeric.ok_17_158_a3 Numeric.ok_17_158_a2 Numeric.ok_17_158_b4 Numeric.ok_17_158_b3 Numeric.ok_17_158_b2
private theorem mean17_159 : core data17 dataPacked17 159 = true :=
  numericU159 Numeric.ok_17_159_a4 Numeric.ok_17_159_a3 Numeric.ok_17_159_a2 Numeric.ok_17_159_b4 Numeric.ok_17_159_b3 Numeric.ok_17_159_b2

theorem spanE17V152 : Segment data17 dataPacked17 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean17_152)
  (single mean17_153))
  (join 154 1 1
  (single mean17_154)
  (single mean17_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean17_156)
  (single mean17_157))
  (join 158 1 1
  (single mean17_158)
  (single mean17_159))))

private theorem mean17_160 : core data17 dataPacked17 160 = true :=
  numericU160 Numeric.ok_17_160_a4 Numeric.ok_17_160_a3 Numeric.ok_17_160_a2 Numeric.ok_17_160_b4 Numeric.ok_17_160_b3 Numeric.ok_17_160_b2
private theorem mean17_161 : core data17 dataPacked17 161 = true :=
  numericU161 Numeric.ok_17_161_a4 Numeric.ok_17_161_a3 Numeric.ok_17_161_a2 Numeric.ok_17_161_b4 Numeric.ok_17_161_b3 Numeric.ok_17_161_b2
private theorem mean17_162 : core data17 dataPacked17 162 = true :=
  numericU162 Numeric.ok_17_162_a4 Numeric.ok_17_162_a3 Numeric.ok_17_162_a2 Numeric.ok_17_162_b4 Numeric.ok_17_162_b3 Numeric.ok_17_162_b2
private theorem mean17_163 : core data17 dataPacked17 163 = true :=
  numericU163 Numeric.ok_17_163_a4 Numeric.ok_17_163_a3 Numeric.ok_17_163_a2 Numeric.ok_17_163_b4 Numeric.ok_17_163_b3 Numeric.ok_17_163_b2
private theorem mean17_164 : core data17 dataPacked17 164 = true :=
  numericU164 Numeric.ok_17_164_a4 Numeric.ok_17_164_a3 Numeric.ok_17_164_a2 Numeric.ok_17_164_b4 Numeric.ok_17_164_b3 Numeric.ok_17_164_b2
private theorem mean17_165 : core data17 dataPacked17 165 = true :=
  numericU165 Numeric.ok_17_165_a4 Numeric.ok_17_165_a3 Numeric.ok_17_165_a2 Numeric.ok_17_165_b4 Numeric.ok_17_165_b3 Numeric.ok_17_165_b2
private theorem mean17_166 : core data17 dataPacked17 166 = true :=
  numericU166 Numeric.ok_17_166_a4 Numeric.ok_17_166_a3 Numeric.ok_17_166_a2 Numeric.ok_17_166_b4 Numeric.ok_17_166_b3 Numeric.ok_17_166_b2
private theorem mean17_167 : core data17 dataPacked17 167 = true :=
  numericU167 Numeric.ok_17_167_a4 Numeric.ok_17_167_a3 Numeric.ok_17_167_a2 Numeric.ok_17_167_b4 Numeric.ok_17_167_b3 Numeric.ok_17_167_b2

theorem spanE17V160 : Segment data17 dataPacked17 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean17_160)
  (single mean17_161))
  (join 162 1 1
  (single mean17_162)
  (single mean17_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean17_164)
  (single mean17_165))
  (join 166 1 1
  (single mean17_166)
  (single mean17_167))))

private theorem mean17_168 : core data17 dataPacked17 168 = true :=
  numericU168 Numeric.ok_17_168_a4 Numeric.ok_17_168_a3 Numeric.ok_17_168_a2 Numeric.ok_17_168_b4 Numeric.ok_17_168_b3 Numeric.ok_17_168_b2
private theorem mean17_169 : core data17 dataPacked17 169 = true :=
  numericU169 Numeric.ok_17_169_a4 Numeric.ok_17_169_a3 Numeric.ok_17_169_a2 Numeric.ok_17_169_b4 Numeric.ok_17_169_b3 Numeric.ok_17_169_b2
private theorem mean17_170 : core data17 dataPacked17 170 = true :=
  numericU170 Numeric.ok_17_170_a4 Numeric.ok_17_170_a3 Numeric.ok_17_170_a2 Numeric.ok_17_170_b4 Numeric.ok_17_170_b3 Numeric.ok_17_170_b2
private theorem mean17_171 : core data17 dataPacked17 171 = true :=
  numericU171 Numeric.ok_17_171_a4 Numeric.ok_17_171_a3 Numeric.ok_17_171_a2 Numeric.ok_17_171_b4 Numeric.ok_17_171_b3 Numeric.ok_17_171_b2
private theorem mean17_172 : core data17 dataPacked17 172 = true :=
  numericU172 Numeric.ok_17_172_a4 Numeric.ok_17_172_a3 Numeric.ok_17_172_a2 Numeric.ok_17_172_b4 Numeric.ok_17_172_b3 Numeric.ok_17_172_b2
private theorem mean17_173 : core data17 dataPacked17 173 = true :=
  numericU173 Numeric.ok_17_173_a4 Numeric.ok_17_173_a3 Numeric.ok_17_173_a2 Numeric.ok_17_173_b4 Numeric.ok_17_173_b3 Numeric.ok_17_173_b2
private theorem mean17_174 : core data17 dataPacked17 174 = true :=
  numericU174 Numeric.ok_17_174_a4 Numeric.ok_17_174_a3 Numeric.ok_17_174_a2 Numeric.ok_17_174_b4 Numeric.ok_17_174_b3 Numeric.ok_17_174_b2
private theorem mean17_175 : core data17 dataPacked17 175 = true :=
  numericU175 Numeric.ok_17_175_a4 Numeric.ok_17_175_a3 Numeric.ok_17_175_a2 Numeric.ok_17_175_b4 Numeric.ok_17_175_b3 Numeric.ok_17_175_b2

theorem spanE17V168 : Segment data17 dataPacked17 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean17_168)
  (single mean17_169))
  (join 170 1 1
  (single mean17_170)
  (single mean17_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean17_172)
  (single mean17_173))
  (join 174 1 1
  (single mean17_174)
  (single mean17_175))))

private theorem mean17_176 : core data17 dataPacked17 176 = true :=
  numericU176 Numeric.ok_17_176_a4 Numeric.ok_17_176_a3 Numeric.ok_17_176_a2 Numeric.ok_17_176_b4 Numeric.ok_17_176_b3 Numeric.ok_17_176_b2
private theorem mean17_177 : core data17 dataPacked17 177 = true :=
  numericU177 Numeric.ok_17_177_a4 Numeric.ok_17_177_a3 Numeric.ok_17_177_a2 Numeric.ok_17_177_b4 Numeric.ok_17_177_b3 Numeric.ok_17_177_b2
private theorem mean17_178 : core data17 dataPacked17 178 = true :=
  numericU178 Numeric.ok_17_178_a4 Numeric.ok_17_178_a3 Numeric.ok_17_178_a2 Numeric.ok_17_178_b4 Numeric.ok_17_178_b3 Numeric.ok_17_178_b2
private theorem mean17_179 : core data17 dataPacked17 179 = true :=
  numericU179 Numeric.ok_17_179_a4 Numeric.ok_17_179_a3 Numeric.ok_17_179_a2 Numeric.ok_17_179_b4 Numeric.ok_17_179_b3 Numeric.ok_17_179_b2
private theorem mean17_180 : core data17 dataPacked17 180 = true :=
  numericU180 Numeric.ok_17_180_a4 Numeric.ok_17_180_a3 Numeric.ok_17_180_a2 Numeric.ok_17_180_b4 Numeric.ok_17_180_b3 Numeric.ok_17_180_b2
private theorem mean17_181 : core data17 dataPacked17 181 = true :=
  numericU181 Numeric.ok_17_181_a4 Numeric.ok_17_181_a3 Numeric.ok_17_181_a2 Numeric.ok_17_181_b4 Numeric.ok_17_181_b3 Numeric.ok_17_181_b2
private theorem mean17_182 : core data17 dataPacked17 182 = true :=
  numericU182 Numeric.ok_17_182_a4 Numeric.ok_17_182_a3 Numeric.ok_17_182_a2 Numeric.ok_17_182_b4 Numeric.ok_17_182_b3 Numeric.ok_17_182_b2
private theorem mean17_183 : core data17 dataPacked17 183 = true :=
  numericU183 Numeric.ok_17_183_a4 Numeric.ok_17_183_a3 Numeric.ok_17_183_a2 Numeric.ok_17_183_b4 Numeric.ok_17_183_b3 Numeric.ok_17_183_b2

theorem spanE17V176 : Segment data17 dataPacked17 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean17_176)
  (single mean17_177))
  (join 178 1 1
  (single mean17_178)
  (single mean17_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean17_180)
  (single mean17_181))
  (join 182 1 1
  (single mean17_182)
  (single mean17_183))))


end Reservations.Exterior.CertKernel.Ultra
