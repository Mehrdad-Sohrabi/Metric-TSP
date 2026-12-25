import Reservations.UltraData18
import Reservations.TestU000
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E18V000
import Reservations.Numeric.E18V008
import Reservations.Numeric.E18V016
import Reservations.Numeric.E18V024
import Reservations.Numeric.E18V032
import Reservations.Numeric.E18V040
import Reservations.Numeric.E18V048
import Reservations.Numeric.E18V056
import Reservations.Numeric.E18V064
import Reservations.Numeric.E18V072
import Reservations.Numeric.E18V080
import Reservations.Numeric.E18V088
import Reservations.Numeric.E18V096
import Reservations.Numeric.E18V104
import Reservations.Numeric.E18V112
import Reservations.Numeric.E18V120
import Reservations.Numeric.E18V128
import Reservations.Numeric.E18V136
import Reservations.Numeric.E18V144
import Reservations.Numeric.E18V152
import Reservations.Numeric.E18V160
import Reservations.Numeric.E18V168
import Reservations.Numeric.E18V176
import Reservations.Numeric.E18V184
import Reservations.Numeric.E18V192

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean18_000 : core data18 dataPacked18 0 = true :=
  numericU000 Numeric.ok_18_000_a4 Numeric.ok_18_000_a3 Numeric.ok_18_000_a2 Numeric.ok_18_000_a1
private theorem mean18_001 : core data18 dataPacked18 1 = true :=
  numericU001 Numeric.ok_18_001_a4 Numeric.ok_18_001_a3 Numeric.ok_18_001_a2 Numeric.ok_18_001_a1
private theorem mean18_002 : core data18 dataPacked18 2 = true :=
  numericU002 Numeric.ok_18_002_a4 Numeric.ok_18_002_a3 Numeric.ok_18_002_a2 Numeric.ok_18_002_a1
private theorem mean18_003 : core data18 dataPacked18 3 = true :=
  numericU003 Numeric.ok_18_003_a4 Numeric.ok_18_003_a3 Numeric.ok_18_003_a2 Numeric.ok_18_003_a1
private theorem mean18_004 : core data18 dataPacked18 4 = true :=
  numericU004 Numeric.ok_18_004_a4 Numeric.ok_18_004_a3 Numeric.ok_18_004_a2 Numeric.ok_18_004_a1
private theorem mean18_005 : core data18 dataPacked18 5 = true :=
  numericU005 Numeric.ok_18_005_a4 Numeric.ok_18_005_a3 Numeric.ok_18_005_a2 Numeric.ok_18_005_a1
private theorem mean18_006 : core data18 dataPacked18 6 = true :=
  numericU006 Numeric.ok_18_006_a4 Numeric.ok_18_006_a3 Numeric.ok_18_006_a2 Numeric.ok_18_006_a1
private theorem mean18_007 : core data18 dataPacked18 7 = true :=
  numericU007 Numeric.ok_18_007_a4 Numeric.ok_18_007_a3 Numeric.ok_18_007_a2 Numeric.ok_18_007_a1

theorem spanE18V000 : Segment data18 dataPacked18 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean18_000)
  (single mean18_001))
  (join 2 1 1
  (single mean18_002)
  (single mean18_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean18_004)
  (single mean18_005))
  (join 6 1 1
  (single mean18_006)
  (single mean18_007))))

private theorem mean18_008 : core data18 dataPacked18 8 = true :=
  numericU008 Numeric.ok_18_008_a4 Numeric.ok_18_008_a3 Numeric.ok_18_008_a2 Numeric.ok_18_008_a1
private theorem mean18_009 : core data18 dataPacked18 9 = true :=
  numericU009 Numeric.ok_18_009_a4 Numeric.ok_18_009_a3 Numeric.ok_18_009_a2 Numeric.ok_18_009_a1
private theorem mean18_010 : core data18 dataPacked18 10 = true :=
  numericU010 Numeric.ok_18_010_a4 Numeric.ok_18_010_a3 Numeric.ok_18_010_a2 Numeric.ok_18_010_a1
private theorem mean18_011 : core data18 dataPacked18 11 = true :=
  numericU011 Numeric.ok_18_011_a4 Numeric.ok_18_011_a3 Numeric.ok_18_011_a2 Numeric.ok_18_011_a1
private theorem mean18_012 : core data18 dataPacked18 12 = true :=
  numericU012 Numeric.ok_18_012_a4 Numeric.ok_18_012_a3 Numeric.ok_18_012_a2 Numeric.ok_18_012_a1
private theorem mean18_013 : core data18 dataPacked18 13 = true :=
  numericU013 Numeric.ok_18_013_a4 Numeric.ok_18_013_a3 Numeric.ok_18_013_a2 Numeric.ok_18_013_a1
private theorem mean18_014 : core data18 dataPacked18 14 = true :=
  numericU014 Numeric.ok_18_014_a4 Numeric.ok_18_014_a3 Numeric.ok_18_014_a2 Numeric.ok_18_014_a1
private theorem mean18_015 : core data18 dataPacked18 15 = true :=
  numericU015 Numeric.ok_18_015_a4 Numeric.ok_18_015_a3 Numeric.ok_18_015_a2 Numeric.ok_18_015_a1

theorem spanE18V008 : Segment data18 dataPacked18 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean18_008)
  (single mean18_009))
  (join 10 1 1
  (single mean18_010)
  (single mean18_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean18_012)
  (single mean18_013))
  (join 14 1 1
  (single mean18_014)
  (single mean18_015))))

private theorem mean18_016 : core data18 dataPacked18 16 = true :=
  numericU016 Numeric.ok_18_016_a4 Numeric.ok_18_016_a3 Numeric.ok_18_016_a2 Numeric.ok_18_016_a1
private theorem mean18_017 : core data18 dataPacked18 17 = true :=
  numericU017 Numeric.ok_18_017_a4 Numeric.ok_18_017_a3 Numeric.ok_18_017_a2 Numeric.ok_18_017_a1
private theorem mean18_018 : core data18 dataPacked18 18 = true :=
  numericU018 Numeric.ok_18_018_a4 Numeric.ok_18_018_a3 Numeric.ok_18_018_a2 Numeric.ok_18_018_a1
private theorem mean18_019 : core data18 dataPacked18 19 = true :=
  numericU019 Numeric.ok_18_019_a4 Numeric.ok_18_019_a3 Numeric.ok_18_019_a2 Numeric.ok_18_019_a1
private theorem mean18_020 : core data18 dataPacked18 20 = true :=
  numericU020 Numeric.ok_18_020_a4 Numeric.ok_18_020_a3 Numeric.ok_18_020_a2 Numeric.ok_18_020_a1
private theorem mean18_021 : core data18 dataPacked18 21 = true :=
  numericU021 Numeric.ok_18_021_a4 Numeric.ok_18_021_a3 Numeric.ok_18_021_a2 Numeric.ok_18_021_a1
private theorem mean18_022 : core data18 dataPacked18 22 = true :=
  numericU022 Numeric.ok_18_022_a4 Numeric.ok_18_022_a3 Numeric.ok_18_022_a2 Numeric.ok_18_022_a1
private theorem mean18_023 : core data18 dataPacked18 23 = true :=
  numericU023 Numeric.ok_18_023_a4 Numeric.ok_18_023_a3 Numeric.ok_18_023_a2 Numeric.ok_18_023_a1

theorem spanE18V016 : Segment data18 dataPacked18 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean18_016)
  (single mean18_017))
  (join 18 1 1
  (single mean18_018)
  (single mean18_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean18_020)
  (single mean18_021))
  (join 22 1 1
  (single mean18_022)
  (single mean18_023))))

private theorem mean18_024 : core data18 dataPacked18 24 = true :=
  numericU024 Numeric.ok_18_024_a4 Numeric.ok_18_024_a3 Numeric.ok_18_024_a2 Numeric.ok_18_024_a1
private theorem mean18_025 : core data18 dataPacked18 25 = true :=
  numericU025 Numeric.ok_18_025_a4 Numeric.ok_18_025_a3 Numeric.ok_18_025_a2 Numeric.ok_18_025_a1
private theorem mean18_026 : core data18 dataPacked18 26 = true :=
  numericU026 Numeric.ok_18_026_a4 Numeric.ok_18_026_a3 Numeric.ok_18_026_a2 Numeric.ok_18_026_a1
private theorem mean18_027 : core data18 dataPacked18 27 = true :=
  numericU027 Numeric.ok_18_027_a4 Numeric.ok_18_027_a3 Numeric.ok_18_027_a2 Numeric.ok_18_027_a1
private theorem mean18_028 : core data18 dataPacked18 28 = true :=
  numericU028 Numeric.ok_18_028_a4 Numeric.ok_18_028_a3 Numeric.ok_18_028_a2 Numeric.ok_18_028_a1
private theorem mean18_029 : core data18 dataPacked18 29 = true :=
  numericU029 Numeric.ok_18_029_a4 Numeric.ok_18_029_a3 Numeric.ok_18_029_a2 Numeric.ok_18_029_a1
private theorem mean18_030 : core data18 dataPacked18 30 = true :=
  numericU030 Numeric.ok_18_030_a4 Numeric.ok_18_030_a3 Numeric.ok_18_030_a2 Numeric.ok_18_030_a1
private theorem mean18_031 : core data18 dataPacked18 31 = true :=
  numericU031 Numeric.ok_18_031_a4 Numeric.ok_18_031_a3 Numeric.ok_18_031_a2 Numeric.ok_18_031_a1

theorem spanE18V024 : Segment data18 dataPacked18 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean18_024)
  (single mean18_025))
  (join 26 1 1
  (single mean18_026)
  (single mean18_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean18_028)
  (single mean18_029))
  (join 30 1 1
  (single mean18_030)
  (single mean18_031))))

private theorem mean18_032 : core data18 dataPacked18 32 = true :=
  numericU032 Numeric.ok_18_032_a4 Numeric.ok_18_032_a3 Numeric.ok_18_032_a2 Numeric.ok_18_032_a1
private theorem mean18_033 : core data18 dataPacked18 33 = true :=
  numericU033 Numeric.ok_18_033_a4 Numeric.ok_18_033_a3 Numeric.ok_18_033_a2 Numeric.ok_18_033_a1
private theorem mean18_034 : core data18 dataPacked18 34 = true :=
  numericU034 Numeric.ok_18_034_a4 Numeric.ok_18_034_a3 Numeric.ok_18_034_a2 Numeric.ok_18_034_a1
private theorem mean18_035 : core data18 dataPacked18 35 = true :=
  numericU035 Numeric.ok_18_035_a4 Numeric.ok_18_035_a3 Numeric.ok_18_035_a2 Numeric.ok_18_035_a1
private theorem mean18_036 : core data18 dataPacked18 36 = true :=
  numericU036 Numeric.ok_18_036_a4 Numeric.ok_18_036_a3 Numeric.ok_18_036_a2 Numeric.ok_18_036_a1
private theorem mean18_037 : core data18 dataPacked18 37 = true :=
  numericU037 Numeric.ok_18_037_a4 Numeric.ok_18_037_a3 Numeric.ok_18_037_a2 Numeric.ok_18_037_a1
private theorem mean18_038 : core data18 dataPacked18 38 = true :=
  numericU038 Numeric.ok_18_038_a4 Numeric.ok_18_038_a3 Numeric.ok_18_038_a2 Numeric.ok_18_038_a1
private theorem mean18_039 : core data18 dataPacked18 39 = true :=
  numericU039 Numeric.ok_18_039_a4 Numeric.ok_18_039_a3 Numeric.ok_18_039_a2 Numeric.ok_18_039_a1

theorem spanE18V032 : Segment data18 dataPacked18 32 8 :=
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

private theorem mean18_040 : core data18 dataPacked18 40 = true :=
  numericU040 Numeric.ok_18_040_a4 Numeric.ok_18_040_a3 Numeric.ok_18_040_a2 Numeric.ok_18_040_a1
private theorem mean18_041 : core data18 dataPacked18 41 = true :=
  numericU041 Numeric.ok_18_041_a4 Numeric.ok_18_041_a3 Numeric.ok_18_041_a2 Numeric.ok_18_041_a1
private theorem mean18_042 : core data18 dataPacked18 42 = true :=
  numericU042 Numeric.ok_18_042_a4 Numeric.ok_18_042_a3 Numeric.ok_18_042_a2 Numeric.ok_18_042_a1
private theorem mean18_043 : core data18 dataPacked18 43 = true :=
  numericU043 Numeric.ok_18_043_a4 Numeric.ok_18_043_a3 Numeric.ok_18_043_a2 Numeric.ok_18_043_a1
private theorem mean18_044 : core data18 dataPacked18 44 = true :=
  numericU044 Numeric.ok_18_044_a4 Numeric.ok_18_044_a3 Numeric.ok_18_044_a2 Numeric.ok_18_044_a1
private theorem mean18_045 : core data18 dataPacked18 45 = true :=
  numericU045 Numeric.ok_18_045_a4 Numeric.ok_18_045_a3 Numeric.ok_18_045_a2 Numeric.ok_18_045_a1
private theorem mean18_046 : core data18 dataPacked18 46 = true :=
  numericU046 Numeric.ok_18_046_a4 Numeric.ok_18_046_a3 Numeric.ok_18_046_a2 Numeric.ok_18_046_a1
private theorem mean18_047 : core data18 dataPacked18 47 = true :=
  numericU047 Numeric.ok_18_047_a4 Numeric.ok_18_047_a3 Numeric.ok_18_047_a2 Numeric.ok_18_047_a1

theorem spanE18V040 : Segment data18 dataPacked18 40 8 :=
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

private theorem mean18_048 : core data18 dataPacked18 48 = true :=
  numericU048 Numeric.ok_18_048_a4 Numeric.ok_18_048_a3 Numeric.ok_18_048_a2 Numeric.ok_18_048_a1
private theorem mean18_049 : core data18 dataPacked18 49 = true :=
  numericU049 Numeric.ok_18_049_a4 Numeric.ok_18_049_a3 Numeric.ok_18_049_a2 Numeric.ok_18_049_a1
private theorem mean18_050 : core data18 dataPacked18 50 = true :=
  numericU050 Numeric.ok_18_050_a4 Numeric.ok_18_050_a3 Numeric.ok_18_050_a2 Numeric.ok_18_050_a1
private theorem mean18_051 : core data18 dataPacked18 51 = true :=
  numericU051 Numeric.ok_18_051_a4 Numeric.ok_18_051_a3 Numeric.ok_18_051_a2 Numeric.ok_18_051_a1
private theorem mean18_052 : core data18 dataPacked18 52 = true :=
  numericU052 Numeric.ok_18_052_a4 Numeric.ok_18_052_a3 Numeric.ok_18_052_a2 Numeric.ok_18_052_a1
private theorem mean18_053 : core data18 dataPacked18 53 = true :=
  numericU053 Numeric.ok_18_053_a4 Numeric.ok_18_053_a3 Numeric.ok_18_053_a2 Numeric.ok_18_053_a1
private theorem mean18_054 : core data18 dataPacked18 54 = true :=
  numericU054 Numeric.ok_18_054_a4 Numeric.ok_18_054_a3 Numeric.ok_18_054_a2 Numeric.ok_18_054_a1
private theorem mean18_055 : core data18 dataPacked18 55 = true :=
  numericU055 Numeric.ok_18_055_a4 Numeric.ok_18_055_a3 Numeric.ok_18_055_a2 Numeric.ok_18_055_a1

theorem spanE18V048 : Segment data18 dataPacked18 48 8 :=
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

private theorem mean18_056 : core data18 dataPacked18 56 = true :=
  numericU056 Numeric.ok_18_056_a4 Numeric.ok_18_056_a3 Numeric.ok_18_056_a2 Numeric.ok_18_056_a1
private theorem mean18_057 : core data18 dataPacked18 57 = true :=
  numericU057 Numeric.ok_18_057_a4 Numeric.ok_18_057_a3 Numeric.ok_18_057_a2 Numeric.ok_18_057_a1
private theorem mean18_058 : core data18 dataPacked18 58 = true :=
  numericU058 Numeric.ok_18_058_a4 Numeric.ok_18_058_a3 Numeric.ok_18_058_a2 Numeric.ok_18_058_a1
private theorem mean18_059 : core data18 dataPacked18 59 = true :=
  numericU059 Numeric.ok_18_059_a4 Numeric.ok_18_059_a3 Numeric.ok_18_059_a2 Numeric.ok_18_059_a1
private theorem mean18_060 : core data18 dataPacked18 60 = true :=
  numericU060 Numeric.ok_18_060_a4 Numeric.ok_18_060_a3 Numeric.ok_18_060_a2 Numeric.ok_18_060_a1
private theorem mean18_061 : core data18 dataPacked18 61 = true :=
  numericU061 Numeric.ok_18_061_a4 Numeric.ok_18_061_a3 Numeric.ok_18_061_a2 Numeric.ok_18_061_a1
private theorem mean18_062 : core data18 dataPacked18 62 = true :=
  numericU062 Numeric.ok_18_062_a4 Numeric.ok_18_062_a3 Numeric.ok_18_062_a2 Numeric.ok_18_062_a1
private theorem mean18_063 : core data18 dataPacked18 63 = true :=
  numericU063 Numeric.ok_18_063_a4 Numeric.ok_18_063_a3 Numeric.ok_18_063_a2 Numeric.ok_18_063_a1

theorem spanE18V056 : Segment data18 dataPacked18 56 8 :=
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

private theorem mean18_064 : core data18 dataPacked18 64 = true :=
  numericU064 Numeric.ok_18_064_a4 Numeric.ok_18_064_a3 Numeric.ok_18_064_a2 Numeric.ok_18_064_a1
private theorem mean18_065 : core data18 dataPacked18 65 = true :=
  numericU065 Numeric.ok_18_065_a4 Numeric.ok_18_065_a3 Numeric.ok_18_065_a2 Numeric.ok_18_065_a1
private theorem mean18_066 : core data18 dataPacked18 66 = true :=
  numericU066 Numeric.ok_18_066_a4 Numeric.ok_18_066_a3 Numeric.ok_18_066_a2 Numeric.ok_18_066_a1
private theorem mean18_067 : core data18 dataPacked18 67 = true :=
  numericU067 Numeric.ok_18_067_a4 Numeric.ok_18_067_a3 Numeric.ok_18_067_a2 Numeric.ok_18_067_a1
private theorem mean18_068 : core data18 dataPacked18 68 = true :=
  numericU068 Numeric.ok_18_068_a4 Numeric.ok_18_068_a3 Numeric.ok_18_068_a2 Numeric.ok_18_068_a1
private theorem mean18_069 : core data18 dataPacked18 69 = true :=
  numericU069 Numeric.ok_18_069_a4 Numeric.ok_18_069_a3 Numeric.ok_18_069_a2 Numeric.ok_18_069_a1
private theorem mean18_070 : core data18 dataPacked18 70 = true :=
  numericU070 Numeric.ok_18_070_a4 Numeric.ok_18_070_a3 Numeric.ok_18_070_a2 Numeric.ok_18_070_a1
private theorem mean18_071 : core data18 dataPacked18 71 = true :=
  numericU071 Numeric.ok_18_071_a4 Numeric.ok_18_071_a3 Numeric.ok_18_071_a2 Numeric.ok_18_071_a1

theorem spanE18V064 : Segment data18 dataPacked18 64 8 :=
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

private theorem mean18_072 : core data18 dataPacked18 72 = true :=
  numericU072 Numeric.ok_18_072_a4 Numeric.ok_18_072_a3 Numeric.ok_18_072_a2 Numeric.ok_18_072_a1
private theorem mean18_073 : core data18 dataPacked18 73 = true :=
  numericU073 Numeric.ok_18_073_a4 Numeric.ok_18_073_a3 Numeric.ok_18_073_a2 Numeric.ok_18_073_a1
private theorem mean18_074 : core data18 dataPacked18 74 = true :=
  numericU074 Numeric.ok_18_074_a4 Numeric.ok_18_074_a3 Numeric.ok_18_074_a2 Numeric.ok_18_074_a1
private theorem mean18_075 : core data18 dataPacked18 75 = true :=
  numericU075 Numeric.ok_18_075_a4 Numeric.ok_18_075_a3 Numeric.ok_18_075_a2 Numeric.ok_18_075_a1
private theorem mean18_076 : core data18 dataPacked18 76 = true :=
  numericU076 Numeric.ok_18_076_a4 Numeric.ok_18_076_a3 Numeric.ok_18_076_a2 Numeric.ok_18_076_a1
private theorem mean18_077 : core data18 dataPacked18 77 = true :=
  numericU077 Numeric.ok_18_077_a4 Numeric.ok_18_077_a3 Numeric.ok_18_077_a2 Numeric.ok_18_077_a1
private theorem mean18_078 : core data18 dataPacked18 78 = true :=
  numericU078 Numeric.ok_18_078_a4 Numeric.ok_18_078_a3 Numeric.ok_18_078_a2 Numeric.ok_18_078_a1
private theorem mean18_079 : core data18 dataPacked18 79 = true :=
  numericU079 Numeric.ok_18_079_a4 Numeric.ok_18_079_a3 Numeric.ok_18_079_a2 Numeric.ok_18_079_a1

theorem spanE18V072 : Segment data18 dataPacked18 72 8 :=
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

private theorem mean18_080 : core data18 dataPacked18 80 = true :=
  numericU080 Numeric.ok_18_080_a4 Numeric.ok_18_080_a3 Numeric.ok_18_080_a2 Numeric.ok_18_080_a1
private theorem mean18_081 : core data18 dataPacked18 81 = true :=
  numericU081 Numeric.ok_18_081_a4 Numeric.ok_18_081_a3 Numeric.ok_18_081_a2 Numeric.ok_18_081_a1
private theorem mean18_082 : core data18 dataPacked18 82 = true :=
  numericU082 Numeric.ok_18_082_a4 Numeric.ok_18_082_a3 Numeric.ok_18_082_a2 Numeric.ok_18_082_a1
private theorem mean18_083 : core data18 dataPacked18 83 = true :=
  numericU083 Numeric.ok_18_083_a4 Numeric.ok_18_083_a3 Numeric.ok_18_083_a2 Numeric.ok_18_083_a1
private theorem mean18_084 : core data18 dataPacked18 84 = true :=
  numericU084 Numeric.ok_18_084_a4 Numeric.ok_18_084_a3 Numeric.ok_18_084_a2 Numeric.ok_18_084_a1
private theorem mean18_085 : core data18 dataPacked18 85 = true :=
  numericU085 Numeric.ok_18_085_a4 Numeric.ok_18_085_a3 Numeric.ok_18_085_a2 Numeric.ok_18_085_a1
private theorem mean18_086 : core data18 dataPacked18 86 = true :=
  numericU086 Numeric.ok_18_086_a4 Numeric.ok_18_086_a3 Numeric.ok_18_086_a2 Numeric.ok_18_086_a1
private theorem mean18_087 : core data18 dataPacked18 87 = true :=
  numericU087 Numeric.ok_18_087_a4 Numeric.ok_18_087_a3 Numeric.ok_18_087_a2 Numeric.ok_18_087_a1

theorem spanE18V080 : Segment data18 dataPacked18 80 8 :=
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

private theorem mean18_088 : core data18 dataPacked18 88 = true :=
  numericU088 Numeric.ok_18_088_a4 Numeric.ok_18_088_a3 Numeric.ok_18_088_a2 Numeric.ok_18_088_a1
private theorem mean18_089 : core data18 dataPacked18 89 = true :=
  numericU089 Numeric.ok_18_089_a4 Numeric.ok_18_089_a3 Numeric.ok_18_089_a2 Numeric.ok_18_089_a1
private theorem mean18_090 : core data18 dataPacked18 90 = true :=
  numericU090 Numeric.ok_18_090_a4 Numeric.ok_18_090_a3 Numeric.ok_18_090_a2 Numeric.ok_18_090_a1
private theorem mean18_091 : core data18 dataPacked18 91 = true :=
  numericU091 Numeric.ok_18_091_a4 Numeric.ok_18_091_a3 Numeric.ok_18_091_a2 Numeric.ok_18_091_a1
private theorem mean18_092 : core data18 dataPacked18 92 = true :=
  numericU092 Numeric.ok_18_092_a4 Numeric.ok_18_092_a3 Numeric.ok_18_092_a2 Numeric.ok_18_092_a1
private theorem mean18_093 : core data18 dataPacked18 93 = true :=
  numericU093 Numeric.ok_18_093_a4 Numeric.ok_18_093_a3 Numeric.ok_18_093_a2 Numeric.ok_18_093_a1
private theorem mean18_094 : core data18 dataPacked18 94 = true :=
  numericU094 Numeric.ok_18_094_a4 Numeric.ok_18_094_a3 Numeric.ok_18_094_a2 Numeric.ok_18_094_a1
private theorem mean18_095 : core data18 dataPacked18 95 = true :=
  numericU095 Numeric.ok_18_095_a4 Numeric.ok_18_095_a3 Numeric.ok_18_095_a2 Numeric.ok_18_095_a1

theorem spanE18V088 : Segment data18 dataPacked18 88 8 :=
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

private theorem mean18_096 : core data18 dataPacked18 96 = true :=
  numericU096 Numeric.ok_18_096_a4 Numeric.ok_18_096_a3 Numeric.ok_18_096_a2 Numeric.ok_18_096_a1
private theorem mean18_097 : core data18 dataPacked18 97 = true :=
  numericU097 Numeric.ok_18_097_a4 Numeric.ok_18_097_a3 Numeric.ok_18_097_a2 Numeric.ok_18_097_a1
private theorem mean18_098 : core data18 dataPacked18 98 = true :=
  numericU098 Numeric.ok_18_098_a4 Numeric.ok_18_098_a3 Numeric.ok_18_098_a2 Numeric.ok_18_098_a1
private theorem mean18_099 : core data18 dataPacked18 99 = true :=
  numericU099 Numeric.ok_18_099_a4 Numeric.ok_18_099_a3 Numeric.ok_18_099_a2 Numeric.ok_18_099_a1
private theorem mean18_100 : core data18 dataPacked18 100 = true :=
  numericU100 Numeric.ok_18_100_a4 Numeric.ok_18_100_a3 Numeric.ok_18_100_a2 Numeric.ok_18_100_b4 Numeric.ok_18_100_b3 Numeric.ok_18_100_b2
private theorem mean18_101 : core data18 dataPacked18 101 = true :=
  numericU101 Numeric.ok_18_101_a4 Numeric.ok_18_101_a3 Numeric.ok_18_101_a2 Numeric.ok_18_101_b4 Numeric.ok_18_101_b3 Numeric.ok_18_101_b2
private theorem mean18_102 : core data18 dataPacked18 102 = true :=
  numericU102 Numeric.ok_18_102_a4 Numeric.ok_18_102_a3 Numeric.ok_18_102_a2 Numeric.ok_18_102_b4 Numeric.ok_18_102_b3 Numeric.ok_18_102_b2
private theorem mean18_103 : core data18 dataPacked18 103 = true :=
  numericU103 Numeric.ok_18_103_a4 Numeric.ok_18_103_a3 Numeric.ok_18_103_a2 Numeric.ok_18_103_b4 Numeric.ok_18_103_b3 Numeric.ok_18_103_b2

theorem spanE18V096 : Segment data18 dataPacked18 96 8 :=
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

private theorem mean18_104 : core data18 dataPacked18 104 = true :=
  numericU104 Numeric.ok_18_104_a4 Numeric.ok_18_104_a3 Numeric.ok_18_104_a2 Numeric.ok_18_104_b4 Numeric.ok_18_104_b3 Numeric.ok_18_104_b2
private theorem mean18_105 : core data18 dataPacked18 105 = true :=
  numericU105 Numeric.ok_18_105_a4 Numeric.ok_18_105_a3 Numeric.ok_18_105_a2 Numeric.ok_18_105_b4 Numeric.ok_18_105_b3 Numeric.ok_18_105_b2
private theorem mean18_106 : core data18 dataPacked18 106 = true :=
  numericU106 Numeric.ok_18_106_a4 Numeric.ok_18_106_a3 Numeric.ok_18_106_a2 Numeric.ok_18_106_b4 Numeric.ok_18_106_b3 Numeric.ok_18_106_b2
private theorem mean18_107 : core data18 dataPacked18 107 = true :=
  numericU107 Numeric.ok_18_107_a4 Numeric.ok_18_107_a3 Numeric.ok_18_107_a2 Numeric.ok_18_107_b4 Numeric.ok_18_107_b3 Numeric.ok_18_107_b2
private theorem mean18_108 : core data18 dataPacked18 108 = true :=
  numericU108 Numeric.ok_18_108_a4 Numeric.ok_18_108_a3 Numeric.ok_18_108_a2 Numeric.ok_18_108_b4 Numeric.ok_18_108_b3 Numeric.ok_18_108_b2
private theorem mean18_109 : core data18 dataPacked18 109 = true :=
  numericU109 Numeric.ok_18_109_a4 Numeric.ok_18_109_a3 Numeric.ok_18_109_a2 Numeric.ok_18_109_b4 Numeric.ok_18_109_b3 Numeric.ok_18_109_b2
private theorem mean18_110 : core data18 dataPacked18 110 = true :=
  numericU110 Numeric.ok_18_110_a4 Numeric.ok_18_110_a3 Numeric.ok_18_110_a2 Numeric.ok_18_110_b4 Numeric.ok_18_110_b3 Numeric.ok_18_110_b2
private theorem mean18_111 : core data18 dataPacked18 111 = true :=
  numericU111 Numeric.ok_18_111_a4 Numeric.ok_18_111_a3 Numeric.ok_18_111_a2 Numeric.ok_18_111_b4 Numeric.ok_18_111_b3 Numeric.ok_18_111_b2

theorem spanE18V104 : Segment data18 dataPacked18 104 8 :=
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

private theorem mean18_112 : core data18 dataPacked18 112 = true :=
  numericU112 Numeric.ok_18_112_a4 Numeric.ok_18_112_a3 Numeric.ok_18_112_a2 Numeric.ok_18_112_b4 Numeric.ok_18_112_b3 Numeric.ok_18_112_b2
private theorem mean18_113 : core data18 dataPacked18 113 = true :=
  numericU113 Numeric.ok_18_113_a4 Numeric.ok_18_113_a3 Numeric.ok_18_113_a2 Numeric.ok_18_113_b4 Numeric.ok_18_113_b3 Numeric.ok_18_113_b2
private theorem mean18_114 : core data18 dataPacked18 114 = true :=
  numericU114 Numeric.ok_18_114_a4 Numeric.ok_18_114_a3 Numeric.ok_18_114_a2 Numeric.ok_18_114_b4 Numeric.ok_18_114_b3 Numeric.ok_18_114_b2
private theorem mean18_115 : core data18 dataPacked18 115 = true :=
  numericU115 Numeric.ok_18_115_a4 Numeric.ok_18_115_a3 Numeric.ok_18_115_a2 Numeric.ok_18_115_b4 Numeric.ok_18_115_b3 Numeric.ok_18_115_b2
private theorem mean18_116 : core data18 dataPacked18 116 = true :=
  numericU116 Numeric.ok_18_116_a4 Numeric.ok_18_116_a3 Numeric.ok_18_116_a2 Numeric.ok_18_116_b4 Numeric.ok_18_116_b3 Numeric.ok_18_116_b2
private theorem mean18_117 : core data18 dataPacked18 117 = true :=
  numericU117 Numeric.ok_18_117_a4 Numeric.ok_18_117_a3 Numeric.ok_18_117_a2 Numeric.ok_18_117_b4 Numeric.ok_18_117_b3 Numeric.ok_18_117_b2
private theorem mean18_118 : core data18 dataPacked18 118 = true :=
  numericU118 Numeric.ok_18_118_a4 Numeric.ok_18_118_a3 Numeric.ok_18_118_a2 Numeric.ok_18_118_b4 Numeric.ok_18_118_b3 Numeric.ok_18_118_b2
private theorem mean18_119 : core data18 dataPacked18 119 = true :=
  numericU119 Numeric.ok_18_119_a4 Numeric.ok_18_119_a3 Numeric.ok_18_119_a2 Numeric.ok_18_119_b4 Numeric.ok_18_119_b3 Numeric.ok_18_119_b2

theorem spanE18V112 : Segment data18 dataPacked18 112 8 :=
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

private theorem mean18_120 : core data18 dataPacked18 120 = true :=
  numericU120 Numeric.ok_18_120_a4 Numeric.ok_18_120_a3 Numeric.ok_18_120_a2 Numeric.ok_18_120_b4 Numeric.ok_18_120_b3 Numeric.ok_18_120_b2
private theorem mean18_121 : core data18 dataPacked18 121 = true :=
  numericU121 Numeric.ok_18_121_a4 Numeric.ok_18_121_a3 Numeric.ok_18_121_a2 Numeric.ok_18_121_b4 Numeric.ok_18_121_b3 Numeric.ok_18_121_b2
private theorem mean18_122 : core data18 dataPacked18 122 = true :=
  numericU122 Numeric.ok_18_122_a4 Numeric.ok_18_122_a3 Numeric.ok_18_122_a2 Numeric.ok_18_122_b4 Numeric.ok_18_122_b3 Numeric.ok_18_122_b2
private theorem mean18_123 : core data18 dataPacked18 123 = true :=
  numericU123 Numeric.ok_18_123_a4 Numeric.ok_18_123_a3 Numeric.ok_18_123_a2 Numeric.ok_18_123_b4 Numeric.ok_18_123_b3 Numeric.ok_18_123_b2
private theorem mean18_124 : core data18 dataPacked18 124 = true :=
  numericU124 Numeric.ok_18_124_a4 Numeric.ok_18_124_a3 Numeric.ok_18_124_a2 Numeric.ok_18_124_b4 Numeric.ok_18_124_b3 Numeric.ok_18_124_b2
private theorem mean18_125 : core data18 dataPacked18 125 = true :=
  numericU125 Numeric.ok_18_125_a4 Numeric.ok_18_125_a3 Numeric.ok_18_125_a2 Numeric.ok_18_125_b4 Numeric.ok_18_125_b3 Numeric.ok_18_125_b2
private theorem mean18_126 : core data18 dataPacked18 126 = true :=
  numericU126 Numeric.ok_18_126_a4 Numeric.ok_18_126_a3 Numeric.ok_18_126_a2 Numeric.ok_18_126_b4 Numeric.ok_18_126_b3 Numeric.ok_18_126_b2
private theorem mean18_127 : core data18 dataPacked18 127 = true :=
  numericU127 Numeric.ok_18_127_a4 Numeric.ok_18_127_a3 Numeric.ok_18_127_a2 Numeric.ok_18_127_b4 Numeric.ok_18_127_b3 Numeric.ok_18_127_b2

theorem spanE18V120 : Segment data18 dataPacked18 120 8 :=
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

private theorem mean18_128 : core data18 dataPacked18 128 = true :=
  numericU128 Numeric.ok_18_128_a4 Numeric.ok_18_128_a3 Numeric.ok_18_128_a2 Numeric.ok_18_128_b4 Numeric.ok_18_128_b3 Numeric.ok_18_128_b2
private theorem mean18_129 : core data18 dataPacked18 129 = true :=
  numericU129 Numeric.ok_18_129_a4 Numeric.ok_18_129_a3 Numeric.ok_18_129_a2 Numeric.ok_18_129_b4 Numeric.ok_18_129_b3 Numeric.ok_18_129_b2
private theorem mean18_130 : core data18 dataPacked18 130 = true :=
  numericU130 Numeric.ok_18_130_a4 Numeric.ok_18_130_a3 Numeric.ok_18_130_a2 Numeric.ok_18_130_b4 Numeric.ok_18_130_b3 Numeric.ok_18_130_b2
private theorem mean18_131 : core data18 dataPacked18 131 = true :=
  numericU131 Numeric.ok_18_131_a4 Numeric.ok_18_131_a3 Numeric.ok_18_131_a2 Numeric.ok_18_131_b4 Numeric.ok_18_131_b3 Numeric.ok_18_131_b2
private theorem mean18_132 : core data18 dataPacked18 132 = true :=
  numericU132 Numeric.ok_18_132_a4 Numeric.ok_18_132_a3 Numeric.ok_18_132_a2 Numeric.ok_18_132_b4 Numeric.ok_18_132_b3 Numeric.ok_18_132_b2
private theorem mean18_133 : core data18 dataPacked18 133 = true :=
  numericU133 Numeric.ok_18_133_a4 Numeric.ok_18_133_a3 Numeric.ok_18_133_a2 Numeric.ok_18_133_b4 Numeric.ok_18_133_b3 Numeric.ok_18_133_b2
private theorem mean18_134 : core data18 dataPacked18 134 = true :=
  numericU134 Numeric.ok_18_134_a4 Numeric.ok_18_134_a3 Numeric.ok_18_134_a2 Numeric.ok_18_134_b4 Numeric.ok_18_134_b3 Numeric.ok_18_134_b2
private theorem mean18_135 : core data18 dataPacked18 135 = true :=
  numericU135 Numeric.ok_18_135_a4 Numeric.ok_18_135_a3 Numeric.ok_18_135_a2 Numeric.ok_18_135_b4 Numeric.ok_18_135_b3 Numeric.ok_18_135_b2

theorem spanE18V128 : Segment data18 dataPacked18 128 8 :=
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

private theorem mean18_136 : core data18 dataPacked18 136 = true :=
  numericU136 Numeric.ok_18_136_a4 Numeric.ok_18_136_a3 Numeric.ok_18_136_a2 Numeric.ok_18_136_b4 Numeric.ok_18_136_b3 Numeric.ok_18_136_b2
private theorem mean18_137 : core data18 dataPacked18 137 = true :=
  numericU137 Numeric.ok_18_137_a4 Numeric.ok_18_137_a3 Numeric.ok_18_137_a2 Numeric.ok_18_137_b4 Numeric.ok_18_137_b3 Numeric.ok_18_137_b2
private theorem mean18_138 : core data18 dataPacked18 138 = true :=
  numericU138 Numeric.ok_18_138_a4 Numeric.ok_18_138_a3 Numeric.ok_18_138_a2 Numeric.ok_18_138_b4 Numeric.ok_18_138_b3 Numeric.ok_18_138_b2
private theorem mean18_139 : core data18 dataPacked18 139 = true :=
  numericU139 Numeric.ok_18_139_a4 Numeric.ok_18_139_a3 Numeric.ok_18_139_a2 Numeric.ok_18_139_b4 Numeric.ok_18_139_b3 Numeric.ok_18_139_b2
private theorem mean18_140 : core data18 dataPacked18 140 = true :=
  numericU140 Numeric.ok_18_140_a4 Numeric.ok_18_140_a3 Numeric.ok_18_140_a2 Numeric.ok_18_140_b4 Numeric.ok_18_140_b3 Numeric.ok_18_140_b2
private theorem mean18_141 : core data18 dataPacked18 141 = true :=
  numericU141 Numeric.ok_18_141_a4 Numeric.ok_18_141_a3 Numeric.ok_18_141_a2 Numeric.ok_18_141_b4 Numeric.ok_18_141_b3 Numeric.ok_18_141_b2
private theorem mean18_142 : core data18 dataPacked18 142 = true :=
  numericU142 Numeric.ok_18_142_a4 Numeric.ok_18_142_a3 Numeric.ok_18_142_a2 Numeric.ok_18_142_b4 Numeric.ok_18_142_b3 Numeric.ok_18_142_b2
private theorem mean18_143 : core data18 dataPacked18 143 = true :=
  numericU143 Numeric.ok_18_143_a4 Numeric.ok_18_143_a3 Numeric.ok_18_143_a2 Numeric.ok_18_143_b4 Numeric.ok_18_143_b3 Numeric.ok_18_143_b2

theorem spanE18V136 : Segment data18 dataPacked18 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean18_136)
  (single mean18_137))
  (join 138 1 1
  (single mean18_138)
  (single mean18_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean18_140)
  (single mean18_141))
  (join 142 1 1
  (single mean18_142)
  (single mean18_143))))

private theorem mean18_144 : core data18 dataPacked18 144 = true :=
  numericU144 Numeric.ok_18_144_a4 Numeric.ok_18_144_a3 Numeric.ok_18_144_a2 Numeric.ok_18_144_b4 Numeric.ok_18_144_b3 Numeric.ok_18_144_b2
private theorem mean18_145 : core data18 dataPacked18 145 = true :=
  numericU145 Numeric.ok_18_145_a4 Numeric.ok_18_145_a3 Numeric.ok_18_145_a2 Numeric.ok_18_145_b4 Numeric.ok_18_145_b3 Numeric.ok_18_145_b2
private theorem mean18_146 : core data18 dataPacked18 146 = true :=
  numericU146 Numeric.ok_18_146_a4 Numeric.ok_18_146_a3 Numeric.ok_18_146_a2 Numeric.ok_18_146_b4 Numeric.ok_18_146_b3 Numeric.ok_18_146_b2
private theorem mean18_147 : core data18 dataPacked18 147 = true :=
  numericU147 Numeric.ok_18_147_a4 Numeric.ok_18_147_a3 Numeric.ok_18_147_a2 Numeric.ok_18_147_b4 Numeric.ok_18_147_b3 Numeric.ok_18_147_b2
private theorem mean18_148 : core data18 dataPacked18 148 = true :=
  numericU148 Numeric.ok_18_148_a4 Numeric.ok_18_148_a3 Numeric.ok_18_148_a2 Numeric.ok_18_148_b4 Numeric.ok_18_148_b3 Numeric.ok_18_148_b2
private theorem mean18_149 : core data18 dataPacked18 149 = true :=
  numericU149 Numeric.ok_18_149_a4 Numeric.ok_18_149_a3 Numeric.ok_18_149_a2 Numeric.ok_18_149_b4 Numeric.ok_18_149_b3 Numeric.ok_18_149_b2
private theorem mean18_150 : core data18 dataPacked18 150 = true :=
  numericU150 Numeric.ok_18_150_a4 Numeric.ok_18_150_a3 Numeric.ok_18_150_a2 Numeric.ok_18_150_b4 Numeric.ok_18_150_b3 Numeric.ok_18_150_b2
private theorem mean18_151 : core data18 dataPacked18 151 = true :=
  numericU151 Numeric.ok_18_151_a4 Numeric.ok_18_151_a3 Numeric.ok_18_151_a2 Numeric.ok_18_151_b4 Numeric.ok_18_151_b3 Numeric.ok_18_151_b2

theorem spanE18V144 : Segment data18 dataPacked18 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean18_144)
  (single mean18_145))
  (join 146 1 1
  (single mean18_146)
  (single mean18_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean18_148)
  (single mean18_149))
  (join 150 1 1
  (single mean18_150)
  (single mean18_151))))

private theorem mean18_152 : core data18 dataPacked18 152 = true :=
  numericU152 Numeric.ok_18_152_a4 Numeric.ok_18_152_a3 Numeric.ok_18_152_a2 Numeric.ok_18_152_b4 Numeric.ok_18_152_b3 Numeric.ok_18_152_b2
private theorem mean18_153 : core data18 dataPacked18 153 = true :=
  numericU153 Numeric.ok_18_153_a4 Numeric.ok_18_153_a3 Numeric.ok_18_153_a2 Numeric.ok_18_153_b4 Numeric.ok_18_153_b3 Numeric.ok_18_153_b2
private theorem mean18_154 : core data18 dataPacked18 154 = true :=
  numericU154 Numeric.ok_18_154_a4 Numeric.ok_18_154_a3 Numeric.ok_18_154_a2 Numeric.ok_18_154_b4 Numeric.ok_18_154_b3 Numeric.ok_18_154_b2
private theorem mean18_155 : core data18 dataPacked18 155 = true :=
  numericU155 Numeric.ok_18_155_a4 Numeric.ok_18_155_a3 Numeric.ok_18_155_a2 Numeric.ok_18_155_b4 Numeric.ok_18_155_b3 Numeric.ok_18_155_b2
private theorem mean18_156 : core data18 dataPacked18 156 = true :=
  numericU156 Numeric.ok_18_156_a4 Numeric.ok_18_156_a3 Numeric.ok_18_156_a2 Numeric.ok_18_156_b4 Numeric.ok_18_156_b3 Numeric.ok_18_156_b2
private theorem mean18_157 : core data18 dataPacked18 157 = true :=
  numericU157 Numeric.ok_18_157_a4 Numeric.ok_18_157_a3 Numeric.ok_18_157_a2 Numeric.ok_18_157_b4 Numeric.ok_18_157_b3 Numeric.ok_18_157_b2
private theorem mean18_158 : core data18 dataPacked18 158 = true :=
  numericU158 Numeric.ok_18_158_a4 Numeric.ok_18_158_a3 Numeric.ok_18_158_a2 Numeric.ok_18_158_b4 Numeric.ok_18_158_b3 Numeric.ok_18_158_b2
private theorem mean18_159 : core data18 dataPacked18 159 = true :=
  numericU159 Numeric.ok_18_159_a4 Numeric.ok_18_159_a3 Numeric.ok_18_159_a2 Numeric.ok_18_159_b4 Numeric.ok_18_159_b3 Numeric.ok_18_159_b2

theorem spanE18V152 : Segment data18 dataPacked18 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean18_152)
  (single mean18_153))
  (join 154 1 1
  (single mean18_154)
  (single mean18_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean18_156)
  (single mean18_157))
  (join 158 1 1
  (single mean18_158)
  (single mean18_159))))

private theorem mean18_160 : core data18 dataPacked18 160 = true :=
  numericU160 Numeric.ok_18_160_a4 Numeric.ok_18_160_a3 Numeric.ok_18_160_a2 Numeric.ok_18_160_b4 Numeric.ok_18_160_b3 Numeric.ok_18_160_b2
private theorem mean18_161 : core data18 dataPacked18 161 = true :=
  numericU161 Numeric.ok_18_161_a4 Numeric.ok_18_161_a3 Numeric.ok_18_161_a2 Numeric.ok_18_161_b4 Numeric.ok_18_161_b3 Numeric.ok_18_161_b2
private theorem mean18_162 : core data18 dataPacked18 162 = true :=
  numericU162 Numeric.ok_18_162_a4 Numeric.ok_18_162_a3 Numeric.ok_18_162_a2 Numeric.ok_18_162_b4 Numeric.ok_18_162_b3 Numeric.ok_18_162_b2
private theorem mean18_163 : core data18 dataPacked18 163 = true :=
  numericU163 Numeric.ok_18_163_a4 Numeric.ok_18_163_a3 Numeric.ok_18_163_a2 Numeric.ok_18_163_b4 Numeric.ok_18_163_b3 Numeric.ok_18_163_b2
private theorem mean18_164 : core data18 dataPacked18 164 = true :=
  numericU164 Numeric.ok_18_164_a4 Numeric.ok_18_164_a3 Numeric.ok_18_164_a2 Numeric.ok_18_164_b4 Numeric.ok_18_164_b3 Numeric.ok_18_164_b2
private theorem mean18_165 : core data18 dataPacked18 165 = true :=
  numericU165 Numeric.ok_18_165_a4 Numeric.ok_18_165_a3 Numeric.ok_18_165_a2 Numeric.ok_18_165_b4 Numeric.ok_18_165_b3 Numeric.ok_18_165_b2
private theorem mean18_166 : core data18 dataPacked18 166 = true :=
  numericU166 Numeric.ok_18_166_a4 Numeric.ok_18_166_a3 Numeric.ok_18_166_a2 Numeric.ok_18_166_b4 Numeric.ok_18_166_b3 Numeric.ok_18_166_b2
private theorem mean18_167 : core data18 dataPacked18 167 = true :=
  numericU167 Numeric.ok_18_167_a4 Numeric.ok_18_167_a3 Numeric.ok_18_167_a2 Numeric.ok_18_167_b4 Numeric.ok_18_167_b3 Numeric.ok_18_167_b2

theorem spanE18V160 : Segment data18 dataPacked18 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean18_160)
  (single mean18_161))
  (join 162 1 1
  (single mean18_162)
  (single mean18_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean18_164)
  (single mean18_165))
  (join 166 1 1
  (single mean18_166)
  (single mean18_167))))

private theorem mean18_168 : core data18 dataPacked18 168 = true :=
  numericU168 Numeric.ok_18_168_a4 Numeric.ok_18_168_a3 Numeric.ok_18_168_a2 Numeric.ok_18_168_b4 Numeric.ok_18_168_b3 Numeric.ok_18_168_b2
private theorem mean18_169 : core data18 dataPacked18 169 = true :=
  numericU169 Numeric.ok_18_169_a4 Numeric.ok_18_169_a3 Numeric.ok_18_169_a2 Numeric.ok_18_169_b4 Numeric.ok_18_169_b3 Numeric.ok_18_169_b2
private theorem mean18_170 : core data18 dataPacked18 170 = true :=
  numericU170 Numeric.ok_18_170_a4 Numeric.ok_18_170_a3 Numeric.ok_18_170_a2 Numeric.ok_18_170_b4 Numeric.ok_18_170_b3 Numeric.ok_18_170_b2
private theorem mean18_171 : core data18 dataPacked18 171 = true :=
  numericU171 Numeric.ok_18_171_a4 Numeric.ok_18_171_a3 Numeric.ok_18_171_a2 Numeric.ok_18_171_b4 Numeric.ok_18_171_b3 Numeric.ok_18_171_b2
private theorem mean18_172 : core data18 dataPacked18 172 = true :=
  numericU172 Numeric.ok_18_172_a4 Numeric.ok_18_172_a3 Numeric.ok_18_172_a2 Numeric.ok_18_172_b4 Numeric.ok_18_172_b3 Numeric.ok_18_172_b2
private theorem mean18_173 : core data18 dataPacked18 173 = true :=
  numericU173 Numeric.ok_18_173_a4 Numeric.ok_18_173_a3 Numeric.ok_18_173_a2 Numeric.ok_18_173_b4 Numeric.ok_18_173_b3 Numeric.ok_18_173_b2
private theorem mean18_174 : core data18 dataPacked18 174 = true :=
  numericU174 Numeric.ok_18_174_a4 Numeric.ok_18_174_a3 Numeric.ok_18_174_a2 Numeric.ok_18_174_b4 Numeric.ok_18_174_b3 Numeric.ok_18_174_b2
private theorem mean18_175 : core data18 dataPacked18 175 = true :=
  numericU175 Numeric.ok_18_175_a4 Numeric.ok_18_175_a3 Numeric.ok_18_175_a2 Numeric.ok_18_175_b4 Numeric.ok_18_175_b3 Numeric.ok_18_175_b2

theorem spanE18V168 : Segment data18 dataPacked18 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean18_168)
  (single mean18_169))
  (join 170 1 1
  (single mean18_170)
  (single mean18_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean18_172)
  (single mean18_173))
  (join 174 1 1
  (single mean18_174)
  (single mean18_175))))

private theorem mean18_176 : core data18 dataPacked18 176 = true :=
  numericU176 Numeric.ok_18_176_a4 Numeric.ok_18_176_a3 Numeric.ok_18_176_a2 Numeric.ok_18_176_b4 Numeric.ok_18_176_b3 Numeric.ok_18_176_b2
private theorem mean18_177 : core data18 dataPacked18 177 = true :=
  numericU177 Numeric.ok_18_177_a4 Numeric.ok_18_177_a3 Numeric.ok_18_177_a2 Numeric.ok_18_177_b4 Numeric.ok_18_177_b3 Numeric.ok_18_177_b2
private theorem mean18_178 : core data18 dataPacked18 178 = true :=
  numericU178 Numeric.ok_18_178_a4 Numeric.ok_18_178_a3 Numeric.ok_18_178_a2 Numeric.ok_18_178_b4 Numeric.ok_18_178_b3 Numeric.ok_18_178_b2
private theorem mean18_179 : core data18 dataPacked18 179 = true :=
  numericU179 Numeric.ok_18_179_a4 Numeric.ok_18_179_a3 Numeric.ok_18_179_a2 Numeric.ok_18_179_b4 Numeric.ok_18_179_b3 Numeric.ok_18_179_b2
private theorem mean18_180 : core data18 dataPacked18 180 = true :=
  numericU180 Numeric.ok_18_180_a4 Numeric.ok_18_180_a3 Numeric.ok_18_180_a2 Numeric.ok_18_180_b4 Numeric.ok_18_180_b3 Numeric.ok_18_180_b2
private theorem mean18_181 : core data18 dataPacked18 181 = true :=
  numericU181 Numeric.ok_18_181_a4 Numeric.ok_18_181_a3 Numeric.ok_18_181_a2 Numeric.ok_18_181_b4 Numeric.ok_18_181_b3 Numeric.ok_18_181_b2
private theorem mean18_182 : core data18 dataPacked18 182 = true :=
  numericU182 Numeric.ok_18_182_a4 Numeric.ok_18_182_a3 Numeric.ok_18_182_a2 Numeric.ok_18_182_b4 Numeric.ok_18_182_b3 Numeric.ok_18_182_b2
private theorem mean18_183 : core data18 dataPacked18 183 = true :=
  numericU183 Numeric.ok_18_183_a4 Numeric.ok_18_183_a3 Numeric.ok_18_183_a2 Numeric.ok_18_183_b4 Numeric.ok_18_183_b3 Numeric.ok_18_183_b2

theorem spanE18V176 : Segment data18 dataPacked18 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean18_176)
  (single mean18_177))
  (join 178 1 1
  (single mean18_178)
  (single mean18_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean18_180)
  (single mean18_181))
  (join 182 1 1
  (single mean18_182)
  (single mean18_183))))

private theorem mean18_184 : core data18 dataPacked18 184 = true :=
  numericU184 Numeric.ok_18_184_a4 Numeric.ok_18_184_a3 Numeric.ok_18_184_a2 Numeric.ok_18_184_b4 Numeric.ok_18_184_b3 Numeric.ok_18_184_b2
private theorem mean18_185 : core data18 dataPacked18 185 = true :=
  numericU185 Numeric.ok_18_185_a4 Numeric.ok_18_185_a3 Numeric.ok_18_185_a2 Numeric.ok_18_185_b4 Numeric.ok_18_185_b3 Numeric.ok_18_185_b2
private theorem mean18_186 : core data18 dataPacked18 186 = true :=
  numericU186 Numeric.ok_18_186_a4 Numeric.ok_18_186_a3 Numeric.ok_18_186_a2 Numeric.ok_18_186_b4 Numeric.ok_18_186_b3 Numeric.ok_18_186_b2
private theorem mean18_187 : core data18 dataPacked18 187 = true :=
  numericU187 Numeric.ok_18_187_a4 Numeric.ok_18_187_a3 Numeric.ok_18_187_a2 Numeric.ok_18_187_b4 Numeric.ok_18_187_b3 Numeric.ok_18_187_b2
private theorem mean18_188 : core data18 dataPacked18 188 = true :=
  numericU188 Numeric.ok_18_188_a4 Numeric.ok_18_188_a3 Numeric.ok_18_188_a2 Numeric.ok_18_188_b4 Numeric.ok_18_188_b3 Numeric.ok_18_188_b2
private theorem mean18_189 : core data18 dataPacked18 189 = true :=
  numericU189 Numeric.ok_18_189_a4 Numeric.ok_18_189_a3 Numeric.ok_18_189_a2 Numeric.ok_18_189_b4 Numeric.ok_18_189_b3 Numeric.ok_18_189_b2
private theorem mean18_190 : core data18 dataPacked18 190 = true :=
  numericU190 Numeric.ok_18_190_a4 Numeric.ok_18_190_a3 Numeric.ok_18_190_a2 Numeric.ok_18_190_b4 Numeric.ok_18_190_b3 Numeric.ok_18_190_b2
private theorem mean18_191 : core data18 dataPacked18 191 = true :=
  numericU191 Numeric.ok_18_191_a4 Numeric.ok_18_191_a3 Numeric.ok_18_191_a2 Numeric.ok_18_191_b4 Numeric.ok_18_191_b3 Numeric.ok_18_191_b2

theorem spanE18V184 : Segment data18 dataPacked18 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean18_184)
  (single mean18_185))
  (join 186 1 1
  (single mean18_186)
  (single mean18_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean18_188)
  (single mean18_189))
  (join 190 1 1
  (single mean18_190)
  (single mean18_191))))

private theorem mean18_192 : core data18 dataPacked18 192 = true :=
  numericU192 Numeric.ok_18_192_a4 Numeric.ok_18_192_a3 Numeric.ok_18_192_a2 Numeric.ok_18_192_b4 Numeric.ok_18_192_b3 Numeric.ok_18_192_b2
private theorem mean18_193 : core data18 dataPacked18 193 = true :=
  numericU193 Numeric.ok_18_193_a4 Numeric.ok_18_193_a3 Numeric.ok_18_193_a2 Numeric.ok_18_193_b4 Numeric.ok_18_193_b3 Numeric.ok_18_193_b2
private theorem mean18_194 : core data18 dataPacked18 194 = true :=
  numericU194 Numeric.ok_18_194_a4 Numeric.ok_18_194_a3 Numeric.ok_18_194_a2 Numeric.ok_18_194_b4 Numeric.ok_18_194_b3 Numeric.ok_18_194_b2
private theorem mean18_195 : core data18 dataPacked18 195 = true :=
  numericU195 Numeric.ok_18_195_a4 Numeric.ok_18_195_a3 Numeric.ok_18_195_a2 Numeric.ok_18_195_b4 Numeric.ok_18_195_b3 Numeric.ok_18_195_b2
private theorem mean18_196 : core data18 dataPacked18 196 = true :=
  numericU196 Numeric.ok_18_196_a4 Numeric.ok_18_196_a3 Numeric.ok_18_196_a2 Numeric.ok_18_196_b4 Numeric.ok_18_196_b3 Numeric.ok_18_196_b2
private theorem mean18_197 : core data18 dataPacked18 197 = true :=
  numericU197 Numeric.ok_18_197_a4 Numeric.ok_18_197_a3 Numeric.ok_18_197_a2 Numeric.ok_18_197_b4 Numeric.ok_18_197_b3 Numeric.ok_18_197_b2
private theorem mean18_198 : core data18 dataPacked18 198 = true :=
  numericU198 Numeric.ok_18_198_a4 Numeric.ok_18_198_a3 Numeric.ok_18_198_a2 Numeric.ok_18_198_b4 Numeric.ok_18_198_b3 Numeric.ok_18_198_b2
private theorem mean18_199 : core data18 dataPacked18 199 = true :=
  numericU199 Numeric.ok_18_199_a4 Numeric.ok_18_199_a3 Numeric.ok_18_199_a2 Numeric.ok_18_199_b4 Numeric.ok_18_199_b3 Numeric.ok_18_199_b2

theorem spanE18V192 : Segment data18 dataPacked18 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean18_192)
  (single mean18_193))
  (join 194 1 1
  (single mean18_194)
  (single mean18_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean18_196)
  (single mean18_197))
  (join 198 1 1
  (single mean18_198)
  (single mean18_199))))


end Reservations.Exterior.CertKernel.Ultra
