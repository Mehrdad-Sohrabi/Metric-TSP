import Reservations.MixVerify20
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M20V000
import Reservations.NumericMix.M20V008
import Reservations.NumericMix.M20V016
import Reservations.NumericMix.M20V024
import Reservations.NumericMix.M20V032
import Reservations.NumericMix.M20V040
import Reservations.NumericMix.M20V048
import Reservations.NumericMix.M20V056
import Reservations.NumericMix.M20V136

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean20_000 : tested data20 dataPacked20 false 0 = true :=
  numericM000 Numeric.ok_20_000_a4 Numeric.ok_20_000_a3 Numeric.ok_20_000_a2 Numeric.ok_20_000_a1
private theorem mean20_001 : tested data20 dataPacked20 false 1 = true :=
  numericM001 Numeric.ok_20_001_a4 Numeric.ok_20_001_a3 Numeric.ok_20_001_a2 Numeric.ok_20_001_a1
private theorem mean20_002 : tested data20 dataPacked20 false 2 = true :=
  numericM002 Numeric.ok_20_002_a4 Numeric.ok_20_002_a3 Numeric.ok_20_002_a2 Numeric.ok_20_002_a1
private theorem mean20_003 : tested data20 dataPacked20 false 3 = true :=
  numericM003 Numeric.ok_20_003_a4 Numeric.ok_20_003_a3 Numeric.ok_20_003_a2 Numeric.ok_20_003_a1
private theorem mean20_004 : tested data20 dataPacked20 false 4 = true :=
  numericM004 Numeric.ok_20_004_a4 Numeric.ok_20_004_a3 Numeric.ok_20_004_a2 Numeric.ok_20_004_a1
private theorem mean20_005 : tested data20 dataPacked20 false 5 = true :=
  numericM005 Numeric.ok_20_005_a4 Numeric.ok_20_005_a3 Numeric.ok_20_005_a2 Numeric.ok_20_005_a1
private theorem mean20_006 : tested data20 dataPacked20 false 6 = true :=
  numericM006 Numeric.ok_20_006_a4 Numeric.ok_20_006_a3 Numeric.ok_20_006_a2 Numeric.ok_20_006_a1
private theorem mean20_007 : tested data20 dataPacked20 false 7 = true :=
  numericM007 Numeric.ok_20_007_a4 Numeric.ok_20_007_a3 Numeric.ok_20_007_a2 Numeric.ok_20_007_a1

theorem spanM20V000 : Segment data20 dataPacked20 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean20_000)
  (single mean20_001))
  (join 2 1 1
  (single mean20_002)
  (single mean20_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean20_004)
  (single mean20_005))
  (join 6 1 1
  (single mean20_006)
  (single mean20_007))))

private theorem mean20_008 : tested data20 dataPacked20 false 8 = true :=
  numericM008 Numeric.ok_20_008_a4 Numeric.ok_20_008_a3 Numeric.ok_20_008_a2 Numeric.ok_20_008_a1
private theorem mean20_009 : tested data20 dataPacked20 false 9 = true :=
  numericM009 Numeric.ok_20_009_a4 Numeric.ok_20_009_a3 Numeric.ok_20_009_a2 Numeric.ok_20_009_a1
private theorem mean20_010 : tested data20 dataPacked20 false 10 = true :=
  numericM010 Numeric.ok_20_010_a4 Numeric.ok_20_010_a3 Numeric.ok_20_010_a2 Numeric.ok_20_010_a1
private theorem mean20_011 : tested data20 dataPacked20 false 11 = true :=
  numericM011 Numeric.ok_20_011_a4 Numeric.ok_20_011_a3 Numeric.ok_20_011_a2 Numeric.ok_20_011_a1
private theorem mean20_012 : tested data20 dataPacked20 false 12 = true :=
  numericM012 Numeric.ok_20_012_a4 Numeric.ok_20_012_a3 Numeric.ok_20_012_a2 Numeric.ok_20_012_a1
private theorem mean20_013 : tested data20 dataPacked20 false 13 = true :=
  numericM013 Numeric.ok_20_013_a4 Numeric.ok_20_013_a3 Numeric.ok_20_013_a2 Numeric.ok_20_013_a1
private theorem mean20_014 : tested data20 dataPacked20 false 14 = true :=
  numericM014 Numeric.ok_20_014_a4 Numeric.ok_20_014_a3 Numeric.ok_20_014_a2 Numeric.ok_20_014_a1
private theorem mean20_015 : tested data20 dataPacked20 false 15 = true :=
  numericM015 Numeric.ok_20_015_a4 Numeric.ok_20_015_a3 Numeric.ok_20_015_a2 Numeric.ok_20_015_a1

theorem spanM20V008 : Segment data20 dataPacked20 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean20_008)
  (single mean20_009))
  (join 10 1 1
  (single mean20_010)
  (single mean20_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean20_012)
  (single mean20_013))
  (join 14 1 1
  (single mean20_014)
  (single mean20_015))))

private theorem mean20_016 : tested data20 dataPacked20 false 16 = true :=
  numericM016 Numeric.ok_20_016_a4 Numeric.ok_20_016_a3 Numeric.ok_20_016_a2 Numeric.ok_20_016_a1
private theorem mean20_017 : tested data20 dataPacked20 false 17 = true :=
  numericM017 Numeric.ok_20_017_a4 Numeric.ok_20_017_a3 Numeric.ok_20_017_a2 Numeric.ok_20_017_a1
private theorem mean20_018 : tested data20 dataPacked20 false 18 = true :=
  numericM018 Numeric.ok_20_018_a4 Numeric.ok_20_018_a3 Numeric.ok_20_018_a2 Numeric.ok_20_018_a1
private theorem mean20_019 : tested data20 dataPacked20 false 19 = true :=
  numericM019 Numeric.ok_20_019_a4 Numeric.ok_20_019_a3 Numeric.ok_20_019_a2 Numeric.ok_20_019_a1
private theorem mean20_020 : tested data20 dataPacked20 false 20 = true :=
  numericM020 Numeric.ok_20_020_a4 Numeric.ok_20_020_a3 Numeric.ok_20_020_a2 Numeric.ok_20_020_a1
private theorem mean20_021 : tested data20 dataPacked20 false 21 = true :=
  numericM021 Numeric.ok_20_021_a4 Numeric.ok_20_021_a3 Numeric.ok_20_021_a2 Numeric.ok_20_021_a1
private theorem mean20_022 : tested data20 dataPacked20 false 22 = true :=
  numericM022 Numeric.ok_20_022_a4 Numeric.ok_20_022_a3 Numeric.ok_20_022_a2 Numeric.ok_20_022_a1
private theorem mean20_023 : tested data20 dataPacked20 false 23 = true :=
  numericM023 Numeric.ok_20_023_a4 Numeric.ok_20_023_a3 Numeric.ok_20_023_a2 Numeric.ok_20_023_a1

theorem spanM20V016 : Segment data20 dataPacked20 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean20_016)
  (single mean20_017))
  (join 18 1 1
  (single mean20_018)
  (single mean20_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean20_020)
  (single mean20_021))
  (join 22 1 1
  (single mean20_022)
  (single mean20_023))))

private theorem mean20_024 : tested data20 dataPacked20 false 24 = true :=
  numericM024 Numeric.ok_20_024_a4 Numeric.ok_20_024_a3 Numeric.ok_20_024_a2 Numeric.ok_20_024_a1
private theorem mean20_025 : tested data20 dataPacked20 false 25 = true :=
  numericM025 Numeric.ok_20_025_a4 Numeric.ok_20_025_a3 Numeric.ok_20_025_a2 Numeric.ok_20_025_a1
private theorem mean20_026 : tested data20 dataPacked20 false 26 = true :=
  numericM026 Numeric.ok_20_026_a4 Numeric.ok_20_026_a3 Numeric.ok_20_026_a2 Numeric.ok_20_026_a1
private theorem mean20_027 : tested data20 dataPacked20 false 27 = true :=
  numericM027 Numeric.ok_20_027_a4 Numeric.ok_20_027_a3 Numeric.ok_20_027_a2 Numeric.ok_20_027_a1
private theorem mean20_028 : tested data20 dataPacked20 false 28 = true :=
  numericM028 Numeric.ok_20_028_a4 Numeric.ok_20_028_a3 Numeric.ok_20_028_a2 Numeric.ok_20_028_a1
private theorem mean20_029 : tested data20 dataPacked20 false 29 = true :=
  numericM029 Numeric.ok_20_029_a4 Numeric.ok_20_029_a3 Numeric.ok_20_029_a2 Numeric.ok_20_029_a1
private theorem mean20_030 : tested data20 dataPacked20 false 30 = true :=
  numericM030 Numeric.ok_20_030_a4 Numeric.ok_20_030_a3 Numeric.ok_20_030_a2 Numeric.ok_20_030_a1
private theorem mean20_031 : tested data20 dataPacked20 false 31 = true :=
  numericM031 Numeric.ok_20_031_a4 Numeric.ok_20_031_a3 Numeric.ok_20_031_a2 Numeric.ok_20_031_a1

theorem spanM20V024 : Segment data20 dataPacked20 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean20_024)
  (single mean20_025))
  (join 26 1 1
  (single mean20_026)
  (single mean20_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean20_028)
  (single mean20_029))
  (join 30 1 1
  (single mean20_030)
  (single mean20_031))))

private theorem mean20_032 : tested data20 dataPacked20 false 32 = true :=
  numericM032 Numeric.ok_20_032_a4 Numeric.ok_20_032_a3 Numeric.ok_20_032_a2 Numeric.ok_20_032_a1
private theorem mean20_033 : tested data20 dataPacked20 false 33 = true :=
  numericM033 Numeric.ok_20_033_a4 Numeric.ok_20_033_a3 Numeric.ok_20_033_a2 Numeric.ok_20_033_a1
private theorem mean20_034 : tested data20 dataPacked20 false 34 = true :=
  numericM034 Numeric.ok_20_034_a4 Numeric.ok_20_034_a3 Numeric.ok_20_034_a2 Numeric.ok_20_034_a1
private theorem mean20_035 : tested data20 dataPacked20 false 35 = true :=
  numericM035 Numeric.ok_20_035_a4 Numeric.ok_20_035_a3 Numeric.ok_20_035_a2 Numeric.ok_20_035_a1
private theorem mean20_036 : tested data20 dataPacked20 false 36 = true :=
  numericM036 Numeric.ok_20_036_a4 Numeric.ok_20_036_a3 Numeric.ok_20_036_a2 Numeric.ok_20_036_a1
private theorem mean20_037 : tested data20 dataPacked20 false 37 = true :=
  numericM037 Numeric.ok_20_037_a4 Numeric.ok_20_037_a3 Numeric.ok_20_037_a2 Numeric.ok_20_037_a1
private theorem mean20_038 : tested data20 dataPacked20 false 38 = true :=
  numericM038 Numeric.ok_20_038_a4 Numeric.ok_20_038_a3 Numeric.ok_20_038_a2 Numeric.ok_20_038_a1
private theorem mean20_039 : tested data20 dataPacked20 false 39 = true :=
  numericM039 Numeric.ok_20_039_a4 Numeric.ok_20_039_a3 Numeric.ok_20_039_a2 Numeric.ok_20_039_a1

theorem spanM20V032 : Segment data20 dataPacked20 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean20_032)
  (single mean20_033))
  (join 34 1 1
  (single mean20_034)
  (single mean20_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean20_036)
  (single mean20_037))
  (join 38 1 1
  (single mean20_038)
  (single mean20_039))))

private theorem mean20_040 : tested data20 dataPacked20 false 40 = true :=
  numericM040 Numeric.ok_20_040_a4 Numeric.ok_20_040_a3 Numeric.ok_20_040_a2 Numeric.ok_20_040_a1
private theorem mean20_041 : tested data20 dataPacked20 false 41 = true :=
  numericM041 Numeric.ok_20_041_a4 Numeric.ok_20_041_a3 Numeric.ok_20_041_a2 Numeric.ok_20_041_a1
private theorem mean20_042 : tested data20 dataPacked20 false 42 = true :=
  numericM042 Numeric.ok_20_042_a4 Numeric.ok_20_042_a3 Numeric.ok_20_042_a2 Numeric.ok_20_042_a1
private theorem mean20_043 : tested data20 dataPacked20 false 43 = true :=
  numericM043 Numeric.ok_20_043_a4 Numeric.ok_20_043_a3 Numeric.ok_20_043_a2 Numeric.ok_20_043_a1
private theorem mean20_044 : tested data20 dataPacked20 false 44 = true :=
  numericM044 Numeric.ok_20_044_a4 Numeric.ok_20_044_a3 Numeric.ok_20_044_a2 Numeric.ok_20_044_a1
private theorem mean20_045 : tested data20 dataPacked20 false 45 = true :=
  numericM045 Numeric.ok_20_045_a4 Numeric.ok_20_045_a3 Numeric.ok_20_045_a2 Numeric.ok_20_045_a1
private theorem mean20_046 : tested data20 dataPacked20 false 46 = true :=
  numericM046 Numeric.ok_20_046_a4 Numeric.ok_20_046_a3 Numeric.ok_20_046_a2 Numeric.ok_20_046_a1
private theorem mean20_047 : tested data20 dataPacked20 false 47 = true :=
  numericM047 Numeric.ok_20_047_a4 Numeric.ok_20_047_a3 Numeric.ok_20_047_a2 Numeric.ok_20_047_a1

theorem spanM20V040 : Segment data20 dataPacked20 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean20_040)
  (single mean20_041))
  (join 42 1 1
  (single mean20_042)
  (single mean20_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean20_044)
  (single mean20_045))
  (join 46 1 1
  (single mean20_046)
  (single mean20_047))))

private theorem mean20_048 : tested data20 dataPacked20 false 48 = true :=
  numericM048 Numeric.ok_20_048_a4 Numeric.ok_20_048_a3 Numeric.ok_20_048_a2 Numeric.ok_20_048_a1
private theorem mean20_049 : tested data20 dataPacked20 false 49 = true :=
  numericM049 Numeric.ok_20_049_a4 Numeric.ok_20_049_a3 Numeric.ok_20_049_a2 Numeric.ok_20_049_a1
private theorem mean20_050 : tested data20 dataPacked20 false 50 = true :=
  numericM050 Numeric.ok_20_050_a4 Numeric.ok_20_050_a3 Numeric.ok_20_050_a2 Numeric.ok_20_050_a1
private theorem mean20_051 : tested data20 dataPacked20 false 51 = true :=
  numericM051 Numeric.ok_20_051_a4 Numeric.ok_20_051_a3 Numeric.ok_20_051_a2 Numeric.ok_20_051_a1
private theorem mean20_052 : tested data20 dataPacked20 false 52 = true :=
  numericM052 Numeric.ok_20_052_a4 Numeric.ok_20_052_a3 Numeric.ok_20_052_a2 Numeric.ok_20_052_a1
private theorem mean20_053 : tested data20 dataPacked20 false 53 = true :=
  numericM053 Numeric.ok_20_053_a4 Numeric.ok_20_053_a3 Numeric.ok_20_053_a2 Numeric.ok_20_053_a1
private theorem mean20_054 : tested data20 dataPacked20 false 54 = true :=
  numericM054 Numeric.ok_20_054_a4 Numeric.ok_20_054_a3 Numeric.ok_20_054_a2 Numeric.ok_20_054_a1
private theorem mean20_055 : tested data20 dataPacked20 false 55 = true :=
  numericM055 Numeric.ok_20_055_a4 Numeric.ok_20_055_a3 Numeric.ok_20_055_a2 Numeric.ok_20_055_a1

theorem spanM20V048 : Segment data20 dataPacked20 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean20_048)
  (single mean20_049))
  (join 50 1 1
  (single mean20_050)
  (single mean20_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean20_052)
  (single mean20_053))
  (join 54 1 1
  (single mean20_054)
  (single mean20_055))))

private theorem mean20_056 : tested data20 dataPacked20 false 56 = true :=
  numericM056 Numeric.ok_20_056_a4 Numeric.ok_20_056_a3 Numeric.ok_20_056_a2 Numeric.ok_20_056_a1
private theorem mean20_057 : tested data20 dataPacked20 false 57 = true :=
  numericM057 Numeric.ok_20_057_a4 Numeric.ok_20_057_a3 Numeric.ok_20_057_a2 Numeric.ok_20_057_a1
private theorem mean20_058 : tested data20 dataPacked20 false 58 = true :=
  numericM058 Numeric.ok_20_058_a4 Numeric.ok_20_058_a3 Numeric.ok_20_058_a2 Numeric.ok_20_058_a1
private theorem mean20_059 : tested data20 dataPacked20 false 59 = true :=
  numericM059 Numeric.ok_20_059_a4 Numeric.ok_20_059_a3 Numeric.ok_20_059_a2 Numeric.ok_20_059_a1
private theorem mean20_060 : tested data20 dataPacked20 false 60 = true :=
  numericM060 Numeric.ok_20_060_a4 Numeric.ok_20_060_a3 Numeric.ok_20_060_a2 Numeric.ok_20_060_a1
private theorem mean20_061 : tested data20 dataPacked20 false 61 = true :=
  numericM061 Numeric.ok_20_061_a4 Numeric.ok_20_061_a3 Numeric.ok_20_061_a2 Numeric.ok_20_061_a1
private theorem mean20_062 : tested data20 dataPacked20 false 62 = true :=
  numericM062 Numeric.ok_20_062_a4 Numeric.ok_20_062_a3 Numeric.ok_20_062_a2 Numeric.ok_20_062_a1
private theorem mean20_063 : tested data20 dataPacked20 false 63 = true :=
  numericM063 Numeric.ok_20_063_a4 Numeric.ok_20_063_a3 Numeric.ok_20_063_a2 Numeric.ok_20_063_a1

theorem spanM20V056 : Segment data20 dataPacked20 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean20_056)
  (single mean20_057))
  (join 58 1 1
  (single mean20_058)
  (single mean20_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean20_060)
  (single mean20_061))
  (join 62 1 1
  (single mean20_062)
  (single mean20_063))))

private theorem mean20_136 : tested data20 dataPacked20 false 136 = true :=
  numericM136 Numeric.ok_20_136_a4 Numeric.ok_20_136_a3 Numeric.ok_20_136_a2 Numeric.ok_20_136_b4 Numeric.ok_20_136_b3 Numeric.ok_20_136_b2
private theorem mean20_137 : tested data20 dataPacked20 false 137 = true :=
  numericM137 Numeric.ok_20_137_a4 Numeric.ok_20_137_a3 Numeric.ok_20_137_a2 Numeric.ok_20_137_b4 Numeric.ok_20_137_b3 Numeric.ok_20_137_b2
private theorem mean20_138 : tested data20 dataPacked20 false 138 = true :=
  numericM138 Numeric.ok_20_138_a4 Numeric.ok_20_138_a3 Numeric.ok_20_138_a2 Numeric.ok_20_138_b4 Numeric.ok_20_138_b3 Numeric.ok_20_138_b2
private theorem mean20_139 : tested data20 dataPacked20 false 139 = true :=
  numericM139 Numeric.ok_20_139_a4 Numeric.ok_20_139_a3 Numeric.ok_20_139_a2 Numeric.ok_20_139_b4 Numeric.ok_20_139_b3 Numeric.ok_20_139_b2
private theorem mean20_140 : tested data20 dataPacked20 false 140 = true :=
  numericM140 Numeric.ok_20_140_a4 Numeric.ok_20_140_a3 Numeric.ok_20_140_a2 Numeric.ok_20_140_b4 Numeric.ok_20_140_b3 Numeric.ok_20_140_b2

theorem spanM20V136 : Segment data20 dataPacked20 136 5 :=
  (join 136 2 3
  (join 136 1 1
  (single mean20_136)
  (single mean20_137))
  (join 138 1 2
  (single mean20_138)
  (join 139 1 1
  (single mean20_139)
  (single mean20_140))))


end Reservations.Exterior.CertKernel.Mixed
