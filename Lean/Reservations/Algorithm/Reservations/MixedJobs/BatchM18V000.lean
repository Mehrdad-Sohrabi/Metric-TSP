import Reservations.MixVerify18
import Reservations.TestM000
import Reservations.NumericMix.M18V000
import Reservations.NumericMix.M18V008
import Reservations.NumericMix.M18V016
import Reservations.NumericMix.M18V024

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean18_000 : tested data18 dataPacked18 false 0 = true :=
  numericM000 Numeric.ok_18_000_a4 Numeric.ok_18_000_a3 Numeric.ok_18_000_a2 Numeric.ok_18_000_a1
private theorem mean18_001 : tested data18 dataPacked18 false 1 = true :=
  numericM001 Numeric.ok_18_001_a4 Numeric.ok_18_001_a3 Numeric.ok_18_001_a2 Numeric.ok_18_001_a1
private theorem mean18_002 : tested data18 dataPacked18 false 2 = true :=
  numericM002 Numeric.ok_18_002_a4 Numeric.ok_18_002_a3 Numeric.ok_18_002_a2 Numeric.ok_18_002_a1
private theorem mean18_003 : tested data18 dataPacked18 false 3 = true :=
  numericM003 Numeric.ok_18_003_a4 Numeric.ok_18_003_a3 Numeric.ok_18_003_a2 Numeric.ok_18_003_a1
private theorem mean18_004 : tested data18 dataPacked18 false 4 = true :=
  numericM004 Numeric.ok_18_004_a4 Numeric.ok_18_004_a3 Numeric.ok_18_004_a2 Numeric.ok_18_004_a1
private theorem mean18_005 : tested data18 dataPacked18 false 5 = true :=
  numericM005 Numeric.ok_18_005_a4 Numeric.ok_18_005_a3 Numeric.ok_18_005_a2 Numeric.ok_18_005_a1
private theorem mean18_006 : tested data18 dataPacked18 false 6 = true :=
  numericM006 Numeric.ok_18_006_a4 Numeric.ok_18_006_a3 Numeric.ok_18_006_a2 Numeric.ok_18_006_a1
private theorem mean18_007 : tested data18 dataPacked18 false 7 = true :=
  numericM007 Numeric.ok_18_007_a4 Numeric.ok_18_007_a3 Numeric.ok_18_007_a2 Numeric.ok_18_007_a1

theorem spanM18V000 : Segment data18 dataPacked18 0 8 :=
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

private theorem mean18_008 : tested data18 dataPacked18 false 8 = true :=
  numericM008 Numeric.ok_18_008_a4 Numeric.ok_18_008_a3 Numeric.ok_18_008_a2 Numeric.ok_18_008_a1
private theorem mean18_009 : tested data18 dataPacked18 false 9 = true :=
  numericM009 Numeric.ok_18_009_a4 Numeric.ok_18_009_a3 Numeric.ok_18_009_a2 Numeric.ok_18_009_a1
private theorem mean18_010 : tested data18 dataPacked18 false 10 = true :=
  numericM010 Numeric.ok_18_010_a4 Numeric.ok_18_010_a3 Numeric.ok_18_010_a2 Numeric.ok_18_010_a1
private theorem mean18_011 : tested data18 dataPacked18 false 11 = true :=
  numericM011 Numeric.ok_18_011_a4 Numeric.ok_18_011_a3 Numeric.ok_18_011_a2 Numeric.ok_18_011_a1
private theorem mean18_012 : tested data18 dataPacked18 false 12 = true :=
  numericM012 Numeric.ok_18_012_a4 Numeric.ok_18_012_a3 Numeric.ok_18_012_a2 Numeric.ok_18_012_a1
private theorem mean18_013 : tested data18 dataPacked18 false 13 = true :=
  numericM013 Numeric.ok_18_013_a4 Numeric.ok_18_013_a3 Numeric.ok_18_013_a2 Numeric.ok_18_013_a1
private theorem mean18_014 : tested data18 dataPacked18 false 14 = true :=
  numericM014 Numeric.ok_18_014_a4 Numeric.ok_18_014_a3 Numeric.ok_18_014_a2 Numeric.ok_18_014_a1
private theorem mean18_015 : tested data18 dataPacked18 false 15 = true :=
  numericM015 Numeric.ok_18_015_a4 Numeric.ok_18_015_a3 Numeric.ok_18_015_a2 Numeric.ok_18_015_a1

theorem spanM18V008 : Segment data18 dataPacked18 8 8 :=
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

private theorem mean18_016 : tested data18 dataPacked18 false 16 = true :=
  numericM016 Numeric.ok_18_016_a4 Numeric.ok_18_016_a3 Numeric.ok_18_016_a2 Numeric.ok_18_016_a1
private theorem mean18_017 : tested data18 dataPacked18 false 17 = true :=
  numericM017 Numeric.ok_18_017_a4 Numeric.ok_18_017_a3 Numeric.ok_18_017_a2 Numeric.ok_18_017_a1
private theorem mean18_018 : tested data18 dataPacked18 false 18 = true :=
  numericM018 Numeric.ok_18_018_a4 Numeric.ok_18_018_a3 Numeric.ok_18_018_a2 Numeric.ok_18_018_a1
private theorem mean18_019 : tested data18 dataPacked18 false 19 = true :=
  numericM019 Numeric.ok_18_019_a4 Numeric.ok_18_019_a3 Numeric.ok_18_019_a2 Numeric.ok_18_019_a1
private theorem mean18_020 : tested data18 dataPacked18 false 20 = true :=
  numericM020 Numeric.ok_18_020_a4 Numeric.ok_18_020_a3 Numeric.ok_18_020_a2 Numeric.ok_18_020_a1
private theorem mean18_021 : tested data18 dataPacked18 false 21 = true :=
  numericM021 Numeric.ok_18_021_a4 Numeric.ok_18_021_a3 Numeric.ok_18_021_a2 Numeric.ok_18_021_a1
private theorem mean18_022 : tested data18 dataPacked18 false 22 = true :=
  numericM022 Numeric.ok_18_022_a4 Numeric.ok_18_022_a3 Numeric.ok_18_022_a2 Numeric.ok_18_022_a1
private theorem mean18_023 : tested data18 dataPacked18 false 23 = true :=
  numericM023 Numeric.ok_18_023_a4 Numeric.ok_18_023_a3 Numeric.ok_18_023_a2 Numeric.ok_18_023_a1

theorem spanM18V016 : Segment data18 dataPacked18 16 8 :=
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

private theorem mean18_024 : tested data18 dataPacked18 false 24 = true :=
  numericM024 Numeric.ok_18_024_a4 Numeric.ok_18_024_a3 Numeric.ok_18_024_a2 Numeric.ok_18_024_a1
private theorem mean18_025 : tested data18 dataPacked18 false 25 = true :=
  numericM025 Numeric.ok_18_025_a4 Numeric.ok_18_025_a3 Numeric.ok_18_025_a2 Numeric.ok_18_025_a1
private theorem mean18_026 : tested data18 dataPacked18 false 26 = true :=
  numericM026 Numeric.ok_18_026_a4 Numeric.ok_18_026_a3 Numeric.ok_18_026_a2 Numeric.ok_18_026_a1
private theorem mean18_027 : tested data18 dataPacked18 false 27 = true :=
  numericM027 Numeric.ok_18_027_a4 Numeric.ok_18_027_a3 Numeric.ok_18_027_a2 Numeric.ok_18_027_a1
private theorem mean18_028 : tested data18 dataPacked18 false 28 = true :=
  numericM028 Numeric.ok_18_028_a4 Numeric.ok_18_028_a3 Numeric.ok_18_028_a2 Numeric.ok_18_028_a1
private theorem mean18_029 : tested data18 dataPacked18 false 29 = true :=
  numericM029 Numeric.ok_18_029_a4 Numeric.ok_18_029_a3 Numeric.ok_18_029_a2 Numeric.ok_18_029_a1
private theorem mean18_030 : tested data18 dataPacked18 false 30 = true :=
  numericM030 Numeric.ok_18_030_a4 Numeric.ok_18_030_a3 Numeric.ok_18_030_a2 Numeric.ok_18_030_a1
private theorem mean18_031 : tested data18 dataPacked18 false 31 = true :=
  numericM031 Numeric.ok_18_031_a4 Numeric.ok_18_031_a3 Numeric.ok_18_031_a2 Numeric.ok_18_031_a1

theorem spanM18V024 : Segment data18 dataPacked18 24 8 :=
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


end Reservations.Exterior.CertKernel.Mixed
