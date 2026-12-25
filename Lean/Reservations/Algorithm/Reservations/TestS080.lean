import Reservations.UltraPairing
import Reservations.MixedRows

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericS080 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 80 ⟨44910180,35928144,14371258,3832336,958084,44910179,35928143,14371257,3832335,958083⟩ = true)
    (ha5 : Ultra.pointCheck E T 80 ⟨44933829,35947063,14378826,3834354,766871,44933828,35947062,14378825,3834353,766870⟩ = true)
    (ha3 : Ultra.pointCheck E T 80 ⟨44715448,35772358,14308944,5203253,0,44715447,35772357,14308943,5203252,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 80 ⟨42857143,34285715,22857143,0,0,42857142,34285714,22857142,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 80 ⟨20000000,80000000,0,0,0,20000000,80000000,0,0,0⟩ = true)
    : tested E T true 80 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 80 (Count.a4 80)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 80 (Count.a4 80)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 80)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 80)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 80)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS081 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 81 ⟨44461954,36014183,14585744,3938151,999970,44461953,36014182,14585743,3938150,999969⟩ = true)
    (ha5 : Ultra.pointCheck E T 81 ⟨44486805,36034312,14593897,3940353,797922,44486804,36034311,14593896,3940352,797921⟩ = true)
    (ha3 : Ultra.pointCheck E T 81 ⟨44259860,35850487,14519448,5370207,0,44259859,35850486,14519447,5370206,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 81 ⟨42348755,34302492,23348755,0,0,42348754,34302491,23348754,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 81 ⟨19000000,81000000,0,0,0,19000000,81000000,0,0,0⟩ = true)
    : tested E T true 81 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 81 (Count.a4 81)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 81 (Count.a4 81)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 81)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 81)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 81)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS082 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 82 ⟨44018139,36094874,14798899,4045033,1043059,44018138,36094873,14798898,4045032,1043058⟩ = true)
    (ha5 : Ultra.pointCheck E T 82 ⟨44044234,36116272,14807672,4047431,829724,44044233,36116271,14807671,4047430,829723⟩ = true)
    (ha3 : Ultra.pointCheck E T 82 ⟨43808529,35922994,14728428,5540051,0,43808528,35922993,14728427,5540050,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 82 ⟨41843972,34312057,23843972,0,0,41843971,34312056,23843971,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 82 ⟨18000000,82000000,0,0,0,18000000,82000000,0,0,0⟩ = true)
    : tested E T true 82 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 82 (Count.a4 82)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 82 (Count.a4 82)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 82)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 82)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 82)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS083 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 83 ⟨43578689,36170312,15010680,4152955,1087367,43578688,36170311,15010679,4152954,1087366⟩ = true)
    (ha5 : Ultra.pointCheck E T 83 ⟨43606070,36193038,15020111,4155564,862280,43606069,36193037,15020110,4155563,862279⟩ = true)
    (ha3 : Ultra.pointCheck E T 83 ⟨43361409,35989969,14935838,5712786,0,43361408,35989968,14935837,5712785,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 83 ⟨41342757,34314488,24342757,0,0,41342756,34314487,24342756,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 83 ⟨17000000,83000000,0,0,0,17000000,83000000,0,0,0⟩ = true)
    : tested E T true 83 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 83 (Count.a4 83)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 83 (Count.a4 83)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 83)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 83)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 83)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS084 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 84 ⟨43143560,36240591,15221048,4261894,1132909,43143559,36240590,15221047,4261893,1132908⟩ = true)
    (ha5 : Ultra.pointCheck E T 84 ⟨43172270,36264707,15231177,4264730,895594,43172269,36264706,15231176,4264729,895593⟩ = true)
    (ha3 : Ultra.pointCheck E T 84 ⟨42918455,36051503,15141631,5888413,0,42918454,36051502,15141630,5888412,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 84 ⟨40845071,34309860,24845071,0,0,40845070,34309859,24845070,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 84 ⟨16000000,84000000,0,0,0,16000000,84000000,0,0,0⟩ = true)
    : tested E T true 84 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 84 (Count.a4 84)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 84 (Count.a4 84)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 84)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 84)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 84)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS085 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 85 ⟨42712710,36305803,15429967,4371824,1179699,42712709,36305802,15429966,4371823,1179698⟩ = true)
    (ha5 : Ultra.pointCheck E T 85 ⟨42742792,36331373,15440834,4374903,929667,42742791,36331372,15440833,4374902,929666⟩ = true)
    (ha3 : Ultra.pointCheck E T 85 ⟨42479625,36107681,15345765,6066931,0,42479624,36107680,15345764,6066930,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 85 ⟨40350878,34298246,25350878,0,0,40350877,34298245,25350877,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 85 ⟨15000000,85000000,0,0,0,15000000,85000000,0,0,0⟩ = true)
    : tested E T true 85 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 85 (Count.a4 85)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 85 (Count.a4 85)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 85)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 85)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 85)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS086 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 86 ⟨42286093,36366040,15637397,4482721,1227752,42286092,36366039,15637396,4482720,1227751⟩ = true)
    (ha5 : Ultra.pointCheck E T 86 ⟨42317592,36393129,15649046,4486060,964503,42317591,36393128,15649045,4486059,964502⟩ = true)
    (ha3 : Ultra.pointCheck E T 86 ⟨42044875,36158592,15548195,6248340,0,42044874,36158591,15548194,6248339,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 86 ⟨39860140,34279721,25860140,0,0,39860139,34279720,25860139,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 86 ⟨14000000,86000000,0,0,0,14000000,86000000,0,0,0⟩ = true)
    : tested E T true 86 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 86 (Count.a4 86)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 86 (Count.a4 86)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 86)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 86)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 86)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS087 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 87 ⟨41863667,36421390,15843305,4594559,1277082,41863666,36421389,15843304,4594558,1277081⟩ = true)
    (ha5 : Ultra.pointCheck E T 87 ⟨41896627,36450066,15855779,4598176,1000104,41896626,36450065,15855778,4598175,1000103⟩ = true)
    (ha3 : Ultra.pointCheck E T 87 ⟨41614161,36204320,15748880,6432641,0,41614160,36204319,15748879,6432640,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 87 ⟨39372823,34254356,26372823,0,0,39372822,34254355,26372822,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 87 ⟨13000000,87000000,0,0,0,13000000,87000000,0,0,0⟩ = true)
    : tested E T true 87 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 87 (Count.a4 87)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 87 (Count.a4 87)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 87)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 87)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 87)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS088 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 88 ⟨41445389,36471942,16047655,4707312,1327704,41445388,36471941,16047654,4707311,1327703⟩ = true)
    (ha5 : Ultra.pointCheck E T 88 ⟨41479857,36502274,16061001,4711227,1036470,41479856,36502273,16061000,4711226,1036469⟩ = true)
    (ha3 : Ultra.pointCheck E T 88 ⟨41187442,36244949,15947778,6619833,0,41187441,36244948,15947777,6619832,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 88 ⟨38888889,34222223,26888889,0,0,38888888,34222222,26888888,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 88 ⟨12000000,88000000,0,0,0,12000000,88000000,0,0,0⟩ = true)
    : tested E T true 88 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 88 (Count.a4 88)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 88 (Count.a4 88)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 88)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 88)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 88)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS089 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 89 ⟨41031217,36517784,16250414,4820956,1379631,41031216,36517783,16250413,4820955,1379630⟩ = true)
    (ha5 : Ultra.pointCheck E T 89 ⟨41067238,36549842,16264680,4825189,1073605,41067237,36549841,16264679,4825188,1073604⟩ = true)
    (ha3 : Ultra.pointCheck E T 89 ⟨40764676,36280562,16144850,6809913,0,40764675,36280561,16144849,6809912,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 89 ⟨38408305,34183392,27408305,0,0,38408304,34183391,27408304,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 89 ⟨11000000,89000000,0,0,0,11000000,89000000,0,0,0⟩ = true)
    : tested E T true 89 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 89 (Count.a4 89)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 89 (Count.a4 89)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 89)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 89)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 89)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS090 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 90 ⟨40621110,36558999,16451550,4935465,1432877,40621109,36558998,16451549,4935464,1432876⟩ = true)
    (ha5 : Ultra.pointCheck E T 90 ⟨40658731,36592858,16466786,4940036,1111509,40658730,36592857,16466785,4940035,1111508⟩ = true)
    (ha3 : Ultra.pointCheck E T 90 ⟨40345822,36311240,16340058,7002882,0,40345821,36311239,16340057,7002881,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 90 ⟨37931035,34137932,27931035,0,0,37931034,34137931,27931034,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 90 ⟨10000000,90000000,0,0,0,10000000,90000000,0,0,0⟩ = true)
    : tested E T true 90 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 90 (Count.a4 90)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 90 (Count.a4 90)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 90)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 90)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 90)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS091 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 91 ⟨40215026,36595674,16651032,5050813,1487457,40215025,36595673,16651031,5050812,1487456⟩ = true)
    (ha5 : Ultra.pointCheck E T 91 ⟨40254294,36631408,16667291,5055745,1150182,40254293,36631407,16667290,5055744,1150181⟩ = true)
    (ha3 : Ultra.pointCheck E T 91 ⟨39930838,36337063,16533364,7198738,0,39930837,36337062,16533363,7198737,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 91 ⟨37457045,34085911,28457045,0,0,37457044,34085910,28457044,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 91 ⟨9000000,91000000,0,0,0,9000000,91000000,0,0,0⟩ = true)
    : tested E T true 91 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 91 (Count.a4 91)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 91 (Count.a4 91)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 91)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 91)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 91)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS092 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 92 ⟨39812925,36627891,16848830,5166975,1543382,39812924,36627890,16848829,5166974,1543381⟩ = true)
    (ha5 : Ultra.pointCheck E T 92 ⟨39853887,36665576,16866165,5172291,1189627,39853886,36665575,16866164,5172290,1189626⟩ = true)
    (ha3 : Ultra.pointCheck E T 92 ⟨39519684,36358110,16724731,7397477,0,39519683,36358109,16724730,7397476,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 92 ⟨36986302,34027398,28986302,0,0,36986301,34027397,28986301,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 92 ⟨8000000,92000000,0,0,0,8000000,92000000,0,0,0⟩ = true)
    : tested E T true 92 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 92 (Count.a4 92)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 92 (Count.a4 92)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 92)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 92)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 92)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS093 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 93 ⟨39414764,36655731,17044915,5283924,1600668,39414763,36655730,17044914,5283923,1600667⟩ = true)
    (ha5 : Ultra.pointCheck E T 93 ⟨39457471,36695448,17063384,5289649,1229844,39457470,36695447,17063383,5289648,1229843⟩ = true)
    (ha3 : Ultra.pointCheck E T 93 ⟨39112321,36374458,16914123,7599099,0,39112320,36374457,16914122,7599098,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 93 ⟨36518772,33962458,29518772,0,0,36518771,33962457,29518771,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 93 ⟨7000000,93000000,0,0,0,7000000,93000000,0,0,0⟩ = true)
    : tested E T true 93 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 93 (Count.a4 93)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 93 (Count.a4 93)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 93)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 93)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 93)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS094 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 94 ⟨39020506,36679276,17239260,5401635,1659326,39020505,36679275,17239259,5401634,1659325⟩ = true)
    (ha5 : Ultra.pointCheck E T 94 ⟨39065005,36721104,17258919,5407795,1270832,39065004,36721103,17258918,5407794,1270831⟩ = true)
    (ha3 : Ultra.pointCheck E T 94 ⟨38708708,36386186,17101508,7803601,0,38708707,36386185,17101507,7803600,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 94 ⟨36054422,33891157,30054422,0,0,36054421,33891156,30054421,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 94 ⟨6000000,94000000,0,0,0,6000000,94000000,0,0,0⟩ = true)
    : tested E T true 94 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 94 (Count.a4 94)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 94 (Count.a4 94)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 94)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 94)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 94)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS095 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 95 ⟨38630109,36698604,17431837,5520082,1719370,38630108,36698603,17431836,5520081,1719369⟩ = true)
    (ha5 : Ultra.pointCheck E T 95 ⟨38676450,36742628,17452748,5526704,1312593,38676449,36742627,17452747,5526703,1312592⟩ = true)
    (ha3 : Ultra.pointCheck E T 95 ⟨38308807,36393367,17286849,8010979,0,38308806,36393366,17286848,8010978,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 95 ⟨35593221,33813560,30593221,0,0,35593220,33813559,30593220,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 95 ⟨5000000,95000000,0,0,0,5000000,95000000,0,0,0⟩ = true)
    : tested E T true 95 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 95 (Count.a4 95)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 95 (Count.a4 95)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 95)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 95)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 95)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS096 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 96 ⟨38243535,36713794,17622621,5639239,1780813,38243534,36713793,17622620,5639238,1780812⟩ = true)
    (ha5 : Ultra.pointCheck E T 96 ⟨38291768,36760098,17644847,5646351,1355125,38291767,36760097,17644846,5646350,1355124⟩ = true)
    (ha3 : Ultra.pointCheck E T 96 ⟨37912579,36396075,17470116,8221232,0,37912578,36396074,17470115,8221231,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 96 ⟨35135136,33729730,31135136,0,0,35135135,33729729,31135135,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 96 ⟨4000000,96000000,0,0,0,4000000,96000000,0,0,0⟩ = true)
    : tested E T true 96 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 96 (Count.a4 96)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 96 (Count.a4 96)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 96)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 96)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 96)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS097 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 97 ⟨37860745,36724923,17811588,5759080,1843666,37860744,36724922,17811587,5759079,1843665⟩ = true)
    (ha5 : Ultra.pointCheck E T 97 ⟨37910921,36773593,17835193,5766713,1398428,37910920,36773592,17835192,5766712,1398427⟩ = true)
    (ha3 : Ultra.pointCheck E T 97 ⟨37519985,36394385,17651277,8434354,0,37519984,36394384,17651276,8434353,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 97 ⟨34680135,33639731,31680135,0,0,34680134,33639730,31680134,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 97 ⟨3000000,97000000,0,0,0,3000000,97000000,0,0,0⟩ = true)
    : tested E T true 97 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 97 (Count.a4 97)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 97 (Count.a4 97)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 97)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 97)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 97)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS098 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 98 ⟨37481700,36732066,17998713,5879580,1907943,37481699,36732065,17998712,5879579,1907942⟩ = true)
    (ha5 : Ultra.pointCheck E T 98 ⟨37533870,36783193,18023765,5887763,1442502,37533869,36783192,18023764,5887762,1442501⟩ = true)
    (ha3 : Ultra.pointCheck E T 98 ⟨37130988,36388369,17830301,8650344,0,37130987,36388368,17830300,8650343,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 98 ⟨34228188,33543625,32228188,0,0,34228187,33543624,32228187,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 98 ⟨2000000,98000000,0,0,0,2000000,98000000,0,0,0⟩ = true)
    : tested E T true 98 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 98 (Count.a4 98)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 98 (Count.a4 98)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 98)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 98)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 98)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS099 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 99 ⟨37106363,36735299,18183973,6000711,1973656,37106362,36735298,18183972,6000710,1973655⟩ = true)
    (ha5 : Ultra.pointCheck E T 99 ⟨37160578,36788972,18210541,6009479,1487346,37160577,36788971,18210540,6009478,1487345⟩ = true)
    (ha3 : Ultra.pointCheck E T 99 ⟨36745551,36378096,18007158,8869197,0,36745550,36378095,18007157,8869196,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 99 ⟨33779265,33441472,32779265,0,0,33779264,33441471,32779264,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 99 ⟨1000000,99000000,0,0,0,1000000,99000000,0,0,0⟩ = true)
    : tested E T true 99 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 99 (Count.a4 99)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 99 (Count.a4 99)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 99)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 99)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 99)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS100 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 100 ⟨36734694,36734694,18367347,6122449,2040817,36734693,36734693,18367346,6122448,2040816⟩ = true)
    (ha5 : Ultra.pointCheck E T 100 ⟨36791007,36791007,18395504,6131835,1532959,36791006,36791006,18395503,6131834,1532958⟩ = true)
    (ha3 : Ultra.pointCheck E T 100 ⟨36363637,36363637,18181819,9090910,0,36363636,36363636,18181818,9090909,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 100 ⟨33333334,33333334,33333334,0,0,33333333,33333333,33333333,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    (hb3 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    : tested E T true 100 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 100 (Count.a4 100)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 100 (Count.a4 100)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 100)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 100)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b4 100)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 100)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 100)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS101 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 101 ⟨36366658,36730325,18548814,6244768,2109437,36366657,36730324,18548813,6244767,2109436⟩ = true)
    (ha5 : Ultra.pointCheck E T 101 ⟨36425121,36789373,18578633,6254807,1579339,36425120,36789372,18578632,6254806,1579338⟩ = true)
    (ha3 : Ultra.pointCheck E T 101 ⟨35985209,36345061,18354256,9315477,0,35985208,36345060,18354255,9315476,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 101 ⟨32890366,33219270,33890366,0,0,32890365,33219269,33890365,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 101 ⟨0,99005530,990056,3301,1115,0,99005529,990055,3300,1114⟩ = true)
    (hb5 : Ultra.pointCheck E T 101 ⟨0,99005614,990057,3301,834,0,99005613,990056,3300,833⟩ = true)
    (hb3 : Ultra.pointCheck E T 101 ⟨0,99004976,990050,4976,0,0,99004975,990049,4975,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 101 ⟨0,99000000,1000000,0,0,0,99000000,1000000,0,0⟩ = true)
    : tested E T true 101 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 101 (Count.a4 101)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 101 (Count.a4 101)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 101)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 101)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 101 (Count.b4 101)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 101 (Count.b4 101)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 101)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 101)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS102 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 102 ⟨36002218,36722262,18728354,6367641,2179528,36002217,36722261,18728353,6367640,2179527⟩ = true)
    (ha5 : Ultra.pointCheck E T 102 ⟨36062884,36784142,18759912,6378371,1626485,36062883,36784141,18759911,6378370,1626484⟩ = true)
    (ha3 : Ultra.pointCheck E T 102 ⟨35610230,36322435,18524442,9542895,0,35610229,36322434,18524441,9542894,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 102 ⟨32450332,33099338,34450332,0,0,32450331,33099337,34450331,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 102 ⟨0,98022017,1960441,13070,4474,0,98022016,1960440,13069,4473⟩ = true)
    (hb5 : Ultra.pointCheck E T 102 ⟨0,98022356,1960448,13070,3333,0,98022355,1960447,13069,3332⟩ = true)
    (hb3 : Ultra.pointCheck E T 102 ⟨0,98019802,1960397,19802,0,0,98019801,1960396,19801,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 102 ⟨0,98000000,2000000,0,0,0,98000000,2000000,0,0⟩ = true)
    : tested E T true 102 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 102 (Count.a4 102)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 102 (Count.a4 102)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 102)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 102)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 102 (Count.b4 102)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 102 (Count.b4 102)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 102)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 102)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS103 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 103 ⟨35641336,36710576,18905947,6491042,2251102,35641335,36710575,18905946,6491041,2251101⟩ = true)
    (ha5 : Ultra.pointCheck E T 103 ⟨35704259,36775386,18939324,6502502,1674395,35704258,36775385,18939323,6502501,1674394⟩ = true)
    (ha3 : Ultra.pointCheck E T 103 ⟨35238666,36295826,18692351,9773158,0,35238665,36295825,18692350,9773157,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 103 ⟨32013202,32973598,35013202,0,0,32013201,32973597,35013201,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 103 ⟨0,97049309,2911480,29115,10098,0,97049308,2911479,29114,10097⟩ = true)
    (hb5 : Ultra.pointCheck E T 103 ⟨0,97050077,2911503,29116,7498,0,97050076,2911502,29115,7497⟩ = true)
    (hb3 : Ultra.pointCheck E T 103 ⟨0,97044335,2911331,44335,0,0,97044334,2911330,44334,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 103 ⟨0,97000000,3000000,0,0,0,97000000,3000000,0,0⟩ = true)
    : tested E T true 103 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 103 (Count.a4 103)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 103 (Count.a4 103)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 103)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 103)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 103 (Count.b4 103)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 103 (Count.b4 103)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 103)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 103)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS104 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 104 ⟨35283976,36695335,19081575,6614946,2324171,35283975,36695334,19081574,6614945,2324170⟩ = true)
    (ha5 : Ultra.pointCheck E T 104 ⟨35349210,36763178,19116853,6627176,1723066,35349209,36763177,19116852,6627175,1723065⟩ = true)
    (ha3 : Ultra.pointCheck E T 104 ⟨34870482,36265301,18857957,10006263,0,34870481,36265300,18857956,10006262,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 104 ⟨31578948,32842106,35578948,0,0,31578947,32842105,35578947,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 104 ⟨0,96087258,3843491,51247,18006,0,96087257,3843490,51246,18005⟩ = true)
    (hb5 : Ultra.pointCheck E T 104 ⟨0,96088632,3843546,51248,13325,0,96088631,3843545,51247,13324⟩ = true)
    (hb3 : Ultra.pointCheck E T 104 ⟨0,96078432,3843138,78432,0,0,96078431,3843137,78431,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 104 ⟨0,96000000,4000000,0,0,0,96000000,4000000,0,0⟩ = true)
    : tested E T true 104 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 104 (Count.a4 104)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 104 (Count.a4 104)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 104)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 104)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 104 (Count.b4 104)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 104 (Count.b4 104)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 104)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 104)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS105 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 105 ⟨34930103,36676608,19255220,6739327,2398744,34930102,36676607,19255219,6739326,2398743⟩ = true)
    (ha5 : Ultra.pointCheck E T 105 ⟨34997702,36747587,19292483,6752369,1772497,34997701,36747586,19292482,6752368,1772496⟩ = true)
    (ha3 : Ultra.pointCheck E T 105 ⟨34505641,36230923,19021235,10242204,0,34505640,36230922,19021234,10242203,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 105 ⟨31147541,32704919,36147541,0,0,31147540,32704918,36147540,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 105 ⟨0,95135717,4756786,79280,28219,0,95135716,4756785,79279,28218⟩ = true)
    (hb5 : Ultra.pointCheck E T 105 ⟨0,95137878,4756894,79282,20812,0,95137877,4756893,79281,20811⟩ = true)
    (hb3 : Ultra.pointCheck E T 105 ⟨0,95121952,4756098,121952,0,0,95121951,4756097,121951,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 105 ⟨0,95000000,5000000,0,0,0,95000000,5000000,0,0⟩ = true)
    : tested E T true 105 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 105 (Count.a4 105)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 105 (Count.a4 105)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 105)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 105)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 105 (Count.b4 105)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 105 (Count.b4 105)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 105)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 105)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS106 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 106 ⟨34579682,36654463,19426865,6864159,2474833,34579681,36654462,19426864,6864158,2474832⟩ = true)
    (ha5 : Ultra.pointCheck E T 106 ⟨34649700,36728682,19466202,6878058,1822686,34649699,36728681,19466201,6878057,1822685⟩ = true)
    (ha3 : Ultra.pointCheck E T 106 ⟨34144110,36192756,19182161,10480975,0,34144109,36192755,19182160,10480974,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 106 ⟨30718955,32562092,36718955,0,0,30718954,32562091,36718954,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 106 ⟨0,94194541,5651673,113034,40754,0,94194540,5651672,113033,40753⟩ = true)
    (hb5 : Ultra.pointCheck E T 106 ⟨0,94197676,5651861,113038,29955,0,94197675,5651860,113037,29954⟩ = true)
    (hb3 : Ultra.pointCheck E T 106 ⟨0,94174758,5650486,174758,0,0,94174757,5650485,174757,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 106 ⟨0,94000000,6000000,0,0,0,94000000,6000000,0,0⟩ = true)
    : tested E T true 106 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 106 (Count.a4 106)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 106 (Count.a4 106)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 106)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 106)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 106 (Count.b4 106)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 106 (Count.b4 106)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 106)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 106)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS107 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 107 ⟨34232676,36628964,19596496,6989417,2552450,34232675,36628963,19596495,6989416,2552449⟩ = true)
    (ha5 : Ultra.pointCheck E T 107 ⟨34305169,36706531,19637994,7004218,1873629,34305168,36706530,19637993,7004217,1873628⟩ = true)
    (ha3 : Ultra.pointCheck E T 107 ⟨33785854,36150864,19340712,10722571,0,33785853,36150863,19340711,10722570,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 107 ⟨30293160,32413681,37293160,0,0,30293159,32413680,37293159,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 107 ⟨0,93263590,6528452,152331,55630,0,93263589,6528451,152330,55629⟩ = true)
    (hb5 : Ultra.pointCheck E T 107 ⟨0,93267885,6528752,152338,40751,0,93267884,6528751,152337,40750⟩ = true)
    (hb3 : Ultra.pointCheck E T 107 ⟨0,93236715,6526571,236715,0,0,93236714,6526570,236714,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 107 ⟨0,93000000,7000000,0,0,0,93000000,7000000,0,0⟩ = true)
    : tested E T true 107 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 107 (Count.a4 107)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 107 (Count.a4 107)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 107)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 107)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 107 (Count.b4 107)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 107 (Count.b4 107)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 107)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 107)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS108 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 108 ⟨33889052,36600177,19764096,7115075,2631603,33889051,36600176,19764095,7115074,2631602⟩ = true)
    (ha5 : Ultra.pointCheck E T 108 ⟨33964076,36681202,19807849,7130826,1925323,33964075,36681201,19807848,7130825,1925322⟩ = true)
    (ha3 : Ultra.pointCheck E T 108 ⟨33430840,36105308,19496866,10966988,0,33430839,36105307,19496865,10966987,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 108 ⟨29870130,32259741,37870130,0,0,29870129,32259740,37870129,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 108 ⟨0,92342723,7387418,196998,72863,0,92342722,7387417,196997,72862⟩ = true)
    (hb5 : Ultra.pointCheck E T 108 ⟨0,92348371,7387870,197010,53193,0,92348370,7387869,197009,53192⟩ = true)
    (hb3 : Ultra.pointCheck E T 108 ⟨0,92307693,7384616,307693,0,0,92307692,7384615,307692,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 108 ⟨0,92000000,8000000,0,0,0,92000000,8000000,0,0⟩ = true)
    : tested E T true 108 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 108 (Count.a4 108)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 108 (Count.a4 108)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 108)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 108)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 108 (Count.b4 108)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 108 (Count.b4 108)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 108)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 108)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS109 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 109 ⟨33548776,36568165,19929650,7241107,2712305,33548775,36568164,19929649,7241106,2712304⟩ = true)
    (ha5 : Ultra.pointCheck E T 109 ⟨33626385,36652760,19975754,7257858,1977767,33626384,36652759,19975753,7257857,1977766⟩ = true)
    (ha3 : Ultra.pointCheck E T 109 ⟨33079035,36056148,19650601,11214218,0,33079034,36056147,19650600,11214217,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 109 ⟨29449839,32100324,38449839,0,0,29449838,32100323,38449838,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 109 ⟨0,91431804,8228863,246866,92469,0,91431803,8228862,246865,92468⟩ = true)
    (hb5 : Ultra.pointCheck E T 109 ⟨0,91438999,8229510,246886,67277,0,91438998,8229509,246885,67276⟩ = true)
    (hb3 : Ultra.pointCheck E T 109 ⟨0,91387560,8224881,387560,0,0,91387559,8224880,387559,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 109 ⟨0,91000000,9000000,0,0,0,91000000,9000000,0,0⟩ = true)
    : tested E T true 109 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 109 (Count.a4 109)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 109 (Count.a4 109)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 109)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 109)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 109 (Count.b4 109)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 109 (Count.b4 109)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 109)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 109)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS110 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 110 ⟨33211812,36532993,20093146,7367487,2794564,33211811,36532992,20093145,7367486,2794563⟩ = true)
    (ha5 : Ultra.pointCheck E T 110 ⟨33292064,36621270,20141699,7385290,2030955,33292063,36621269,20141698,7385289,2030954⟩ = true)
    (ha3 : Ultra.pointCheck E T 110 ⟨32730405,36003446,19801895,11464255,0,32730404,36003445,19801894,11464254,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 110 ⟨29032259,31935484,39032259,0,0,29032258,31935483,39032258,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 110 ⟨0,90530698,9053070,301769,114465,0,90530697,9053069,301768,114464⟩ = true)
    (hb5 : Ultra.pointCheck E T 110 ⟨0,90539637,9053964,301799,82995,0,90539636,9053963,301798,82994⟩ = true)
    (hb3 : Ultra.pointCheck E T 110 ⟨0,90476191,9047620,476191,0,0,90476190,9047619,476190,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 110 ⟨0,90000000,10000000,0,0,0,90000000,10000000,0,0⟩ = true)
    : tested E T true 110 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 110 (Count.a4 110)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 110 (Count.a4 110)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 110)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 110)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 110 (Count.b4 110)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 110 (Count.b4 110)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 110)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 110)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS111 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 111 ⟨32878127,36494721,20254570,7494191,2878392,32878126,36494720,20254569,7494190,2878391⟩ = true)
    (ha5 : Ultra.pointCheck E T 111 ⟨32961078,36586797,20305672,7513099,2084885,32961077,36586796,20305671,7513098,2084884⟩ = true)
    (ha3 : Ultra.pointCheck E T 111 ⟨32384918,35947259,19950729,11717095,0,32384917,35947258,19950728,11717094,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 111 ⟨28617364,31765274,39617364,0,0,28617363,31765273,39617363,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 111 ⟨0,89639272,9860320,361546,138864,0,89639271,9860319,361545,138863⟩ = true)
    (hb5 : Ultra.pointCheck E T 111 ⟨0,89650157,9861518,361589,100341,0,89650156,9861517,361588,100340⟩ = true)
    (hb3 : Ultra.pointCheck E T 111 ⟨0,89573460,9853081,573460,0,0,89573459,9853080,573459,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 111 ⟨0,89000000,11000000,0,0,0,89000000,11000000,0,0⟩ = true)
    : tested E T true 111 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 111 (Count.a4 111)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 111 (Count.a4 111)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 111)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 111)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 111 (Count.b4 111)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 111 (Count.b4 111)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 111)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 111)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS112 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 112 ⟨32547689,36453411,20413911,7621194,2963798,32547688,36453410,20413910,7621193,2963797⟩ = true)
    (ha5 : Ultra.pointCheck E T 112 ⟨32633396,36549403,20467666,7641262,2139554,32633395,36549402,20467665,7641261,2139553⟩ = true)
    (ha3 : Ultra.pointCheck E T 112 ⟨32042542,35887647,20097083,11972730,0,32042541,35887646,20097082,11972729,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 112 ⟨28205129,31589744,40205129,0,0,28205128,31589743,40205128,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 112 ⟨0,88757397,10650888,426036,165681,0,88757396,10650887,426035,165680⟩ = true)
    (hb5 : Ultra.pointCheck E T 112 ⟨0,88770430,10652452,426099,119308,0,88770429,10652451,426098,119307⟩ = true)
    (hb3 : Ultra.pointCheck E T 112 ⟨0,88679246,10641510,679246,0,0,88679245,10641509,679245,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 112 ⟨0,88000000,12000000,0,0,0,88000000,12000000,0,0⟩ = true)
    : tested E T true 112 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 112 (Count.a4 112)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 112 (Count.a4 112)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 112)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 112)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 112 (Count.b4 112)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 112 (Count.b4 112)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 112)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 112)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS113 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 113 ⟨32220464,36409124,20571155,7748469,3050791,32220463,36409123,20571154,7748468,3050790⟩ = true)
    (ha5 : Ultra.pointCheck E T 113 ⟨32308983,36509151,20627671,7769756,2194956,32308982,36509150,20627670,7769755,2194955⟩ = true)
    (ha3 : Ultra.pointCheck E T 113 ⟨31703245,35824666,20240937,12231154,0,31703244,35824665,20240936,12231153,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 113 ⟨27795528,31408946,40795528,0,0,27795527,31408945,40795527,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 113 ⟨0,87884944,11425043,495086,194930,0,87884943,11425042,495085,194929⟩ = true)
    (hb5 : Ultra.pointCheck E T 113 ⟨0,87900331,11427044,495172,139887,0,87900330,11427043,495171,139886⟩ = true)
    (hb3 : Ultra.pointCheck E T 113 ⟨0,87793428,11413146,793428,0,0,87793427,11413145,793427,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 113 ⟨0,87000000,13000000,0,0,0,87000000,13000000,0,0⟩ = true)
    : tested E T true 113 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 113 (Count.a4 113)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 113 (Count.a4 113)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 113)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 113)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 113 (Count.b4 113)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 113 (Count.b4 113)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 113)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 113)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS114 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 114 ⟨31896419,36361917,20726293,7875992,3139382,31896418,36361916,20726292,7875991,3139381⟩ = true)
    (ha5 : Ultra.pointCheck E T 114 ⟨31987809,36466102,20785678,7898558,2251089,31987808,36466101,20785677,7898557,2251088⟩ = true)
    (ha3 : Ultra.pointCheck E T 114 ⟨31366994,35758373,20382273,12492361,0,31366993,35758372,20382272,12492360,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 114 ⟨27388536,31222930,41388536,0,0,27388535,31222929,41388535,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 114 ⟨0,87021786,12183051,568543,226622,0,87021785,12183050,568542,226621⟩ = true)
    (hb5 : Ultra.pointCheck E T 114 ⟨0,87039737,12185564,568660,162068,0,87039736,12185563,568659,162067⟩ = true)
    (hb3 : Ultra.pointCheck E T 114 ⟨0,86915888,12168225,915888,0,0,86915887,12168224,915887,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 114 ⟨0,86000000,14000000,0,0,0,86000000,14000000,0,0⟩ = true)
    : tested E T true 114 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 114 (Count.a4 114)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 114 (Count.a4 114)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 114)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 114)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 114 (Count.b4 114)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 114 (Count.b4 114)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 114)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 114)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS115 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 115 ⟨31575522,36311850,20879314,8003737,3229579,31575521,36311849,20879313,8003736,3229578⟩ = true)
    (ha5 : Ultra.pointCheck E T 115 ⟨31669840,36420316,20941682,8027645,2307948,31669839,36420315,20941681,8027644,2307947⟩ = true)
    (ha3 : Ultra.pointCheck E T 115 ⟨31033760,35688824,20521074,12756344,0,31033759,35688823,20521073,12756343,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 115 ⟨26984127,31031747,41984127,0,0,26984126,31031746,41984126,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 115 ⟨0,86167801,12925171,646259,260771,0,86167800,12925170,646258,260770⟩ = true)
    (hb5 : Ultra.pointCheck E T 115 ⟨0,86188527,12928279,646414,185845,0,86188526,12928278,646413,185844⟩ = true)
    (hb3 : Ultra.pointCheck E T 115 ⟨0,86046512,12906977,1046512,0,0,86046511,12906976,1046511,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 115 ⟨0,85000000,15000000,0,0,0,85000000,15000000,0,0⟩ = true)
    : tested E T true 115 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 115 (Count.a4 115)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 115 (Count.a4 115)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 115)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 115)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 115 (Count.b4 115)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 115 (Count.b4 115)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 115)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 115)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS116 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 116 ⟨31257742,36258980,21030209,8131681,3321391,31257741,36258979,21030208,8131680,3321390⟩ = true)
    (ha5 : Ultra.pointCheck E T 116 ⟨31355046,36371853,21095675,8156995,2365529,31355045,36371852,21095674,8156994,2365528⟩ = true)
    (ha3 : Ultra.pointCheck E T 116 ⟨30703511,35616073,20657323,13023095,0,30703510,35616072,20657322,13023094,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 116 ⟨26582279,30835444,42582279,0,0,26582278,30835443,42582278,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 116 ⟨0,85322865,13651659,728089,297389,0,85322864,13651658,728088,297388⟩ = true)
    (hb5 : Ultra.pointCheck E T 116 ⟨0,85346580,13655453,728291,211205,0,85346579,13655452,728290,211204⟩ = true)
    (hb3 : Ultra.pointCheck E T 116 ⟨0,85185186,13629630,1185186,0,0,85185185,13629629,1185185,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 116 ⟨0,84000000,16000000,0,0,0,84000000,16000000,0,0⟩ = true)
    : tested E T true 116 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 116 (Count.a4 116)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 116 (Count.a4 116)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 116)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 116)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 116 (Count.b4 116)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 116 (Count.b4 116)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 116)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 116)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS117 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 117 ⟨30943046,36203363,21178968,8259798,3414828,30943045,36203362,21178967,8259797,3414827⟩ = true)
    (ha5 : Ultra.pointCheck E T 117 ⟨31043394,36320771,21247652,8286584,2423826,31043393,36320770,21247651,8286583,2423825⟩ = true)
    (ha3 : Ultra.pointCheck E T 117 ⟨30376217,35540174,20791002,13292608,0,30376216,35540173,20791001,13292607,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 117 ⟨26182966,30634070,43182966,0,0,26182965,30634069,43182965,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 117 ⟨0,84486860,14362767,813891,336485,0,84486859,14362766,813890,336484⟩ = true)
    (hb5 : Ultra.pointCheck E T 117 ⟨0,84513779,14367343,814150,238139,0,84513778,14367342,814149,238138⟩ = true)
    (hb3 : Ultra.pointCheck E T 117 ⟨0,84331798,14336406,1331798,0,0,84331797,14336405,1331797,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 117 ⟨0,83000000,17000000,0,0,0,83000000,17000000,0,0⟩ = true)
    : tested E T true 117 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 117 (Count.a4 117)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 117 (Count.a4 117)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 117)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 117)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 117 (Count.b4 117)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 117 (Count.b4 117)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 117)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 117)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS118 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 118 ⟨30631403,36145055,21325583,8388063,3509899,30631402,36145054,21325582,8388062,3509898⟩ = true)
    (ha5 : Ultra.pointCheck E T 118 ⟨30734855,36267128,21397606,8416392,2482836,30734854,36267127,21397605,8416391,2482835⟩ = true)
    (ha3 : Ultra.pointCheck E T 118 ⟨30051848,35461181,20922097,13564876,0,30051847,35461180,20922096,13564875,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 118 ⟨25786164,30427673,43786164,0,0,25786163,30427672,43786163,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 118 ⟨0,83659666,15058740,903525,378071,0,83659665,15058739,903524,378070⟩ = true)
    (hb5 : Ultra.pointCheck E T 118 ⟨0,83690009,15064202,903853,266637,0,83690008,15064201,903852,266636⟩ = true)
    (hb3 : Ultra.pointCheck E T 118 ⟨0,83486239,15027523,1486239,0,0,83486238,15027522,1486238,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 118 ⟨0,82000000,18000000,0,0,0,82000000,18000000,0,0⟩ = true)
    : tested E T true 118 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 118 (Count.a4 118)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 118 (Count.a4 118)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 118)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 118)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 118 (Count.b4 118)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 118 (Count.b4 118)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 118)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 118)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS119 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 119 ⟨30322782,36084111,21470046,8516452,3606612,30322781,36084110,21470045,8516451,3606611⟩ = true)
    (ha5 : Ultra.pointCheck E T 119 ⟨30429396,36210981,21545534,8546395,2542553,30429395,36210980,21545533,8546394,2542552⟩ = true)
    (ha3 : Ultra.pointCheck E T 119 ⟨29730374,35379145,21050591,13839892,0,29730373,35379144,21050590,13839891,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 119 ⟨25391850,30216301,44391850,0,0,25391849,30216300,44391849,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 119 ⟨0,82841168,15739822,996856,422156,0,82841167,15739821,996855,422155⟩ = true)
    (hb5 : Ultra.pointCheck E T 119 ⟨0,82875155,15746280,997265,296687,0,82875154,15746279,997264,296686⟩ = true)
    (hb3 : Ultra.pointCheck E T 119 ⟨0,82648402,15703197,1648402,0,0,82648401,15703196,1648401,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 119 ⟨0,81000000,19000000,0,0,0,81000000,19000000,0,0⟩ = true)
    : tested E T true 119 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 119 (Count.a4 119)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 119 (Count.a4 119)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 119)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 119)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 119 (Count.b4 119)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 119 (Count.b4 119)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 119)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 119)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS120 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 120 ⟨30017153,36020584,21612350,8644940,3704975,30017152,36020583,21612349,8644939,3704974⟩ = true)
    (ha5 : Ultra.pointCheck E T 120 ⟨30126987,36152384,21691431,8676573,2602972,30126986,36152383,21691430,8676572,2602971⟩ = true)
    (ha3 : Ultra.pointCheck E T 120 ⟨29411765,35294118,21176471,14117648,0,29411764,35294117,21176470,14117647,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 120 ⟨25000000,30000000,45000000,0,0,25000000,30000000,45000000,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 120 ⟨0,82031250,16406250,1093750,468750,0,82031250,16406250,1093750,468750⟩ = true)
    (hb5 : Ultra.pointCheck E T 120 ⟨0,82069105,16413821,1094255,328277,0,82069104,16413820,1094254,328276⟩ = true)
    (hb3 : Ultra.pointCheck E T 120 ⟨0,81818182,16363637,1818182,0,0,81818181,16363636,1818181,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 120 ⟨0,80000000,20000000,0,0,0,80000000,20000000,0,0⟩ = true)
    : tested E T true 120 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 120 (Count.a4 120)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 120 (Count.a4 120)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 120)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 120)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 120 (Count.b4 120)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 120 (Count.b4 120)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 120)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 120)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS121 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 121 ⟨29714485,35954527,21752489,8773504,3804997,29714484,35954526,21752488,8773503,3804996⟩ = true)
    (ha5 : Ultra.pointCheck E T 121 ⟨29827599,36091394,21835294,8806902,2664088,29827598,36091393,21835293,8806901,2664087⟩ = true)
    (ha3 : Ultra.pointCheck E T 121 ⟨29095993,35206151,21299722,14398136,0,29095992,35206150,21299721,14398135,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 121 ⟨24610592,29778817,45610592,0,0,24610591,29778816,45610591,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 121 ⟨0,81229802,17058259,1194079,517862,0,81229801,17058258,1194078,517861⟩ = true)
    (hb5 : Ultra.pointCheck E T 121 ⟨0,81271749,17067068,1194695,361396,0,81271748,17067067,1194694,361395⟩ = true)
    (hb3 : Ultra.pointCheck E T 121 ⟨0,80995476,17009050,1995476,0,0,80995475,17009049,1995475,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 121 ⟨0,79000000,21000000,0,0,0,79000000,21000000,0,0⟩ = true)
    : tested E T true 121 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 121 (Count.a4 121)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 121 (Count.a4 121)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 121)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 121)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 121 (Count.b4 121)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 121 (Count.b4 121)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 121)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 121)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS122 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 122 ⟨29414749,35885993,21890456,8902119,3906686,29414748,35885992,21890455,8902118,3906685⟩ = true)
    (ha5 : Ultra.pointCheck E T 122 ⟨29531201,36028065,21977120,8937362,2725896,29531200,36028064,21977119,8937361,2725895⟩ = true)
    (ha3 : Ultra.pointCheck E T 122 ⟨28783028,35115294,21420330,14681350,0,28783027,35115293,21420329,14681349,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 122 ⟨24223603,29552796,46223603,0,0,24223602,29552795,46223602,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 122 ⟨0,80436712,17696077,1297713,569500,0,80436711,17696076,1297712,569499⟩ = true)
    (hb5 : Ultra.pointCheck E T 122 ⟨0,80482977,17706255,1298459,396030,0,80482976,17706254,1298458,396029⟩ = true)
    (hb3 : Ultra.pointCheck E T 122 ⟨0,80180181,17639640,2180181,0,0,80180180,17639639,2180180,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 122 ⟨0,78000000,22000000,0,0,0,78000000,22000000,0,0⟩ = true)
    : tested E T true 122 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 122 (Count.a4 122)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 122 (Count.a4 122)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 122)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 122)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 122 (Count.b4 122)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 122 (Count.b4 122)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 122)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 122)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS123 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 123 ⟨29117913,35815033,22026246,9030761,4010049,29117912,35815032,22026245,9030760,4010048⟩ = true)
    (ha5 : Ultra.pointCheck E T 123 ⟨29237764,35962449,22116906,9067932,2788389,29237763,35962448,22116905,9067931,2788388⟩ = true)
    (ha3 : Ultra.pointCheck E T 123 ⟨28472843,35021596,21538282,14967281,0,28472842,35021595,21538281,14967280,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 123 ⟨23839010,29321982,46839010,0,0,23839009,29321981,46839009,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 123 ⟨0,79651871,18319931,1404528,623672,0,79651870,18319930,1404527,623671⟩ = true)
    (hb5 : Ultra.pointCheck E T 123 ⟨0,79702684,18331618,1405424,432168,0,79702683,18331617,1405423,432167⟩ = true)
    (hb3 : Ultra.pointCheck E T 123 ⟨0,79372198,18255606,2372198,0,0,79372197,18255605,2372197,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 123 ⟨0,77000000,23000000,0,0,0,77000000,23000000,0,0⟩ = true)
    : tested E T true 123 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 123 (Count.a4 123)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 123 (Count.a4 123)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 123)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 123)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 123 (Count.b4 123)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 123 (Count.b4 123)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 123)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 123)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS124 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 124 ⟨28823950,35741698,22159853,9159406,4115096,28823949,35741697,22159852,9159405,4115095⟩ = true)
    (ha5 : Ultra.pointCheck E T 124 ⟨28947258,35894600,22254652,9198590,2851563,28947257,35894599,22254651,9198589,2851562⟩ = true)
    (ha3 : Ultra.pointCheck E T 124 ⟨28165408,34925106,21653566,15255922,0,28165407,34925105,21653565,15255921,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 124 ⟨23456791,29086420,47456791,0,0,23456790,29086419,47456790,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 124 ⟨0,78875172,18930042,1514404,680385,0,78875171,18930041,1514403,680384⟩ = true)
    (hb5 : Ultra.pointCheck E T 124 ⟨0,78930763,18943383,1515471,469796,0,78930762,18943382,1515470,469795⟩ = true)
    (hb3 : Ultra.pointCheck E T 124 ⟨0,78571429,18857143,2571429,0,0,78571428,18857142,2571428,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 124 ⟨0,76000000,24000000,0,0,0,76000000,24000000,0,0⟩ = true)
    : tested E T true 124 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 124 (Count.a4 124)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 124 (Count.a4 124)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 124)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 124)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 124 (Count.b4 124)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 124 (Count.b4 124)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 124)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 124)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS125 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 125 ⟨28532829,35666037,22291273,9288031,4221832,28532828,35666036,22291272,9288030,4221831⟩ = true)
    (ha5 : Ultra.pointCheck E T 125 ⟨28659655,35824569,22390356,9329315,2915411,28659654,35824568,22390355,9329314,2915410⟩ = true)
    (ha3 : Ultra.pointCheck E T 125 ⟨27860697,34825871,21766170,15547264,0,27860696,34825870,21766169,15547263,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 125 ⟨23076924,28846154,48076924,0,0,23076923,28846153,48076923,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 125 ⟨0,78106509,19526628,1627219,739645,0,78106508,19526627,1627218,739644⟩ = true)
    (hb5 : Ultra.pointCheck E T 125 ⟨0,78167111,19541778,1628482,508901,0,78167110,19541777,1628481,508900⟩ = true)
    (hb3 : Ultra.pointCheck E T 125 ⟨0,77777778,19444445,2777778,0,0,77777777,19444444,2777777,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 125 ⟨0,75000000,25000000,0,0,0,75000000,25000000,0,0⟩ = true)
    : tested E T true 125 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 125 (Count.a4 125)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 125 (Count.a4 125)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 125)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 125)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 125 (Count.b4 125)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 125 (Count.b4 125)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 125)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 125)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS126 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 126 ⟨28244523,35588099,22420502,9416611,4330267,28244522,35588098,22420501,9416610,4330266⟩ = true)
    (ha5 : Ultra.pointCheck E T 126 ⟨28374926,35752406,22524016,9460087,2979928,28374925,35752405,22524015,9460086,2979927⟩ = true)
    (ha3 : Ultra.pointCheck E T 126 ⟨27558681,34723939,21876081,15841301,0,27558680,34723938,21876080,15841300,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 126 ⟨22699387,28601227,48699387,0,0,22699386,28601226,48699386,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 126 ⟨0,77345779,20109903,1742859,801461,0,77345778,20109902,1742858,801460⟩ = true)
    (hb5 : Ultra.pointCheck E T 126 ⟨0,77411625,20127023,1744342,549468,0,77411624,20127022,1744341,549467⟩ = true)
    (hb3 : Ultra.pointCheck E T 126 ⟨0,76991151,20017700,2991151,0,0,76991150,20017699,2991150,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 126 ⟨0,74000000,26000000,0,0,0,74000000,26000000,0,0⟩ = true)
    : tested E T true 126 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 126 (Count.a4 126)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 126 (Count.a4 126)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 126)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 126)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 126 (Count.b4 126)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 126 (Count.b4 126)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 126)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 126)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS127 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 127 ⟨27959002,35507933,22547537,9545124,4440406,27959001,35507932,22547536,9545123,4440405⟩ = true)
    (ha5 : Ultra.pointCheck E T 127 ⟨28093042,35678163,22655634,9590885,3045106,28093041,35678162,22655633,9590884,3045105⟩ = true)
    (ha3 : Ultra.pointCheck E T 127 ⟨27259334,34619355,21983290,16138023,0,27259333,34619354,21983289,16138022,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 127 ⟨22324160,28351682,49324160,0,0,22324159,28351681,49324159,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 127 ⟨0,76592880,20680078,1861207,865837,0,76592879,20680077,1861206,865836⟩ = true)
    (hb5 : Ultra.pointCheck E T 127 ⟨0,76664205,20699336,1862941,591484,0,76664204,20699335,1862940,591483⟩ = true)
    (hb3 : Ultra.pointCheck E T 127 ⟨0,76211454,20577093,3211454,0,0,76211453,20577092,3211453,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 127 ⟨0,73000000,27000000,0,0,0,73000000,27000000,0,0⟩ = true)
    : tested E T true 127 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 127 (Count.a4 127)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 127 (Count.a4 127)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 127)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 127)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 127 (Count.b4 127)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 127 (Count.b4 127)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 127)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 127)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS128 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 128 ⟨27676238,35425585,22672375,9673547,4552258,27676237,35425584,22672374,9673546,4552257⟩ = true)
    (ha5 : Ultra.pointCheck E T 128 ⟨27813975,35601888,22785209,9721689,3110941,27813974,35601887,22785208,9721688,3110940⟩ = true)
    (ha3 : Ultra.pointCheck E T 128 ⟨26962629,34512165,22087786,16437422,0,26962628,34512164,22087785,16437421,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 128 ⟨21951220,28097561,49951220,0,0,21951219,28097560,49951219,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 128 ⟨0,75847710,21237359,1982154,932779,0,75847709,21237358,1982153,932778⟩ = true)
    (hb5 : Ultra.pointCheck E T 128 ⟨0,75924751,21258931,1984167,634934,0,75924750,21258930,1984166,634933⟩ = true)
    (hb3 : Ultra.pointCheck E T 128 ⟨0,75438597,21122808,3438597,0,0,75438596,21122807,3438596,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 128 ⟨0,72000000,28000000,0,0,0,72000000,28000000,0,0⟩ = true)
    : tested E T true 128 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 128 (Count.a4 128)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 128 (Count.a4 128)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 128)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 128)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 128 (Count.b4 128)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 128 (Count.b4 128)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 128)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 128)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS129 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 129 ⟨27396204,35341103,22795012,9801855,4665828,27396203,35341102,22795011,9801854,4665827⟩ = true)
    (ha5 : Ultra.pointCheck E T 129 ⟨27537698,35523631,22912742,9852479,3177425,27537697,35523630,22912741,9852478,3177424⟩ = true)
    (ha3 : Ultra.pointCheck E T 129 ⟨26668539,34402415,22189558,16739491,0,26668538,34402414,22189557,16739490,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 129 ⟨21580548,27838906,50580548,0,0,21580547,27838905,50580547,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 129 ⟨0,75110171,21781950,2105589,1002292,0,75110170,21781949,2105588,1002291⟩ = true)
    (hb5 : Ultra.pointCheck E T 129 ⟨0,75193167,21806019,2107916,679803,0,75193166,21806018,2107915,679802⟩ = true)
    (hb3 : Ultra.pointCheck E T 129 ⟨0,74672490,21655022,3672490,0,0,74672489,21655021,3672489,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 129 ⟨0,71000000,29000000,0,0,0,71000000,29000000,0,0⟩ = true)
    : tested E T true 129 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 129 (Count.a4 129)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 129 (Count.a4 129)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 129)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 129)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 129 (Count.b4 129)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 129 (Count.b4 129)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 129)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 129)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS130 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 130 ⟨27118872,35254533,22915447,9930027,4781124,27118871,35254532,22915446,9930026,4781123⟩ = true)
    (ha5 : Ultra.pointCheck E T 130 ⟨27264183,35443438,23038235,9983235,3244552,27264182,35443437,23038234,9983234,3244551⟩ = true)
    (ha3 : Ultra.pointCheck E T 130 ⟨26377037,34290148,22288596,17044221,0,26377036,34290147,22288595,17044220,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 130 ⟨21212122,27575758,51212122,0,0,21212121,27575757,51212121,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 130 ⟨0,74380166,22314050,2231405,1074381,0,74380165,22314049,2231404,1074380⟩ = true)
    (hb5 : Ultra.pointCheck E T 130 ⟨0,74469355,22340807,2234081,726077,0,74469354,22340806,2234080,726076⟩ = true)
    (hb3 : Ultra.pointCheck E T 130 ⟨0,73913044,22173914,3913044,0,0,73913043,22173913,3913043,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 130 ⟨0,70000000,30000000,0,0,0,70000000,30000000,0,0⟩ = true)
    : tested E T true 130 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 130 (Count.a4 130)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 130 (Count.a4 130)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 130)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 130)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 130 (Count.b4 130)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 130 (Count.b4 130)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 130)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 130)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS131 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 131 ⟨26844213,35165919,23033677,10058039,4898153,26844212,35165918,23033676,10058038,4898152⟩ = true)
    (ha5 : Ultra.pointCheck E T 131 ⟨26993402,35361357,23161689,10113938,3312315,26993401,35361356,23161688,10113937,3312314⟩ = true)
    (ha3 : Ultra.pointCheck E T 131 ⟨26088098,34175408,22384893,17351603,0,26088097,34175407,22384892,17351602,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 131 ⟨20845922,27308158,51845922,0,0,20845921,27308157,51845921,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 131 ⟨0,73657598,22833856,2359499,1149050,0,73657597,22833855,2359498,1149049⟩ = true)
    (hb5 : Ultra.pointCheck E T 131 ⟨0,73753222,22863499,2362562,773739,0,73753221,22863498,2362561,773738⟩ = true)
    (hb3 : Ultra.pointCheck E T 131 ⟨0,73160174,22679654,4160174,0,0,73160173,22679653,4160173,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 131 ⟨0,69000000,31000000,0,0,0,69000000,31000000,0,0⟩ = true)
    : tested E T true 131 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 131 (Count.a4 131)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 131 (Count.a4 131)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 131)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 131)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 131 (Count.b4 131)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 131 (Count.b4 131)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 131)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 131)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS132 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 132 ⟨26572202,35075307,23149703,10185869,5016921,26572201,35075306,23149702,10185868,5016920⟩ = true)
    (ha5 : Ultra.pointCheck E T 132 ⟨26725329,35277434,23283107,10244567,3380708,26725328,35277433,23283106,10244566,3380707⟩ = true)
    (ha3 : Ultra.pointCheck E T 132 ⟨25801696,34058239,22478438,17661630,0,25801695,34058238,22478437,17661629,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 132 ⟨20481928,27036145,52481928,0,0,20481927,27036144,52481927,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 132 ⟨0,72942372,23341560,2489767,1226303,0,72942371,23341559,2489766,1226302⟩ = true)
    (hb5 : Ultra.pointCheck E T 132 ⟨0,73044673,23374296,2493259,822776,0,73044672,23374295,2493258,822775⟩ = true)
    (hb3 : Ultra.pointCheck E T 132 ⟨0,72413794,23172414,4413794,0,0,72413793,23172413,4413793,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 132 ⟨0,68000000,32000000,0,0,0,68000000,32000000,0,0⟩ = true)
    : tested E T true 132 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 132 (Count.a4 132)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 132 (Count.a4 132)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 132)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 132)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 132 (Count.b4 132)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 132 (Count.b4 132)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 132)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 132)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS133 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 133 ⟨26302812,34982740,23263522,10313495,5137434,26302811,34982739,23263521,10313494,5137433⟩ = true)
    (ha5 : Ultra.pointCheck E T 133 ⟨26459936,35191715,23402491,10375105,3449723,26459935,35191714,23402490,10375104,3449722⟩ = true)
    (ha3 : Ultra.pointCheck E T 133 ⟨25517806,33938681,22569223,17974292,0,25517805,33938680,22569222,17974291,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 133 ⟨20120121,26759760,53120121,0,0,20120120,26759759,53120120,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 133 ⟨0,72234397,23837351,2622109,1306144,0,72234396,23837350,2622108,1306143⟩ = true)
    (hb5 : Ultra.pointCheck E T 133 ⟨0,72343617,23873394,2626074,873170,0,72343616,23873393,2626073,873169⟩ = true)
    (hb3 : Ultra.pointCheck E T 133 ⟨0,71673820,23652361,4673820,0,0,71673819,23652360,4673819,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 133 ⟨0,67000000,33000000,0,0,0,67000000,33000000,0,0⟩ = true)
    : tested E T true 133 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 133 (Count.a4 133)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 133 (Count.a4 133)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 133)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 133)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 133 (Count.b4 133)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 133 (Count.b4 133)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 133)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 133)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS134 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 134 ⟨26036015,34888260,23375135,10440894,5259699,26036014,34888259,23375134,10440893,5259698⟩ = true)
    (ha5 : Ultra.pointCheck E T 134 ⟨26197198,35104245,23519844,10505531,3519353,26197197,35104244,23519843,10505530,3519352⟩ = true)
    (ha3 : Ultra.pointCheck E T 134 ⟨25236402,33816778,22657242,18289581,0,25236401,33816777,22657241,18289580,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 134 ⟨19760480,26479042,53760480,0,0,19760479,26479041,53760479,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 134 ⟨0,71533580,24321418,2756428,1388577,0,71533579,24321417,2756427,1388576⟩ = true)
    (hb5 : Ultra.pointCheck E T 134 ⟨0,71649963,24360988,2760912,924906,0,71649962,24360987,2760911,924905⟩ = true)
    (hb3 : Ultra.pointCheck E T 134 ⟨0,70940171,24119659,4940171,0,0,70940170,24119658,4940170,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 134 ⟨0,66000000,34000000,0,0,0,66000000,34000000,0,0⟩ = true)
    : tested E T true 134 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 134 (Count.a4 134)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 134 (Count.a4 134)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 134)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 134)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 134 (Count.b4 134)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 134 (Count.b4 134)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 134)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 134)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS135 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 135 ⟨25771786,34791912,23484540,10568043,5383721,25771785,34791911,23484539,10568042,5383720⟩ = true)
    (ha5 : Ultra.pointCheck E T 135 ⟨25937087,35015068,23635171,10635827,3589592,25937086,35015067,23635170,10635826,3589591⟩ = true)
    (ha3 : Ultra.pointCheck E T 135 ⟨24957459,33692570,22742485,18607488,0,24957458,33692569,22742484,18607487,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 135 ⟨19402986,26194030,54402986,0,0,19402985,26194029,54402985,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 135 ⟨0,70839831,24793941,2892627,1473603,0,70839830,24793940,2892626,1473602⟩ = true)
    (hb5 : Ultra.pointCheck E T 135 ⟨0,70963622,24837268,2897682,977968,0,70963621,24837267,2897681,977967⟩ = true)
    (hb3 : Ultra.pointCheck E T 135 ⟨0,70212766,24574469,5212766,0,0,70212765,24574468,5212765,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 135 ⟨0,65000000,35000000,0,0,0,65000000,35000000,0,0⟩ = true)
    : tested E T true 135 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 135 (Count.a4 135)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 135 (Count.a4 135)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 135)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 135)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 135 (Count.b4 135)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 135 (Count.b4 135)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 135)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 135)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS136 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 136 ⟨25510099,34693735,23591740,10694922,5509506,25510098,34693734,23591739,10694921,5509505⟩ = true)
    (ha5 : Ultra.pointCheck E T 136 ⟨25679579,34924227,23748474,10765975,3660432,25679578,34924226,23748473,10765974,3660431⟩ = true)
    (ha3 : Ultra.pointCheck E T 136 ⟨24680954,33566097,22824946,18928004,0,24680953,33566096,22824945,18928003,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 136 ⟨19047620,25904762,55047620,0,0,19047619,25904761,55047619,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 136 ⟨0,70153062,25255103,3030613,1561225,0,70153061,25255102,3030612,1561224⟩ = true)
    (hb5 : Ultra.pointCheck E T 136 ⟨0,70284506,25302422,3036291,1032339,0,70284505,25302421,3036290,1032338⟩ = true)
    (hb3 : Ultra.pointCheck E T 136 ⟨0,69491526,25016950,5491526,0,0,69491525,25016949,5491525,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 136 ⟨0,64000000,36000000,0,0,0,64000000,36000000,0,0⟩ = true)
    : tested E T true 136 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 136 (Count.a4 136)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 136 (Count.a4 136)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 136)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 136)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 136 (Count.b4 136)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 136 (Count.b4 136)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 136)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 136)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS137 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 137 ⟨25250928,34593772,23696734,10821509,5637060,25250927,34593771,23696733,10821508,5637059⟩ = true)
    (ha5 : Ultra.pointCheck E T 137 ⟨25424646,34831765,23859759,10895957,3731866,25424645,34831764,23859758,10895956,3731865⟩ = true)
    (ha3 : Ultra.pointCheck E T 137 ⟨24406861,33437400,22904619,19251122,0,24406860,33437399,22904618,19251121,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 137 ⟨18694363,25611276,55694363,0,0,18694362,25611275,55694362,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 137 ⟨0,69473184,25705078,3170293,1651446,0,69473183,25705077,3170292,1651445⟩ = true)
    (hb5 : Ultra.pointCheck E T 137 ⟨0,69612528,25756636,3176652,1088004,0,69612527,25756635,3176651,1088003⟩ = true)
    (hb3 : Ultra.pointCheck E T 137 ⟨0,68776372,25447258,5776372,0,0,68776371,25447257,5776371,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 137 ⟨0,63000000,37000000,0,0,0,63000000,37000000,0,0⟩ = true)
    : tested E T true 137 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 137 (Count.a4 137)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 137 (Count.a4 137)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 137)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 137)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 137 (Count.b4 137)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 137 (Count.b4 137)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 137)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 137)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS138 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 138 ⟨24994248,34492062,23799523,10947781,5766389,24994247,34492061,23799522,10947780,5766388⟩ = true)
    (ha5 : Ultra.pointCheck E T 138 ⟨25172265,34737725,23969030,11025754,3803886,25172264,34737724,23969029,11025753,3803885⟩ = true)
    (ha3 : Ultra.pointCheck E T 138 ⟨24135157,33306517,22981497,19576831,0,24135156,33306516,22981496,19576830,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 138 ⟨18343196,25313610,56343196,0,0,18343195,25313609,56343195,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 138 ⟨0,68800113,26144043,3311579,1744267,0,68800112,26144042,3311578,1744266⟩ = true)
    (hb5 : Ultra.pointCheck E T 138 ⟨0,68947604,26200090,3318678,1144944,0,68947603,26200089,3318677,1144943⟩ = true)
    (hb3 : Ultra.pointCheck E T 138 ⟨0,68067227,25865547,6067227,0,0,68067226,25865546,6067226,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 138 ⟨0,62000000,38000000,0,0,0,62000000,38000000,0,0⟩ = true)
    : tested E T true 138 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 138 (Count.a4 138)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 138 (Count.a4 138)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 138)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 138)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 138 (Count.b4 138)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 138 (Count.b4 138)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 138)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 138)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS139 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 139 ⟨24740033,34388646,23900109,11073717,5897497,24740032,34388645,23900108,11073716,5897496⟩ = true)
    (ha5 : Ultra.pointCheck E T 139 ⟨24922408,34642147,24076293,11155349,3876484,24922407,34642146,24076292,11155348,3876483⟩ = true)
    (ha3 : Ultra.pointCheck E T 139 ⟨23865818,33173487,23055574,19905123,0,23865817,33173486,23055573,19905122,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 139 ⟨17994101,25011800,56994101,0,0,17994100,25011799,56994100,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 139 ⟨0,68133762,26572167,3454382,1839690,0,68133761,26572166,3454381,1839689⟩ = true)
    (hb5 : Ultra.pointCheck E T 139 ⟨0,68289648,26632963,3462286,1203145,0,68289647,26632962,3462285,1203144⟩ = true)
    (hb3 : Ultra.pointCheck E T 139 ⟨0,67364017,26271967,6364017,0,0,67364016,26271966,6364016,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 139 ⟨0,61000000,39000000,0,0,0,61000000,39000000,0,0⟩ = true)
    : tested E T true 139 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 139 (Count.a4 139)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 139 (Count.a4 139)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 139)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 139)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 139 (Count.b4 139)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 139 (Count.b4 139)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 139)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 139)) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS140 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 140 ⟨24488259,34283562,23998494,11199297,6030391,24488258,34283561,23998493,11199296,6030390⟩ = true)
    (ha5 : Ultra.pointCheck E T 140 ⟨24675053,34545073,24181552,11284724,3949654,24675052,34545072,24181551,11284723,3949653⟩ = true)
    (ha3 : Ultra.pointCheck E T 140 ⟨23598821,33038349,23126844,20235989,0,23598820,33038348,23126843,20235988,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 140 ⟨17647059,24705883,57647059,0,0,17647058,24705882,57647058,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 140 ⟨0,67474049,26989620,3598616,1937717,0,67474048,26989619,3598615,1937716⟩ = true)
    (hb5 : Ultra.pointCheck E T 140 ⟨0,67638578,27055432,3607391,1262587,0,67638577,27055431,3607390,1262586⟩ = true)
    (hb3 : Ultra.pointCheck E T 140 ⟨0,66666667,26666667,6666667,0,0,66666666,26666666,6666666,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 140 ⟨0,60000000,40000000,0,0,0,60000000,40000000,0,0⟩ = true)
    : tested E T true 140 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 140 (Count.a4 140)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 140 (Count.a4 140)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 140)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 140)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift4 140 (Count.b4 140)) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 140 (Count.b4 140)) hb5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b3 140)) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.b2 140)) hb2 (by decide +kernel) (by rfl)) ?_
  simp


end Reservations.Exterior.CertKernel.Mixed
