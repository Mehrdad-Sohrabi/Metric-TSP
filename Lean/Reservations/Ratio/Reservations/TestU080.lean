import Reservations.UltraPairing

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericU080 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 80 ⟨44996401,35997121,14398849,3839693,767939,44996400,35997120,14398848,3839692,767938⟩ = true)
    (ha3 : Ultra.pointCheck E T 80 ⟨44715448,35772358,14308944,5203253,0,44715447,35772357,14308943,5203252,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 80 ⟨42857143,34285715,22857143,0,0,42857142,34285714,22857142,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 80 ⟨20000000,80000000,0,0,0,20000000,80000000,0,0,0⟩ = true)
    : core E T 80 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 80) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 80) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 80) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 80) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU081 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 81 ⟨44552169,36087257,14615340,3946142,799094,44552168,36087256,14615339,3946141,799093⟩ = true)
    (ha3 : Ultra.pointCheck E T 81 ⟨44259860,35850487,14519448,5370207,0,44259859,35850486,14519447,5370206,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 81 ⟨42348755,34302492,23348755,0,0,42348754,34302491,23348754,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 81 ⟨19000000,81000000,0,0,0,19000000,81000000,0,0,0⟩ = true)
    : core E T 81 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 81) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 81) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 81) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 81) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU082 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 82 ⟨44112463,36172220,14830610,4053701,831009,44112462,36172219,14830609,4053700,831008⟩ = true)
    (ha3 : Ultra.pointCheck E T 82 ⟨43808529,35922994,14728428,5540051,0,43808528,35922993,14728427,5540050,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 82 ⟨41843972,34312057,23843972,0,0,41843971,34312056,23843971,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 82 ⟨18000000,82000000,0,0,0,18000000,82000000,0,0,0⟩ = true)
    : core E T 82 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 82) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 82) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 82) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 82) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU083 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 83 ⟨43677237,36252107,15044625,4162347,863687,43677236,36252106,15044624,4162346,863686⟩ = true)
    (ha3 : Ultra.pointCheck E T 83 ⟨43361409,35989969,14935838,5712786,0,43361408,35989968,14935837,5712785,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 83 ⟨41342757,34314488,24342757,0,0,41342756,34314487,24342756,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 83 ⟨17000000,83000000,0,0,0,17000000,83000000,0,0,0⟩ = true)
    : core E T 83 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 83) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 83) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 83) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 83) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU084 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 84 ⟨43246448,36327017,15257347,4272058,897132,43246447,36327016,15257346,4272057,897131⟩ = true)
    (ha3 : Ultra.pointCheck E T 84 ⟨42918455,36051503,15141631,5888413,0,42918454,36051502,15141630,5888412,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 84 ⟨40845071,34309860,24845071,0,0,40845070,34309859,24845070,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 84 ⟨16000000,84000000,0,0,0,16000000,84000000,0,0,0⟩ = true)
    : core E T 84 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 84) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 84) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 84) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 84) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU085 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 85 ⟨42820053,36397045,15468745,4382811,931348,42820052,36397044,15468744,4382810,931347⟩ = true)
    (ha3 : Ultra.pointCheck E T 85 ⟨42479625,36107681,15345765,6066931,0,42479624,36107680,15345764,6066930,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 85 ⟨40350878,34298246,25350878,0,0,40350877,34298245,25350877,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 85 ⟨15000000,85000000,0,0,0,15000000,85000000,0,0,0⟩ = true)
    : core E T 85 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 85) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 85) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 85) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 85) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU086 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 86 ⟨42398009,36462288,15678784,4494585,966336,42398008,36462287,15678783,4494584,966335⟩ = true)
    (ha3 : Ultra.pointCheck E T 86 ⟨42044875,36158592,15548195,6248340,0,42044874,36158591,15548194,6248339,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 86 ⟨39860140,34279721,25860140,0,0,39860139,34279720,25860139,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 86 ⟨14000000,86000000,0,0,0,14000000,86000000,0,0,0⟩ = true)
    : core E T 86 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 86) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 86) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 86) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 86) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU087 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 87 ⟨41980273,36522838,15887435,4607356,1002100,41980272,36522837,15887434,4607355,1002099⟩ = true)
    (ha3 : Ultra.pointCheck E T 87 ⟨41614161,36204320,15748880,6432641,0,41614160,36204319,15748879,6432640,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 87 ⟨39372823,34254356,26372823,0,0,39372822,34254355,26372822,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 87 ⟨13000000,87000000,0,0,0,13000000,87000000,0,0,0⟩ = true)
    : core E T 87 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 87) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 87) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 87) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 87) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU088 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 88 ⟨41566803,36578787,16094667,4721103,1038643,41566802,36578786,16094666,4721102,1038642⟩ = true)
    (ha3 : Ultra.pointCheck E T 88 ⟨41187442,36244949,15947778,6619833,0,41187441,36244948,15947777,6619832,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 88 ⟨38888889,34222223,26888889,0,0,38888888,34222222,26888888,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 88 ⟨12000000,88000000,0,0,0,12000000,88000000,0,0,0⟩ = true)
    : core E T 88 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 88) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 88) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 88) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 88) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU089 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 89 ⟨41157558,36630227,16300451,4835801,1075966,41157557,36630226,16300450,4835800,1075965⟩ = true)
    (ha3 : Ultra.pointCheck E T 89 ⟨40764676,36280562,16144850,6809913,0,40764675,36280561,16144849,6809912,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 89 ⟨38408305,34183392,27408305,0,0,38408304,34183391,27408304,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 89 ⟨11000000,89000000,0,0,0,11000000,89000000,0,0,0⟩ = true)
    : core E T 89 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 89) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 89) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 89) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 89) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU090 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 90 ⟨40752495,36677246,16504761,4951429,1114072,40752494,36677245,16504760,4951428,1114071⟩ = true)
    (ha3 : Ultra.pointCheck E T 90 ⟨40345822,36311240,16340058,7002882,0,40345821,36311239,16340057,7002881,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 90 ⟨37931035,34137932,27931035,0,0,37931034,34137931,27931034,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 90 ⟨10000000,90000000,0,0,0,10000000,90000000,0,0,0⟩ = true)
    : core E T 90 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 90) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 90) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 90) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 90) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU091 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 91 ⟨40351575,36719933,16707570,5067963,1152962,40351574,36719932,16707569,5067962,1152961⟩ = true)
    (ha3 : Ultra.pointCheck E T 91 ⟨39930838,36337063,16533364,7198738,0,39930837,36337062,16533363,7198737,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 91 ⟨37457045,34085911,28457045,0,0,37457044,34085910,28457044,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 91 ⟨9000000,91000000,0,0,0,9000000,91000000,0,0,0⟩ = true)
    : core E T 91 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 91) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 91) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 91) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 91) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU092 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 92 ⟨39954755,36758375,16908853,5185382,1192638,39954754,36758374,16908852,5185381,1192637⟩ = true)
    (ha3 : Ultra.pointCheck E T 92 ⟨39519684,36358110,16724731,7397477,0,39519683,36358109,16724730,7397476,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 92 ⟨36986302,34027398,28986302,0,0,36986301,34027397,28986301,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 92 ⟨8000000,92000000,0,0,0,8000000,92000000,0,0,0⟩ = true)
    : core E T 92 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 92) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 92) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 92) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 92) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU093 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 93 ⟨39561996,36792657,17108586,5303662,1233102,39561995,36792656,17108585,5303661,1233101⟩ = true)
    (ha3 : Ultra.pointCheck E T 93 ⟨39112321,36374458,16914123,7599099,0,39112320,36374457,16914122,7599098,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 93 ⟨36518772,33962458,29518772,0,0,36518771,33962457,29518771,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 93 ⟨7000000,93000000,0,0,0,7000000,93000000,0,0,0⟩ = true)
    : core E T 93 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 93) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 93) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 93) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 93) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU094 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 94 ⟨39173259,36822863,17306746,5422781,1274354,39173258,36822862,17306745,5422780,1274353⟩ = true)
    (ha3 : Ultra.pointCheck E T 94 ⟨38708708,36386186,17101508,7803601,0,38708707,36386185,17101507,7803600,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 94 ⟨36054422,33891157,30054422,0,0,36054421,33891156,30054421,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 94 ⟨6000000,94000000,0,0,0,6000000,94000000,0,0,0⟩ = true)
    : core E T 94 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 94) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 94) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 94) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 94) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU095 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 95 ⟨38788502,36849077,17503312,5542716,1316395,38788501,36849076,17503311,5542715,1316394⟩ = true)
    (ha3 : Ultra.pointCheck E T 95 ⟨38308807,36393367,17286849,8010979,0,38308806,36393366,17286848,8010978,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 95 ⟨35593221,33813560,30593221,0,0,35593220,33813559,30593220,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 95 ⟨5000000,95000000,0,0,0,5000000,95000000,0,0,0⟩ = true)
    : core E T 95 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 95) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 95) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 95) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 95) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU096 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 96 ⟨38407688,36871380,17698263,5663444,1359227,38407687,36871379,17698262,5663443,1359226⟩ = true)
    (ha3 : Ultra.pointCheck E T 96 ⟨37912579,36396075,17470116,8221232,0,37912578,36396074,17470115,8221231,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 96 ⟨35135136,33729730,31135136,0,0,35135135,33729729,31135135,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 96 ⟨4000000,96000000,0,0,0,4000000,96000000,0,0,0⟩ = true)
    : core E T 96 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 96) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 96) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 96) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 96) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU097 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 97 ⟨38030777,36889853,17891579,5784944,1402849,38030776,36889852,17891578,5784943,1402848⟩ = true)
    (ha3 : Ultra.pointCheck E T 97 ⟨37519985,36394385,17651277,8434354,0,37519984,36394384,17651276,8434353,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 97 ⟨34680135,33639731,31680135,0,0,34680134,33639730,31680134,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 97 ⟨3000000,97000000,0,0,0,3000000,97000000,0,0,0⟩ = true)
    : core E T 97 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 97) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 97) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 97) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 97) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU098 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 98 ⟨37657730,36904575,18083242,5907193,1447263,37657729,36904574,18083241,5907192,1447262⟩ = true)
    (ha3 : Ultra.pointCheck E T 98 ⟨37130988,36388369,17830301,8650344,0,37130987,36388368,17830300,8650343,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 98 ⟨34228188,33543625,32228188,0,0,34228187,33543624,32228187,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 98 ⟨2000000,98000000,0,0,0,2000000,98000000,0,0,0⟩ = true)
    : core E T 98 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 98) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 98) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 98) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 98) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU099 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 99 ⟨37288509,36915624,18273234,6030168,1492467,37288508,36915623,18273233,6030167,1492466⟩ = true)
    (ha3 : Ultra.pointCheck E T 99 ⟨36745551,36378096,18007158,8869197,0,36745550,36378095,18007157,8869196,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 99 ⟨33779265,33441472,32779265,0,0,33779264,33441471,32779264,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 99 ⟨1000000,99000000,0,0,0,1000000,99000000,0,0,0⟩ = true)
    : core E T 99 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 99) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 99) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 99) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 99) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU100 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 100 ⟨36923077,36923077,18461539,6153847,1538462,36923076,36923076,18461538,6153846,1538461⟩ = true)
    (ha3 : Ultra.pointCheck E T 100 ⟨36363637,36363637,18181819,9090910,0,36363636,36363636,18181818,9090909,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 100 ⟨33333334,33333334,33333334,0,0,33333333,33333333,33333333,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    (hb3 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 100 ⟨0,100000000,0,0,0,0,100000000,0,0,0⟩ = true)
    : core E T 100 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 100) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 100) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 100) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 100) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 100) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 100) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU101 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 101 ⟨36561396,36927010,18648140,6278208,1585248,36561395,36927009,18648139,6278207,1585247⟩ = true)
    (ha3 : Ultra.pointCheck E T 101 ⟨35985209,36345061,18354256,9315477,0,35985208,36345060,18354255,9315476,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 101 ⟨32890366,33219270,33890366,0,0,32890365,33219269,33890365,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 101 ⟨0,99005809,990059,3301,834,0,99005808,990058,3300,833⟩ = true)
    (hb3 : Ultra.pointCheck E T 101 ⟨0,99004976,990050,4976,0,0,99004975,990049,4975,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 101 ⟨0,99000000,1000000,0,0,0,99000000,1000000,0,0⟩ = true)
    : core E T 101 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 101) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 101) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 101) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 101) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 101) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 101) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU102 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 102 ⟨36203429,36927497,18833024,6403228,1632824,36203428,36927496,18833023,6403227,1632823⟩ = true)
    (ha3 : Ultra.pointCheck E T 102 ⟨35610230,36322435,18524442,9542895,0,35610229,36322434,18524441,9542894,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 102 ⟨32450332,33099338,34450332,0,0,32450331,33099337,34450331,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 102 ⟨0,98023135,1960463,13070,3333,0,98023134,1960462,13069,3332⟩ = true)
    (hb3 : Ultra.pointCheck E T 102 ⟨0,98019802,1960397,19802,0,0,98019801,1960396,19801,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 102 ⟨0,98000000,2000000,0,0,0,98000000,2000000,0,0⟩ = true)
    : core E T 102 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 102) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 102) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 102) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 102) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 102) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 102) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU103 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 103 ⟨35849138,36924612,19016176,6528887,1681189,35849137,36924611,19016175,6528886,1681188⟩ = true)
    (ha3 : Ultra.pointCheck E T 103 ⟨35238666,36295826,18692351,9773158,0,35238665,36295825,18692350,9773157,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 103 ⟨32013202,32973598,35013202,0,0,32013201,32973597,35013201,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 103 ⟨0,97051833,2911555,29116,7498,0,97051832,2911554,29115,7497⟩ = true)
    (hb3 : Ultra.pointCheck E T 103 ⟨0,97044335,2911331,44335,0,0,97044334,2911330,44334,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 103 ⟨0,97000000,3000000,0,0,0,97000000,3000000,0,0⟩ = true)
    : core E T 103 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 103) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 103) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 103) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 103) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 103) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 103) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU104 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 104 ⟨35498488,36918427,19197582,6655162,1730343,35498487,36918426,19197581,6655161,1730342⟩ = true)
    (ha3 : Ultra.pointCheck E T 104 ⟨34870482,36265301,18857957,10006263,0,34870481,36265300,18857956,10006262,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 104 ⟨31578948,32842106,35578948,0,0,31578947,32842105,35578947,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 104 ⟨0,96091757,3843671,51249,13325,0,96091756,3843670,51248,13324⟩ = true)
    (hb3 : Ultra.pointCheck E T 104 ⟨0,96078432,3843138,78432,0,0,96078431,3843137,78431,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 104 ⟨0,96000000,4000000,0,0,0,96000000,4000000,0,0⟩ = true)
    : core E T 104 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 104) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 104) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 104) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 104) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 104) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 104) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU105 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 105 ⟨35151441,36909013,19377232,6782032,1780284,35151440,36909012,19377231,6782031,1780283⟩ = true)
    (ha3 : Ultra.pointCheck E T 105 ⟨34505641,36230923,19021235,10242204,0,34505640,36230922,19021234,10242203,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 105 ⟨31147541,32704919,36147541,0,0,31147540,32704918,36147540,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 105 ⟨0,95142764,4757139,79286,20813,0,95142763,4757138,79285,20812⟩ = true)
    (hb3 : Ultra.pointCheck E T 105 ⟨0,95121952,4756098,121952,0,0,95121951,4756097,121951,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 105 ⟨0,95000000,5000000,0,0,0,95000000,5000000,0,0⟩ = true)
    : core E T 105 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 105) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 105) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 105) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 105) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 105) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 105) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU106 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 106 ⟨34807963,36896441,19555114,6909474,1831011,34807962,36896440,19555113,6909473,1831010⟩ = true)
    (ha3 : Ultra.pointCheck E T 106 ⟨34144110,36192756,19182161,10480975,0,34144109,36192755,19182160,10480974,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 106 ⟨30718955,32562092,36718955,0,0,30718954,32562091,36718954,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 106 ⟨0,94204715,5652283,113046,29958,0,94204714,5652282,113045,29957⟩ = true)
    (hb3 : Ultra.pointCheck E T 106 ⟨0,94174758,5650486,174758,0,0,94174757,5650485,174757,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 106 ⟨0,94000000,6000000,0,0,0,94000000,6000000,0,0⟩ = true)
    : core E T 106 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 106) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 106) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 106) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 106) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 106) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 106) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU107 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 107 ⟨34468017,36880778,19731217,7037468,1882523,34468016,36880777,19731216,7037467,1882522⟩ = true)
    (ha3 : Ultra.pointCheck E T 107 ⟨33785854,36150864,19340712,10722571,0,33785853,36150863,19340711,10722570,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 107 ⟨30293160,32413681,37293160,0,0,30293159,32413680,37293159,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 107 ⟨0,93277470,6529423,152354,40755,0,93277469,6529422,152353,40754⟩ = true)
    (hb3 : Ultra.pointCheck E T 107 ⟨0,93236715,6526571,236715,0,0,93236714,6526570,236714,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 107 ⟨0,93000000,7000000,0,0,0,93000000,7000000,0,0⟩ = true)
    : core E T 107 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 107) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 107) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 107) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 107) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 107) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 107) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU108 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 108 ⟨34131568,36862094,19905531,7165991,1934818,34131567,36862093,19905530,7165990,1934817⟩ = true)
    (ha3 : Ultra.pointCheck E T 108 ⟨33430840,36105308,19496866,10966988,0,33430839,36105307,19496865,10966987,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 108 ⟨29870130,32259741,37870130,0,0,29870129,32259740,37870129,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 108 ⟨0,92360893,7388872,197037,53200,0,92360892,7388871,197036,53199⟩ = true)
    (hb3 : Ultra.pointCheck E T 108 ⟨0,92307693,7384616,307693,0,0,92307692,7384615,307692,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 108 ⟨0,92000000,8000000,0,0,0,92000000,8000000,0,0⟩ = true)
    : core E T 108 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 108) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 108) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 108) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 108) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 108) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 108) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU109 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 109 ⟨33798582,36840454,20078048,7295024,1987894,33798581,36840453,20078047,7295023,1987893⟩ = true)
    (ha3 : Ultra.pointCheck E T 109 ⟨33079035,36056148,19650601,11214218,0,33079034,36056147,19650600,11214217,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 109 ⟨29449839,32100324,38449839,0,0,29449838,32100323,38449838,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 109 ⟨0,91454848,8230937,246929,67288,0,91454847,8230936,246928,67287⟩ = true)
    (hb3 : Ultra.pointCheck E T 109 ⟨0,91387560,8224881,387560,0,0,91387559,8224880,387559,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 109 ⟨0,91000000,9000000,0,0,0,91000000,9000000,0,0⟩ = true)
    : core E T 109 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 109) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 109) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 109) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 109) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 109) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 109) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU110 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 110 ⟨33469023,36815925,20248759,7424545,2041750,33469022,36815924,20248758,7424544,2041749⟩ = true)
    (ha3 : Ultra.pointCheck E T 110 ⟨32730405,36003446,19801895,11464255,0,32730404,36003445,19801894,11464254,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 110 ⟨29032259,31935484,39032259,0,0,29032258,31935483,39032258,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 110 ⟨0,90559204,9055921,301865,83013,0,90559203,9055920,301864,83012⟩ = true)
    (hb3 : Ultra.pointCheck E T 110 ⟨0,90476191,9047620,476191,0,0,90476190,9047619,476190,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 110 ⟨0,90000000,10000000,0,0,0,90000000,10000000,0,0⟩ = true)
    : core E T 110 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 110) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 110) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 110) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 110) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 110) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 110) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU111 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 111 ⟨33142857,36788571,20417657,7554534,2096383,33142856,36788570,20417656,7554533,2096382⟩ = true)
    (ha3 : Ultra.pointCheck E T 111 ⟨32384918,35947259,19950729,11717095,0,32384917,35947258,19950728,11717094,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 111 ⟨28617364,31765274,39617364,0,0,28617363,31765273,39617363,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 111 ⟨0,89673828,9864121,361685,100368,0,89673827,9864120,361684,100367⟩ = true)
    (hb3 : Ultra.pointCheck E T 111 ⟨0,89573460,9853081,573460,0,0,89573459,9853080,573459,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 111 ⟨0,89000000,11000000,0,0,0,89000000,11000000,0,0⟩ = true)
    : core E T 111 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 111) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 111) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 111) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 111) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 111) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 111) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU112 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 112 ⟨32820050,36758456,20584736,7684968,2151791,32820049,36758455,20584735,7684967,2151790⟩ = true)
    (ha3 : Ultra.pointCheck E T 112 ⟨32042542,35887647,20097083,11972730,0,32042541,35887646,20097082,11972729,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 112 ⟨28205129,31589744,40205129,0,0,28205128,31589743,40205128,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 112 ⟨0,88798591,10655831,426234,119346,0,88798590,10655830,426233,119345⟩ = true)
    (hb3 : Ultra.pointCheck E T 112 ⟨0,88679246,10641510,679246,0,0,88679245,10641509,679245,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 112 ⟨0,88000000,12000000,0,0,0,88000000,12000000,0,0⟩ = true)
    : core E T 112 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 112) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 112) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 112) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 112) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 112) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 112) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU113 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 113 ⟨32500569,36725643,20749989,7815829,2207972,32500568,36725642,20749988,7815828,2207971⟩ = true)
    (ha3 : Ultra.pointCheck E T 113 ⟨31703245,35824666,20240937,12231154,0,31703244,35824665,20240936,12231153,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 113 ⟨27795528,31408946,40795528,0,0,27795527,31408945,40795527,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 113 ⟨0,87933366,11431338,495358,139939,0,87933365,11431337,495357,139938⟩ = true)
    (hb3 : Ultra.pointCheck E T 113 ⟨0,87793428,11413146,793428,0,0,87793427,11413145,793427,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 113 ⟨0,87000000,13000000,0,0,0,87000000,13000000,0,0⟩ = true)
    : core E T 113 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 113) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 113) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 113) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 113) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 113) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 113) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU114 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 114 ⟨32184380,36690193,20913410,7947096,2264923,32184379,36690192,20913409,7947095,2264922⟩ = true)
    (ha3 : Ultra.pointCheck E T 114 ⟨31366994,35758373,20382273,12492361,0,31366993,35758372,20382272,12492360,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 114 ⟨27388536,31222930,41388536,0,0,27388535,31222929,41388535,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 114 ⟨0,87078028,12190924,568910,162140,0,87078027,12190923,568909,162139⟩ = true)
    (hb3 : Ultra.pointCheck E T 114 ⟨0,86915888,12168225,915888,0,0,86915887,12168224,915887,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 114 ⟨0,86000000,14000000,0,0,0,86000000,14000000,0,0⟩ = true)
    : core E T 114 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 114) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 114) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 114) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 114) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 114) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 114) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU115 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 115 ⟨31871450,36652167,21074996,8078749,2322641,31871449,36652166,21074995,8078748,2322640⟩ = true)
    (ha3 : Ultra.pointCheck E T 115 ⟨31033760,35688824,20521074,12756344,0,31033759,35688823,20521073,12756343,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 115 ⟨26984127,31031747,41984127,0,0,26984126,31031746,41984126,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 115 ⟨0,86232451,12934868,646744,185939,0,86232450,12934867,646743,185938⟩ = true)
    (hb3 : Ultra.pointCheck E T 115 ⟨0,86046512,12906977,1046512,0,0,86046511,12906976,1046511,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 115 ⟨0,85000000,15000000,0,0,0,85000000,15000000,0,0⟩ = true)
    : core E T 115 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 115) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 115) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 115) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 115) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 115) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 115) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU116 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 116 ⟨31561745,36611624,21234742,8210767,2381123,31561744,36611623,21234741,8210766,2381122⟩ = true)
    (ha3 : Ultra.pointCheck E T 116 ⟨30703511,35616073,20657323,13023095,0,30703510,35616072,20657322,13023094,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 116 ⟨26582279,30835444,42582279,0,0,26582278,30835443,42582278,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 116 ⟨0,85396514,13663443,728717,211328,0,85396513,13663442,728716,211327⟩ = true)
    (hb3 : Ultra.pointCheck E T 116 ⟨0,85185186,13629630,1185186,0,0,85185185,13629629,1185185,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 116 ⟨0,84000000,16000000,0,0,0,84000000,16000000,0,0⟩ = true)
    : core E T 116 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 116) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 116) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 116) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 116) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 116) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 116) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU117 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 117 ⟨31255234,36568624,21392645,8343132,2440366,31255233,36568623,21392644,8343131,2440365⟩ = true)
    (ha3 : Ultra.pointCheck E T 117 ⟨30376217,35540174,20791002,13292608,0,30376216,35540173,20791001,13292607,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 117 ⟨26182966,30634070,43182966,0,0,26182965,30634069,43182965,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 117 ⟨0,84570095,14376917,814692,238298,0,84570094,14376916,814691,238297⟩ = true)
    (hb3 : Ultra.pointCheck E T 117 ⟨0,84331798,14336406,1331798,0,0,84331797,14336405,1331797,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 117 ⟨0,83000000,17000000,0,0,0,83000000,17000000,0,0⟩ = true)
    : core E T 117 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 117) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 117) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 117) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 117) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 117) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 117) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU118 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 118 ⟨30951885,36523224,21548702,8475823,2500368,30951884,36523223,21548701,8475822,2500367⟩ = true)
    (ha3 : Ultra.pointCheck E T 118 ⟨30051848,35461181,20922097,13564876,0,30051847,35461180,20922096,13564875,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 118 ⟨25786164,30427673,43786164,0,0,25786163,30427672,43786163,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 118 ⟨0,83753076,15075554,904534,266838,0,83753075,15075553,904533,266837⟩ = true)
    (hb3 : Ultra.pointCheck E T 118 ⟨0,83486239,15027523,1486239,0,0,83486238,15027522,1486238,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 118 ⟨0,82000000,18000000,0,0,0,82000000,18000000,0,0⟩ = true)
    : core E T 118 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 118) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 118) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 118) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 118) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 118) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 118) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU119 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 119 ⟨30651664,36475481,21702911,8608822,2561125,30651663,36475480,21702910,8608821,2561124⟩ = true)
    (ha3 : Ultra.pointCheck E T 119 ⟨29730374,35379145,21050591,13839892,0,29730373,35379144,21050590,13839891,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 119 ⟨25391850,30216301,44391850,0,0,25391849,30216300,44391849,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 119 ⟨0,82945340,15759615,998109,296938,0,82945339,15759614,998108,296937⟩ = true)
    (hb3 : Ultra.pointCheck E T 119 ⟨0,82648402,15703197,1648402,0,0,82648401,15703196,1648401,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 119 ⟨0,81000000,19000000,0,0,0,81000000,19000000,0,0⟩ = true)
    : core E T 119 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 119) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 119) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 119) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 119) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 119) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 119) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU120 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 120 ⟨30354542,36425450,21855270,8742108,2622633,30354541,36425449,21855269,8742107,2622632⟩ = true)
    (ha3 : Ultra.pointCheck E T 120 ⟨29411765,35294118,21176471,14117648,0,29411764,35294117,21176470,14117647,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 120 ⟨25000000,30000000,45000000,0,0,25000000,30000000,45000000,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 120 ⟨0,82146769,16429354,1095291,328588,0,82146768,16429353,1095290,328587⟩ = true)
    (hb3 : Ultra.pointCheck E T 120 ⟨0,81818182,16363637,1818182,0,0,81818181,16363636,1818181,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 120 ⟨0,80000000,20000000,0,0,0,80000000,20000000,0,0⟩ = true)
    : core E T 120 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 120) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 120) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 120) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 120) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 120) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 120) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU121 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 121 ⟨30060485,36373187,22005778,8875664,2684889,30060484,36373186,22005777,8875663,2684888⟩ = true)
    (ha3 : Ultra.pointCheck E T 121 ⟨29095993,35206151,21299722,14398136,0,29095992,35206150,21299721,14398135,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 121 ⟨24610592,29778817,45610592,0,0,24610591,29778816,45610591,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 121 ⟨0,81357251,17085023,1195952,361776,0,81357250,17085022,1195951,361775⟩ = true)
    (hb3 : Ultra.pointCheck E T 121 ⟨0,80995476,17009050,1995476,0,0,80995475,17009049,1995475,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 121 ⟨0,79000000,21000000,0,0,0,79000000,21000000,0,0⟩ = true)
    : core E T 121 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 121) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 121) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 121) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 121) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 121) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 121) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU122 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 122 ⟨29769463,36318745,22154435,9009470,2747889,29769462,36318744,22154434,9009469,2747888⟩ = true)
    (ha3 : Ultra.pointCheck E T 122 ⟨28783028,35115294,21420330,14681350,0,28783027,35115293,21420329,14681349,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 122 ⟨24223603,29552796,46223603,0,0,24223602,29552795,46223602,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 122 ⟨0,80576672,17726868,1299971,396491,0,80576671,17726867,1299970,396490⟩ = true)
    (hb3 : Ultra.pointCheck E T 122 ⟨0,80180181,17639640,2180181,0,0,80180180,17639639,2180180,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 122 ⟨0,78000000,22000000,0,0,0,78000000,22000000,0,0⟩ = true)
    : core E T 122 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 122) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 122) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 122) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 122) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 122) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 122) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU123 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 123 ⟨29481446,36262179,22301240,9143509,2811629,29481445,36262178,22301239,9143508,2811628⟩ = true)
    (ha3 : Ultra.pointCheck E T 123 ⟨28472843,35021596,21538282,14967281,0,28472842,35021595,21538281,14967280,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 123 ⟨23839010,29321982,46839010,0,0,23839009,29321981,46839009,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 123 ⟨0,79804920,18355132,1407227,432723,0,79804919,18355131,1407226,432722⟩ = true)
    (hb3 : Ultra.pointCheck E T 123 ⟨0,79372198,18255606,2372198,0,0,79372197,18255605,2372197,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 123 ⟨0,77000000,23000000,0,0,0,77000000,23000000,0,0⟩ = true)
    : core E T 123 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 123) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 123) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 123) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 123) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 123) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 123) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU124 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 124 ⟨29196402,36203539,22446194,9277761,2876106,29196401,36203538,22446193,9277760,2876105⟩ = true)
    (ha3 : Ultra.pointCheck E T 124 ⟨28165408,34925106,21653566,15255922,0,28165407,34925105,21653565,15255921,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 124 ⟨23456791,29086420,47456791,0,0,23456790,29086419,47456790,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 124 ⟨0,79041886,18970053,1517605,470458,0,79041885,18970052,1517604,470457⟩ = true)
    (hb3 : Ultra.pointCheck E T 124 ⟨0,78571429,18857143,2571429,0,0,78571428,18857142,2571428,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 124 ⟨0,76000000,24000000,0,0,0,76000000,24000000,0,0⟩ = true)
    : core E T 124 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 124) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 124) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 124) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 124) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 124) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 124) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU125 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 125 ⟨28914302,36142878,22589299,9412208,2941315,28914301,36142877,22589298,9412207,2941314⟩ = true)
    (ha3 : Ultra.pointCheck E T 125 ⟨27860697,34825871,21766170,15547264,0,27860696,34825870,21766169,15547263,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 125 ⟨23076924,28846154,48076924,0,0,23076923,28846153,48076923,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 125 ⟨0,78287462,19571866,1630989,509684,0,78287461,19571865,1630988,509683⟩ = true)
    (hb3 : Ultra.pointCheck E T 125 ⟨0,77777778,19444445,2777778,0,0,77777777,19444444,2777777,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 125 ⟨0,75000000,25000000,0,0,0,75000000,25000000,0,0⟩ = true)
    : core E T 125 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 125) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 125) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 125) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 125) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 125) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 125) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU126 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 126 ⟨28635116,36080246,22730555,9546833,3007253,28635115,36080245,22730554,9546832,3007252⟩ = true)
    (ha3 : Ultra.pointCheck E T 126 ⟨27558681,34723939,21876081,15841301,0,27558680,34723938,21876080,15841300,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 126 ⟨22699387,28601227,48699387,0,0,22699386,28601226,48699386,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 126 ⟨0,77541541,20160801,1747270,550390,0,77541540,20160800,1747269,550389⟩ = true)
    (hb3 : Ultra.pointCheck E T 126 ⟨0,76991151,20017700,2991151,0,0,76991150,20017699,2991150,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 126 ⟨0,74000000,26000000,0,0,0,74000000,26000000,0,0⟩ = true)
    : core E T 126 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 126) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 126) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 126) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 126) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 126) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 126) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU127 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 127 ⟨28358813,36015692,22869965,9681619,3073914,28358812,36015691,22869964,9681618,3073913⟩ = true)
    (ha3 : Ultra.pointCheck E T 127 ⟨27259334,34619355,21983290,16138023,0,27259333,34619354,21983289,16138022,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 127 ⟨22324160,28351682,49324160,0,0,22324159,28351681,49324159,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 127 ⟨0,76804016,20737085,1866338,592563,0,76804015,20737084,1866337,592562⟩ = true)
    (hb3 : Ultra.pointCheck E T 127 ⟨0,76211454,20577093,3211454,0,0,76211453,20577092,3211453,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 127 ⟨0,73000000,27000000,0,0,0,73000000,27000000,0,0⟩ = true)
    : core E T 127 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 127) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 127) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 127) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 127) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 127) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 127) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU128 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 128 ⟨28085364,35949266,23007530,9816547,3141295,28085363,35949265,23007529,9816546,3141294⟩ = true)
    (ha3 : Ultra.pointCheck E T 128 ⟨26962629,34512165,22087786,16437422,0,26962628,34512164,22087785,16437421,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 128 ⟨21951220,28097561,49951220,0,0,21951219,28097560,49951219,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 128 ⟨0,76074785,21300940,1988088,636189,0,76074784,21300939,1988087,636188⟩ = true)
    (hb3 : Ultra.pointCheck E T 128 ⟨0,75438597,21122808,3438597,0,0,75438596,21122807,3438596,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 128 ⟨0,72000000,28000000,0,0,0,72000000,28000000,0,0⟩ = true)
    : core E T 128 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 128) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 128) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 128) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 128) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 128) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 128) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU129 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 129 ⟨27814741,35881015,23143255,9951600,3209391,27814740,35881014,23143254,9951599,3209390⟩ = true)
    (ha3 : Ultra.pointCheck E T 129 ⟨26668539,34402415,22189558,16739491,0,26668538,34402414,22189557,16739490,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 129 ⟨21580548,27838906,50580548,0,0,21580547,27838905,50580547,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 129 ⟨0,75353744,21852586,2112417,681255,0,75353743,21852585,2112416,681254⟩ = true)
    (hb3 : Ultra.pointCheck E T 129 ⟨0,74672490,21655022,3672490,0,0,74672489,21655021,3672489,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 129 ⟨0,71000000,29000000,0,0,0,71000000,29000000,0,0⟩ = true)
    : core E T 129 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 129) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 129) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 129) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 129) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 129) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 129) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU130 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 130 ⟨27546913,35810987,23277142,10086762,3278198,27546912,35810986,23277141,10086761,3278197⟩ = true)
    (ha3 : Ultra.pointCheck E T 130 ⟨26377037,34290148,22288596,17044221,0,26377036,34290147,22288595,17044220,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 130 ⟨21212122,27575758,51212122,0,0,21212121,27575757,51212121,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 130 ⟨0,74640792,22392238,2239224,727748,0,74640791,22392237,2239223,727747⟩ = true)
    (hb3 : Ultra.pointCheck E T 130 ⟨0,73913044,22173914,3913044,0,0,73913043,22173913,3913043,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 130 ⟨0,70000000,30000000,0,0,0,70000000,30000000,0,0⟩ = true)
    : core E T 130 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 130) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 130) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 130) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 130) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 130) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 130) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU131 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 131 ⟨27281854,35739228,23409195,10222015,3347710,27281853,35739227,23409194,10222014,3347709⟩ = true)
    (ha3 : Ultra.pointCheck E T 131 ⟨26088098,34175408,22384893,17351603,0,26088097,34175407,22384892,17351602,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 131 ⟨20845922,27308158,51845922,0,0,20845921,27308157,51845921,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 131 ⟨0,73935828,22920107,2368412,775655,0,73935827,22920106,2368411,775654⟩ = true)
    (hb3 : Ultra.pointCheck E T 131 ⟨0,73160174,22679654,4160174,0,0,73160173,22679653,4160173,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 131 ⟨0,69000000,31000000,0,0,0,69000000,31000000,0,0⟩ = true)
    : core E T 131 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 131) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 131) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 131) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 131) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 131) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 131) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU132 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 132 ⟨27019533,35665784,23539418,10357344,3417924,27019532,35665783,23539417,10357343,3417923⟩ = true)
    (ha3 : Ultra.pointCheck E T 132 ⟨25801696,34058239,22478438,17661630,0,25801695,34058238,22478437,17661629,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 132 ⟨20481928,27036145,52481928,0,0,20481927,27036144,52481927,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 132 ⟨0,73238755,23436402,2499883,824962,0,73238754,23436401,2499882,824961⟩ = true)
    (hb3 : Ultra.pointCheck E T 132 ⟨0,72413794,23172414,4413794,0,0,72413793,23172413,4413793,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 132 ⟨0,68000000,32000000,0,0,0,68000000,32000000,0,0⟩ = true)
    : core E T 132 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 132) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 132) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 132) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 132) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 132) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 132) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU133 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 133 ⟨26759924,35590699,23667815,10492732,3488834,26759923,35590698,23667814,10492731,3488833⟩ = true)
    (ha3 : Ultra.pointCheck E T 133 ⟨25517806,33938681,22569223,17974292,0,25517805,33938680,22569222,17974291,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 133 ⟨20120121,26759760,53120121,0,0,20120120,26759759,53120120,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 133 ⟨0,72549474,23941327,2633546,875655,0,72549473,23941326,2633545,875654⟩ = true)
    (hb3 : Ultra.pointCheck E T 133 ⟨0,71673820,23652361,4673820,0,0,71673819,23652360,4673819,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 133 ⟨0,67000000,33000000,0,0,0,67000000,33000000,0,0⟩ = true)
    : core E T 133 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 133) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 133) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 133) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 133) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 133) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 133) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU134 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 134 ⟨26502998,35514017,23794391,10628162,3560435,26502997,35514016,23794390,10628161,3560434⟩ = true)
    (ha3 : Ultra.pointCheck E T 134 ⟨25236402,33816778,22657242,18289581,0,25236401,33816777,22657241,18289580,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 134 ⟨19760480,26479042,53760480,0,0,19760479,26479041,53760479,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 134 ⟨0,71867890,24435083,2769310,927719,0,71867889,24435082,2769309,927718⟩ = true)
    (hb3 : Ultra.pointCheck E T 134 ⟨0,70940171,24119659,4940171,0,0,70940170,24119658,4940170,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 134 ⟨0,66000000,34000000,0,0,0,66000000,34000000,0,0⟩ = true)
    : core E T 134 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 134) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 134) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 134) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 134) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 134) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 134) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU135 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 135 ⟨26248727,35435782,23919153,10763619,3632722,26248726,35435781,23919152,10763618,3632721⟩ = true)
    (ha3 : Ultra.pointCheck E T 135 ⟨24957459,33692570,22742485,18607488,0,24957458,33692569,22742484,18607487,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 135 ⟨19402986,26194030,54402986,0,0,19402985,26194029,54402985,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 135 ⟨0,71193907,24917868,2907085,981142,0,71193906,24917867,2907084,981141⟩ = true)
    (hb3 : Ultra.pointCheck E T 135 ⟨0,70212766,24574469,5212766,0,0,70212765,24574468,5212765,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 135 ⟨0,65000000,35000000,0,0,0,65000000,35000000,0,0⟩ = true)
    : core E T 135 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 135) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 135) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 135) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 135) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 135) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 135) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU136 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 136 ⟨25997085,35356035,24042104,10899088,3705690,25997084,35356034,24042103,10899087,3705689⟩ = true)
    (ha3 : Ultra.pointCheck E T 136 ⟨24680954,33566097,22824946,18928004,0,24680953,33566096,22824945,18928003,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 136 ⟨19047620,25904762,55047620,0,0,19047619,25904761,55047619,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 136 ⟨0,70527433,25389876,3046786,1035907,0,70527432,25389875,3046785,1035906⟩ = true)
    (hb3 : Ultra.pointCheck E T 136 ⟨0,69491526,25016950,5491526,0,0,69491525,25016949,5491525,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 136 ⟨0,64000000,36000000,0,0,0,64000000,36000000,0,0⟩ = true)
    : core E T 136 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 136) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 136) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 136) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 136) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 136) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 136) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU137 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 137 ⟨25748044,35274820,24163252,11034552,3779334,25748043,35274819,24163251,11034551,3779333⟩ = true)
    (ha3 : Ultra.pointCheck E T 137 ⟨24406861,33437400,22904619,19251122,0,24406860,33437399,22904618,19251121,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 137 ⟨18694363,25611276,55694363,0,0,18694362,25611275,55694362,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 137 ⟨0,69868374,25851299,3188327,1092002,0,69868373,25851298,3188326,1092001⟩ = true)
    (hb3 : Ultra.pointCheck E T 137 ⟨0,68776372,25447258,5776372,0,0,68776371,25447257,5776371,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 137 ⟨0,63000000,37000000,0,0,0,63000000,37000000,0,0⟩ = true)
    : core E T 137 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 137) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 137) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 137) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 137) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 137) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 137) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU138 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 138 ⟨25501577,35192177,24282602,11169997,3853649,25501576,35192176,24282601,11169996,3853648⟩ = true)
    (ha3 : Ultra.pointCheck E T 138 ⟨24135157,33306517,22981497,19576831,0,24135156,33306516,22981496,19576830,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 138 ⟨18343196,25313610,56343196,0,0,18343195,25313609,56343195,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 138 ⟨0,69216639,26302323,3331628,1149412,0,69216638,26302322,3331627,1149411⟩ = true)
    (hb3 : Ultra.pointCheck E T 138 ⟨0,68067227,25865547,6067227,0,0,68067226,25865546,6067226,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 138 ⟨0,62000000,38000000,0,0,0,62000000,38000000,0,0⟩ = true)
    : core E T 138 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 138) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 138) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 138) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 138) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 138) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 138) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU139 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 139 ⟨25257658,35108145,24400161,11305408,3928630,25257657,35108144,24400160,11305407,3928629⟩ = true)
    (ha3 : Ultra.pointCheck E T 139 ⟨23865818,33173487,23055574,19905123,0,23865817,33173486,23055573,19905122,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 139 ⟨17994101,25011800,56994101,0,0,17994100,25011799,56994100,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 139 ⟨0,68572138,26743134,3476608,1208122,0,68572137,26743133,3476607,1208121⟩ = true)
    (hb3 : Ultra.pointCheck E T 139 ⟨0,67364017,26271967,6364017,0,0,67364016,26271966,6364016,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 139 ⟨0,61000000,39000000,0,0,0,61000000,39000000,0,0⟩ = true)
    : core E T 139 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 139) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 139) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 139) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 139) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 139) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 139) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU140 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 140 ⟨25016261,35022765,24515936,11440770,4004270,25016260,35022764,24515935,11440769,4004269⟩ = true)
    (ha3 : Ultra.pointCheck E T 140 ⟨23598821,33038349,23126844,20235989,0,23598820,33038348,23126843,20235988,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 140 ⟨17647059,24705883,57647059,0,0,17647058,24705882,57647058,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 140 ⟨0,67934783,27173914,3623189,1268116,0,67934782,27173913,3623188,1268115⟩ = true)
    (hb3 : Ultra.pointCheck E T 140 ⟨0,66666667,26666667,6666667,0,0,66666666,26666666,6666666,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 140 ⟨0,60000000,40000000,0,0,0,60000000,40000000,0,0⟩ = true)
    : core E T 140 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 140) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 140) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 140) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 140) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 140) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 140) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU141 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 141 ⟨24777359,34936076,24629934,11576069,4080565,24777358,34936075,24629933,11576068,4080564⟩ = true)
    (ha3 : Ultra.pointCheck E T 141 ⟨23334141,32901139,23195303,20569420,0,23334140,32901138,23195302,20569419,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 141 ⟨17302053,24395895,58302053,0,0,17302052,24395894,58302052,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 141 ⟨0,67304486,27594839,3771295,1329382,0,67304485,27594838,3771294,1329381⟩ = true)
    (hb3 : Ultra.pointCheck E T 141 ⟨0,65975104,27049793,6975104,0,0,65975103,27049792,6975103,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 141 ⟨0,59000000,41000000,0,0,0,59000000,41000000,0,0⟩ = true)
    : core E T 141 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 141) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 141) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 141) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 141) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 141) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 141) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU142 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 142 ⟨24540926,34848115,24742162,11711290,4157508,24540925,34848114,24742161,11711289,4157507⟩ = true)
    (ha3 : Ultra.pointCheck E T 142 ⟨23071757,32761894,23260945,20905406,0,23071756,32761893,23260944,20905405,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 142 ⟨16959065,24081872,58959065,0,0,16959064,24081871,58959064,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 142 ⟨0,66681159,28006087,3920853,1391903,0,66681158,28006086,3920852,1391902⟩ = true)
    (hb3 : Ultra.pointCheck E T 142 ⟨0,65289257,27421488,7289257,0,0,65289256,27421487,7289256,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 142 ⟨0,58000000,42000000,0,0,0,58000000,42000000,0,0⟩ = true)
    : core E T 142 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 142) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 142) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 142) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 142) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 142) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 142) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU143 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 143 ⟨24306938,34758921,24852629,11846420,4235095,24306937,34758920,24852628,11846419,4235094⟩ = true)
    (ha3 : Ultra.pointCheck E T 143 ⟨22811645,32620652,23323766,21243940,0,22811644,32620651,23323765,21243939,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 143 ⟨16618076,23763849,59618076,0,0,16618075,23763848,59618075,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 143 ⟨0,66064718,28407829,4071789,1455665,0,66064717,28407828,4071788,1455664⟩ = true)
    (hb3 : Ultra.pointCheck E T 143 ⟨0,64609054,27781894,7609054,0,0,64609053,27781893,7609053,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 143 ⟨0,57000000,43000000,0,0,0,57000000,43000000,0,0⟩ = true)
    : core E T 143 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 143) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 143) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 143) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 143) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 143) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 143) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU144 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 144 ⟨24075368,34668529,24961341,11981444,4313320,24075367,34668528,24961340,11981443,4313319⟩ = true)
    (ha3 : Ultra.pointCheck E T 144 ⟨22553783,32477447,23383762,21585011,0,22553782,32477446,23383761,21585010,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 144 ⟨16279070,23441861,60279070,0,0,16279069,23441860,60279069,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 144 ⟨0,65455079,28800235,4224035,1520653,0,65455078,28800234,4224034,1520652⟩ = true)
    (hb3 : Ultra.pointCheck E T 144 ⟨0,63934427,28131148,7934427,0,0,63934426,28131147,7934426,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 144 ⟨0,56000000,44000000,0,0,0,56000000,44000000,0,0⟩ = true)
    : core E T 144 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 144) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 144) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 144) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 144) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 144) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 144) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU145 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 145 ⟨23846191,34576977,25068308,12116349,4392177,23846190,34576976,25068307,12116348,4392176⟩ = true)
    (ha3 : Ultra.pointCheck E T 145 ⟨22298148,32332315,23440928,21928610,0,22298147,32332314,23440927,21928609,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 145 ⟨15942029,23115943,60942029,0,0,15942028,23115942,60942028,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 145 ⟨0,64852158,29183471,4377521,1586852,0,64852157,29183470,4377520,1586851⟩ = true)
    (hb3 : Ultra.pointCheck E T 145 ⟨0,63265307,28469388,8265307,0,0,63265306,28469387,8265306,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 145 ⟨0,55000000,45000000,0,0,0,55000000,45000000,0,0⟩ = true)
    : core E T 145 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 145) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 145) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 145) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 145) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 145) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 145) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU146 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 146 ⟨23619383,34484299,25173538,12251122,4471660,23619382,34484298,25173537,12251121,4471659⟩ = true)
    (ha3 : Ultra.pointCheck E T 146 ⟨22044720,32185291,23495262,22274729,0,22044719,32185290,23495261,22274728,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 146 ⟨15606937,22786128,61606937,0,0,15606936,22786127,61606936,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 146 ⟨0,64255873,29557702,4532181,1654247,0,64255872,29557701,4532180,1654246⟩ = true)
    (hb3 : Ultra.pointCheck E T 146 ⟨0,62601627,28796748,8601627,0,0,62601626,28796747,8601626,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 146 ⟨0,54000000,46000000,0,0,0,54000000,46000000,0,0⟩ = true)
    : core E T 146 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 146) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 146) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 146) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 146) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 146) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 146) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU147 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 147 ⟨23394919,34390530,25277040,12385750,4551763,23394918,34390529,25277039,12385749,4551762⟩ = true)
    (ha3 : Ultra.pointCheck E T 147 ⟨21793475,32036408,23546760,22623358,0,21793474,32036407,23546759,22623357,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 147 ⟨15273776,22452450,62273776,0,0,15273775,22452449,62273775,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 147 ⟨0,63666142,29923087,4687951,1722822,0,63666141,29923086,4687950,1722821⟩ = true)
    (hb3 : Ultra.pointCheck E T 147 ⟨0,61943320,29113361,8943320,0,0,61943319,29113360,8943319,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 147 ⟨0,53000000,47000000,0,0,0,53000000,47000000,0,0⟩ = true)
    : core E T 147 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 147) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 147) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 147) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 147) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 147) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 147) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU148 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 148 ⟨23172774,34295706,25378822,12520219,4632481,23172773,34295705,25378821,12520218,4632480⟩ = true)
    (ha3 : Ultra.pointCheck E T 148 ⟨21544393,31885702,23595419,22974487,0,21544392,31885701,23595418,22974486,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 148 ⟨14942529,22114943,62942529,0,0,14942528,22114942,62942528,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 148 ⟨0,63082886,30279786,4844766,1792564,0,63082885,30279785,4844765,1792563⟩ = true)
    (hb3 : Ultra.pointCheck E T 148 ⟨0,61290323,29419355,9290323,0,0,61290322,29419354,9290322,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 148 ⟨0,52000000,48000000,0,0,0,52000000,48000000,0,0⟩ = true)
    : core E T 148 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 148) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 148) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 148) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 148) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 148) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 148) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU149 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 149 ⟨22952925,34199858,25478894,12654518,4713808,22952924,34199857,25478893,12654517,4713807⟩ = true)
    (ha3 : Ultra.pointCheck E T 149 ⟨21297453,31733204,23641237,23328108,0,21297452,31733203,23641236,23328107,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 149 ⟨14613181,21773639,63613181,0,0,14613180,21773638,63613180,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 149 ⟨0,62506026,30627953,5002566,1863456,0,62506025,30627952,5002565,1863455⟩ = true)
    (hb3 : Ultra.pointCheck E T 149 ⟨0,60642571,29714860,9642571,0,0,60642570,29714859,9642570,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 149 ⟨0,51000000,49000000,0,0,0,51000000,49000000,0,0⟩ = true)
    : core E T 149 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 149) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 149) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 149) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 149) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 149) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 149) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU150 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 150 ⟨22735347,34103020,25577265,12788633,4795738,22735346,34103019,25577264,12788632,4795737⟩ = true)
    (ha3 : Ultra.pointCheck E T 150 ⟨21052632,31578948,23684211,23684211,0,21052631,31578947,23684210,23684210,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 150 ⟨14285715,21428572,64285715,0,0,14285714,21428571,64285714,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 150 ⟨0,61935484,30967742,5161291,1935484,0,61935483,30967741,5161290,1935483⟩ = true)
    (hb3 : Ultra.pointCheck E T 150 ⟨0,60000000,30000000,10000000,0,0,60000000,30000000,10000000,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 150 ⟨0,50000000,50000000,0,0,0,50000000,50000000,0,0⟩ = true)
    : core E T 150 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 150) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 150) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 150) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 150) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 150) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 150) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU151 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 151 ⟨22520017,34005225,25673945,12922552,4878264,22520016,34005224,25673944,12922551,4878263⟩ = true)
    (ha3 : Ultra.pointCheck E T 151 ⟨20809911,31422965,23724339,24042787,0,20809910,31422964,23724338,24042786,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 151 ⟨13960114,21079773,64960114,0,0,13960113,21079772,64960113,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 151 ⟨0,61371183,31299304,5320882,2008633,0,61371182,31299303,5320881,2008632⟩ = true)
    (hb3 : Ultra.pointCheck E T 151 ⟨0,59362550,30274901,10362550,0,0,59362549,30274900,10362549,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 151 ⟨0,49000000,51000000,0,0,0,49000000,51000000,0,0⟩ = true)
    : core E T 151 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 151) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 151) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 151) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 151) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 151) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 151) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU152 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 152 ⟨22306910,33906504,25768943,13056265,4961381,22306909,33906503,25768942,13056264,4961380⟩ = true)
    (ha3 : Ultra.pointCheck E T 152 ⟨20569269,31265288,23761619,24403825,0,20569268,31265287,23761618,24403824,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 152 ⟨13636364,20727273,65636364,0,0,13636363,20727272,65636363,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 152 ⟨0,60813047,31622784,5481283,2082888,0,60813046,31622783,5481282,2082887⟩ = true)
    (hb3 : Ultra.pointCheck E T 152 ⟨0,58730159,30539683,10730159,0,0,58730158,30539682,10730158,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 152 ⟨0,48000000,52000000,0,0,0,48000000,52000000,0,0⟩ = true)
    : core E T 152 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 152) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 152) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 152) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 152) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 152) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 152) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU153 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 153 ⟨22096005,33806888,25862269,13189758,5045083,22096004,33806887,25862268,13189757,5045082⟩ = true)
    (ha3 : Ultra.pointCheck E T 153 ⟨20330685,31105948,23796051,24767318,0,20330684,31105947,23796050,24767317,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 153 ⟨13314448,20371105,66314448,0,0,13314447,20371104,66314447,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 153 ⟨0,60261000,31938330,5642439,2158233,0,60260999,31938329,5642438,2158232⟩ = true)
    (hb3 : Ultra.pointCheck E T 153 ⟨0,58102767,30794467,11102767,0,0,58102766,30794466,11102766,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 153 ⟨0,47000000,53000000,0,0,0,47000000,53000000,0,0⟩ = true)
    : core E T 153 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 153) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 153) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 153) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 153) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 153) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 153) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU154 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 154 ⟨21887278,33706408,25953934,13323020,5129363,21887277,33706407,25953933,13323019,5129362⟩ = true)
    (ha3 : Ultra.pointCheck E T 154 ⟨20094140,30944976,23827631,25133255,0,20094139,30944975,23827630,25133254,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 154 ⟨12994351,20011300,66994351,0,0,12994350,20011299,66994350,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 154 ⟨0,59714969,32246083,5804295,2234654,0,59714968,32246082,5804294,2234653⟩ = true)
    (hb3 : Ultra.pointCheck E T 154 ⟨0,57480315,31039371,11480315,0,0,57480314,31039370,11480314,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 154 ⟨0,46000000,54000000,0,0,0,46000000,54000000,0,0⟩ = true)
    : core E T 154 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 154) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 154) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 154) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 154) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 154) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 154) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU155 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 155 ⟨21680706,33605094,26043948,13456040,5214216,21680705,33605093,26043947,13456039,5214215⟩ = true)
    (ha3 : Ultra.pointCheck E T 155 ⟨19859614,30782401,23856361,25501627,0,19859613,30782400,23856360,25501626,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 155 ⟨12676057,19647888,67676057,0,0,12676056,19647887,67676056,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 155 ⟨0,59174881,32546185,5966801,2312136,0,59174880,32546184,5966800,2312135⟩ = true)
    (hb3 : Ultra.pointCheck E T 155 ⟨0,56862746,31274510,11862746,0,0,56862745,31274509,11862745,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 155 ⟨0,45000000,55000000,0,0,0,45000000,55000000,0,0⟩ = true)
    : core E T 155 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 155) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 155) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 155) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 155) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 155) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 155) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU156 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 156 ⟨21476266,33502975,26132320,13588807,5299635,21476265,33502974,26132319,13588806,5299634⟩ = true)
    (ha3 : Ultra.pointCheck E T 156 ⟨19627086,30618254,23882238,25872424,0,19627085,30618253,23882237,25872423,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 156 ⟨12359551,19280899,68359551,0,0,12359550,19280898,68359550,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 156 ⟨0,58640663,32838772,6129904,2390663,0,58640662,32838771,6129903,2390662⟩ = true)
    (hb3 : Ultra.pointCheck E T 156 ⟨0,56250000,31500000,12250000,0,0,56250000,31500000,12250000,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 156 ⟨0,44000000,56000000,0,0,0,44000000,56000000,0,0⟩ = true)
    : core E T 156 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 156) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 156) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 156) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 156) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 156) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 156) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU157 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 157 ⟨21273936,33400080,26219063,13721310,5385614,21273935,33400079,26219062,13721309,5385613⟩ = true)
    (ha3 : Ultra.pointCheck E T 157 ⟨19396538,30452564,23905263,26245638,0,19396537,30452563,23905262,26245637,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 157 ⟨12044818,18910365,69044818,0,0,12044817,18910364,69044817,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 157 ⟨0,58112245,33123980,6293557,2470221,0,58112244,33123979,6293556,2470220⟩ = true)
    (hb3 : Ultra.pointCheck E T 157 ⟨0,55642024,31715954,12642024,0,0,55642023,31715953,12642023,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 157 ⟨0,43000000,57000000,0,0,0,43000000,57000000,0,0⟩ = true)
    : core E T 157 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 157) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 157) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 157) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 157) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 157) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 157) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU158 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 158 ⟨21073695,33296437,26304185,13853538,5472148,21073694,33296436,26304184,13853537,5472147⟩ = true)
    (ha3 : Ultra.pointCheck E T 158 ⟨19167950,30285360,23925434,26621258,0,19167949,30285359,23925433,26621257,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 158 ⟨11731844,18536313,69731844,0,0,11731843,18536312,69731843,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 158 ⟨0,57589555,33401942,6457709,2550795,0,57589554,33401941,6457708,2550794⟩ = true)
    (hb3 : Ultra.pointCheck E T 158 ⟨0,55038760,31922481,13038760,0,0,55038759,31922480,13038759,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 158 ⟨0,42000000,58000000,0,0,0,42000000,58000000,0,0⟩ = true)
    : core E T 158 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 158) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 158) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 158) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 158) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 158) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 158) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU159 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 159 ⟨20875519,33192075,26387699,13985481,5559229,20875518,33192074,26387698,13985480,5559228⟩ = true)
    (ha3 : Ultra.pointCheck E T 159 ⟨18941303,30116671,23942753,26999275,0,18941302,30116670,23942752,26999274,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 159 ⟨11420613,18158775,70420613,0,0,11420612,18158774,70420612,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 159 ⟨0,57072525,33672790,6622316,2632371,0,57072524,33672789,6622315,2632370⟩ = true)
    (hb3 : Ultra.pointCheck E T 159 ⟨0,54440155,32119692,13440155,0,0,54440154,32119691,13440154,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 159 ⟨0,41000000,59000000,0,0,0,41000000,59000000,0,0⟩ = true)
    : core E T 159 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 159) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 159) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 159) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 159) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 159) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 159) hb2 (by decide +kernel) (by rfl)) ?_
  simp


end Reservations.Exterior.CertKernel.Ultra
