import Reservations.UltraPairing

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericU160 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 160 ⟨20679387,33087019,26469616,14117129,5646852,20679386,33087018,26469615,14117128,5646851⟩ = true)
    (ha3 : Ultra.pointCheck E T 160 ⟨18716578,29946525,23957220,27379680,0,18716577,29946524,23957219,27379679,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 160 ⟨11111112,17777778,71111112,0,0,11111111,17777777,71111111,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 160 ⟨0,56561086,33936652,6787331,2714933,0,56561085,33936651,6787330,2714932⟩ = true)
    (hb3 : Ultra.pointCheck E T 160 ⟨0,53846154,32307693,13846154,0,0,53846153,32307692,13846153,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 160 ⟨0,40000000,60000000,0,0,0,40000000,60000000,0,0⟩ = true)
    : core E T 160 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 160) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 160) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 160) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 160) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 160) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 160) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU161 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 161 ⟨20485279,32981298,26549945,14248471,5735010,20485278,32981297,26549944,14248470,5735009⟩ = true)
    (ha3 : Ultra.pointCheck E T 161 ⟨18493757,29774949,23968834,27762462,0,18493756,29774948,23968833,27762461,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 161 ⟨10803325,17393352,71803325,0,0,10803324,17393351,71803324,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 161 ⟨0,56055171,34193655,6952710,2798466,0,56055170,34193654,6952709,2798465⟩ = true)
    (hb3 : Ultra.pointCheck E T 161 ⟨0,53256705,32486591,14256705,0,0,53256704,32486590,14256704,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 161 ⟨0,39000000,61000000,0,0,0,39000000,61000000,0,0⟩ = true)
    : core E T 161 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 161) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 161) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 161) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 161) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 161) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 161) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU162 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 162 ⟨20293171,32874937,26628699,14379498,5823697,20293170,32874936,26628698,14379497,5823696⟩ = true)
    (ha3 : Ultra.pointCheck E T 162 ⟨18272822,29601971,23977596,28147613,0,18272821,29601970,23977595,28147612,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 162 ⟨10497238,17005525,72497238,0,0,10497237,17005524,72497237,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 162 ⟨0,55554712,34443922,7118411,2882957,0,55554711,34443921,7118410,2882956⟩ = true)
    (hb3 : Ultra.pointCheck E T 162 ⟨0,52671756,32656489,14671756,0,0,52671755,32656488,14671755,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 162 ⟨0,38000000,62000000,0,0,0,38000000,62000000,0,0⟩ = true)
    : core E T 162 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 162) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 162) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 162) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 162) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 162) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 162) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU163 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 163 ⟨20103044,32767962,26705889,14510200,5912907,20103043,32767961,26705888,14510199,5912906⟩ = true)
    (ha3 : Ultra.pointCheck E T 163 ⟨18053753,29427617,23983508,28535123,0,18053752,29427616,23983507,28535122,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 163 ⟨10192838,16614326,73192838,0,0,10192837,16614325,73192837,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 163 ⟨0,55059645,34687576,7284391,2968390,0,55059644,34687575,7284390,2968389⟩ = true)
    (hb3 : Ultra.pointCheck E T 163 ⟨0,52091255,32817491,15091255,0,0,52091254,32817490,15091254,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 163 ⟨0,37000000,63000000,0,0,0,37000000,63000000,0,0⟩ = true)
    : core E T 163 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 163) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 163) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 163) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 163) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 163) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 163) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU164 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 164 ⟨19914877,32660398,26781526,14640568,6002633,19914876,32660397,26781525,14640567,6002632⟩ = true)
    (ha3 : Ultra.pointCheck E T 164 ⟨17836534,29251915,23986571,28924982,0,17836533,29251914,23986570,28924981,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 164 ⟨9890110,16219781,73890110,0,0,9890109,16219780,73890109,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 164 ⟨0,54569902,34924738,7450611,3054751,0,54569901,34924737,7450610,3054750⟩ = true)
    (hb3 : Ultra.pointCheck E T 164 ⟨0,51515152,32969697,15515152,0,0,51515151,32969696,15515151,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 164 ⟨0,36000000,64000000,0,0,0,36000000,64000000,0,0⟩ = true)
    : core E T 164 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 164) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 164) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 164) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 164) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 164) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 164) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU165 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 165 ⟨19728648,32552269,26855622,14770593,6092870,19728647,32552268,26855621,14770592,6092869⟩ = true)
    (ha3 : Ultra.pointCheck E T 165 ⟨17621146,29074890,23986785,29317181,0,17621145,29074889,23986784,29317180,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 165 ⟨9589042,15821918,74589042,0,0,9589041,15821917,74589041,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 165 ⟨0,54085422,35155524,7617031,3142025,0,54085421,35155523,7617030,3142024⟩ = true)
    (hb3 : Ultra.pointCheck E T 165 ⟨0,50943397,33113208,15943397,0,0,50943396,33113207,15943396,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 165 ⟨0,35000000,65000000,0,0,0,35000000,65000000,0,0⟩ = true)
    : core E T 165 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 165) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 165) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 165) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 165) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 165) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 165) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU166 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 166 ⟨19544338,32443601,26928189,14900265,6183610,19544337,32443600,26928188,14900264,6183609⟩ = true)
    (ha3 : Ultra.pointCheck E T 166 ⟨17407571,28896568,23984152,29711710,0,17407570,28896567,23984151,29711709,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 166 ⟨9289618,15420766,75289618,0,0,9289617,15420765,75289617,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 166 ⟨0,53606139,35380052,7783612,3230199,0,53606138,35380051,7783611,3230198⟩ = true)
    (hb3 : Ultra.pointCheck E T 166 ⟨0,50375940,33248121,16375940,0,0,50375939,33248120,16375939,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 166 ⟨0,34000000,66000000,0,0,0,34000000,66000000,0,0⟩ = true)
    : core E T 166 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 166) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 166) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 166) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 166) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 166) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 166) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU167 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 167 ⟨19361926,32334416,26999237,15029576,6274848,19361925,32334415,26999236,15029575,6274847⟩ = true)
    (ha3 : Ultra.pointCheck E T 167 ⟨17195793,28716975,23978674,30108560,0,17195792,28716974,23978673,30108559,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 167 ⟨8991826,15016349,75991826,0,0,8991825,15016348,75991825,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 167 ⟨0,53131992,35598435,7950317,3319258,0,53131991,35598434,7950316,3319257⟩ = true)
    (hb3 : Ultra.pointCheck E T 167 ⟨0,49812735,33374532,16812735,0,0,49812734,33374531,16812734,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 167 ⟨0,33000000,67000000,0,0,0,33000000,67000000,0,0⟩ = true)
    : core E T 167 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 167) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 167) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 167) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 167) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 167) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 167) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU168 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 168 ⟨19181392,32224737,27068780,15158517,6366577,19181391,32224736,27068779,15158516,6366576⟩ = true)
    (ha3 : Ultra.pointCheck E T 168 ⟨16985794,28536134,23970353,30507721,0,16985793,28536133,23970352,30507720,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 168 ⟨8695653,14608696,76695653,0,0,8695652,14608695,76695652,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 168 ⟨0,52662919,35810785,8117112,3409187,0,52662918,35810784,8117111,3409186⟩ = true)
    (hb3 : Ultra.pointCheck E T 168 ⟨0,49253732,33492538,17253732,0,0,49253731,33492537,17253731,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 168 ⟨0,32000000,68000000,0,0,0,32000000,68000000,0,0⟩ = true)
    : core E T 168 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 168) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 168) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 168) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 168) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 168) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 168) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU169 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 169 ⟨19002715,32114589,27136827,15287080,6458791,19002714,32114588,27136826,15287079,6458790⟩ = true)
    (ha3 : Ultra.pointCheck E T 169 ⟨16777557,28354071,23959190,30909184,0,16777556,28354070,23959189,30909183,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 169 ⟨8401085,14197832,77401085,0,0,8401084,14197831,77401084,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 169 ⟨0,52198858,36017212,8283959,3499973,0,52198857,36017211,8283958,3499972⟩ = true)
    (hb3 : Ultra.pointCheck E T 169 ⟨0,48698885,33602231,17698885,0,0,48698884,33602230,17698884,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 169 ⟨0,31000000,69000000,0,0,0,31000000,69000000,0,0⟩ = true)
    : core E T 169 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 169) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 169) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 169) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 169) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 169) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 169) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU170 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 170 ⟨18825878,32003992,27203393,15415256,6551484,18825877,32003991,27203392,15415255,6551483⟩ = true)
    (ha3 : Ultra.pointCheck E T 170 ⟨16571065,28170810,23945189,31312939,0,16571064,28170809,23945188,31312938,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 170 ⟨8108109,13783784,78108109,0,0,8108108,13783783,78108108,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 170 ⟨0,51739750,36217825,8450826,3591601,0,51739749,36217824,8450825,3591600⟩ = true)
    (hb3 : Ultra.pointCheck E T 170 ⟨0,48148149,33703704,18148149,0,0,48148148,33703703,18148148,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 170 ⟨0,30000000,70000000,0,0,0,30000000,70000000,0,0⟩ = true)
    : core E T 170 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 170) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 170) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 170) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 170) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 170) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 170) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU171 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 171 ⟨18650859,31892968,27268488,15543038,6644649,18650858,31892967,27268487,15543037,6644648⟩ = true)
    (ha3 : Ultra.pointCheck E T 171 ⟨16366301,27986375,23928350,31718976,0,16366300,27986374,23928349,31718975,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 171 ⟨7816712,13366577,78816712,0,0,7816711,13366576,78816711,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 171 ⟨0,51285534,36412730,8617680,3684058,0,51285533,36412729,8617679,3684057⟩ = true)
    (hb3 : Ultra.pointCheck E T 171 ⟨0,47601477,33797048,18601477,0,0,47601476,33797047,18601476,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 171 ⟨0,29000000,71000000,0,0,0,29000000,71000000,0,0⟩ = true)
    : core E T 171 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 171) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 171) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 171) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 171) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 171) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 171) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU172 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 172 ⟨18477640,31781540,27332124,15670418,6738280,18477639,31781539,27332123,15670417,6738279⟩ = true)
    (ha3 : Ultra.pointCheck E T 172 ⟨16163249,27800788,23908678,32127286,0,16163248,27800787,23908677,32127285,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 172 ⟨7526882,12946237,79526882,0,0,7526881,12946236,79526881,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 172 ⟨0,50836154,36602031,8784488,3777330,0,50836153,36602030,8784487,3777329⟩ = true)
    (hb3 : Ultra.pointCheck E T 172 ⟨0,47058824,33882353,19058824,0,0,47058823,33882352,19058823,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 172 ⟨0,28000000,72000000,0,0,0,28000000,72000000,0,0⟩ = true)
    : core E T 172 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 172) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 172) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 172) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 172) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 172) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 172) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU173 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 173 ⟨18306201,31669728,27394315,15797388,6832371,18306200,31669727,27394314,15797387,6832370⟩ = true)
    (ha3 : Ultra.pointCheck E T 173 ⟨15961893,27614075,23886175,32537860,0,15961892,27614074,23886174,32537859,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 173 ⟨7238606,12522789,80238606,0,0,7238605,12522788,80238605,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 173 ⟨0,50391549,36785831,8951219,3871403,0,50391548,36785830,8951218,3871402⟩ = true)
    (hb3 : Ultra.pointCheck E T 173 ⟨0,46520147,33959707,19520147,0,0,46520146,33959706,19520146,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 173 ⟨0,27000000,73000000,0,0,0,27000000,73000000,0,0⟩ = true)
    : core E T 173 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 173) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 173) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 173) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 173) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 173) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 173) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU174 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 174 ⟨18136524,31557552,27455070,15923941,6926915,18136523,31557551,27455069,15923940,6926914⟩ = true)
    (ha3 : Ultra.pointCheck E T 174 ⟨15762216,27426256,23860843,32950687,0,15762215,27426255,23860842,32950686,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 174 ⟨6951872,12096257,80951872,0,0,6951871,12096256,80951871,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 174 ⟨0,49951664,36964231,9117844,3966262,0,49951663,36964230,9117843,3966261⟩ = true)
    (hb3 : Ultra.pointCheck E T 174 ⟨0,45985402,34029198,19985402,0,0,45985401,34029197,19985401,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 174 ⟨0,26000000,74000000,0,0,0,26000000,74000000,0,0⟩ = true)
    : core E T 174 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 174) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 174) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 174) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 174) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 174) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 174) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU175 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 175 ⟨17968591,31445033,27514404,16050069,7021906,17968590,31445032,27514403,16050068,7021905⟩ = true)
    (ha3 : Ultra.pointCheck E T 175 ⟨15564203,27237355,23832685,33365759,0,15564202,27237354,23832684,33365758,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 175 ⟨6666667,11666667,81666667,0,0,6666666,11666666,81666666,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 175 ⟨0,49516442,37137331,9284333,4061896,0,49516441,37137330,9284332,4061895⟩ = true)
    (hb3 : Ultra.pointCheck E T 175 ⟨0,45454546,34090910,20454546,0,0,45454545,34090909,20454545,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 175 ⟨0,25000000,75000000,0,0,0,25000000,75000000,0,0⟩ = true)
    : core E T 175 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 175) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 175) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 175) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 175) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 175) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 175) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU176 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 176 ⟨17802381,31332191,27572328,16175766,7117337,17802380,31332190,27572327,16175765,7117336⟩ = true)
    (ha3 : Ultra.pointCheck E T 176 ⟨15367837,27047393,23801706,33783066,0,15367836,27047392,23801705,33783065,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 176 ⟨6382979,11234043,82382979,0,0,6382978,11234042,82382978,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 176 ⟨0,49085826,37305228,9450658,4158290,0,49085825,37305227,9450657,4158289⟩ = true)
    (hb3 : Ultra.pointCheck E T 176 ⟨0,44927537,34144928,20927537,0,0,44927536,34144927,20927536,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 176 ⟨0,24000000,76000000,0,0,0,24000000,76000000,0,0⟩ = true)
    : core E T 176 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 176) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 176) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 176) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 176) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 176) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 176) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU177 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 177 ⟨17637878,31219044,27628854,16301024,7213203,17637877,31219043,27628853,16301023,7213202⟩ = true)
    (ha3 : Ultra.pointCheck E T 177 ⟨15173103,26856393,23767908,34202598,0,15173102,26856392,23767907,34202597,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 177 ⟨6100796,10798409,83100796,0,0,6100795,10798408,83100795,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 177 ⟨0,48659763,37468017,9616791,4255431,0,48659762,37468016,9616790,4255430⟩ = true)
    (hb3 : Ultra.pointCheck E T 177 ⟨0,44404333,34191336,21404333,0,0,44404332,34191335,21404332,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 177 ⟨0,23000000,77000000,0,0,0,23000000,77000000,0,0⟩ = true)
    : core E T 177 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 177) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 177) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 177) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 177) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 177) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 177) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU178 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 178 ⟨17475063,31105611,27683994,16425837,7309498,17475062,31105610,27683993,16425836,7309497⟩ = true)
    (ha3 : Ultra.pointCheck E T 178 ⟨14979986,26664375,23731294,34624347,0,14979985,26664374,23731293,34624346,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 178 ⟨5820106,10359789,83820106,0,0,5820105,10359788,83820105,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 178 ⟨0,48238197,37625794,9782707,4353305,0,48238196,37625793,9782706,4353304⟩ = true)
    (hb3 : Ultra.pointCheck E T 178 ⟨0,43884893,34230216,21884893,0,0,43884892,34230215,21884892,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 178 ⟨0,22000000,78000000,0,0,0,22000000,78000000,0,0⟩ = true)
    : core E T 178 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 178) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 178) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 178) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 178) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 178) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 178) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU179 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 179 ⟨17313918,30991912,27737761,16550198,7406214,17313917,30991911,27737760,16550197,7406213⟩ = true)
    (ha3 : Ultra.pointCheck E T 179 ⟨14788470,26471362,23691869,35048301,0,14788469,26471361,23691868,35048300,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 179 ⟨5540898,9918206,84540898,0,0,5540897,9918205,84540897,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 179 ⟨0,47821075,37778649,9948378,4451899,0,47821074,37778648,9948377,4451898⟩ = true)
    (hb3 : Ultra.pointCheck E T 179 ⟨0,43369176,34261649,22369176,0,0,43369175,34261648,22369175,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 179 ⟨0,21000000,79000000,0,0,0,21000000,79000000,0,0⟩ = true)
    : core E T 179 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 179) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 179) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 179) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 179) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 179) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 179) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU180 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 180 ⟨17154425,30877964,27790168,16674101,7503346,17154424,30877963,27790167,16674100,7503345⟩ = true)
    (ha3 : Ultra.pointCheck E T 180 ⟨14598541,26277373,23649636,35474453,0,14598540,26277372,23649635,35474452,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 180 ⟨5263158,9473685,85263158,0,0,5263157,9473684,85263157,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 180 ⟨0,47408344,37926676,10113781,4551202,0,47408343,37926675,10113780,4551201⟩ = true)
    (hb3 : Ultra.pointCheck E T 180 ⟨0,42857143,34285715,22857143,0,0,42857142,34285714,22857142,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 180 ⟨0,20000000,80000000,0,0,0,20000000,80000000,0,0⟩ = true)
    : core E T 180 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 180) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 180) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 180) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 180) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 180) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 180) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU181 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 181 ⟨16996566,30763785,27841225,16797539,7600887,16996565,30763784,27841224,16797538,7600886⟩ = true)
    (ha3 : Ultra.pointCheck E T 181 ⟨14410182,26082429,23604598,35902792,0,14410181,26082428,23604597,35902791,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 181 ⟨4986877,9026247,85986877,0,0,4986876,9026246,85986876,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 181 ⟨0,46999952,38069962,10278890,4651198,0,46999951,38069961,10278889,4651197⟩ = true)
    (hb3 : Ultra.pointCheck E T 181 ⟨0,42348755,34302492,23348755,0,0,42348754,34302491,23348754,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 181 ⟨0,19000000,81000000,0,0,0,19000000,81000000,0,0⟩ = true)
    : core E T 181 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 181) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 181) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 181) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 181) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 181) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 181) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU182 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 182 ⟨16840325,30649392,27890946,16920508,7698831,16840324,30649391,27890945,16920507,7698830⟩ = true)
    (ha3 : Ultra.pointCheck E T 182 ⟨14223380,25886551,23556761,36333310,0,14223379,25886550,23556760,36333309,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 182 ⟨4712042,8575917,86712042,0,0,4712041,8575916,86712041,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 182 ⟨0,46595848,38208595,10443683,4751876,0,46595847,38208594,10443682,4751875⟩ = true)
    (hb3 : Ultra.pointCheck E T 182 ⟨0,41843972,34312057,23843972,0,0,41843971,34312056,23843971,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 182 ⟨0,18000000,82000000,0,0,0,18000000,82000000,0,0⟩ = true)
    : core E T 182 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 182) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 182) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 182) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 182) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 182) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 182) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU183 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 183 ⟨16685684,30534802,27939344,17043000,7797173,16685683,30534801,27939343,17042999,7797172⟩ = true)
    (ha3 : Ultra.pointCheck E T 183 ⟨14038119,25689758,23506129,36765996,0,14038118,25689757,23506128,36765995,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 183 ⟨4438643,8122716,87438643,0,0,4438642,8122715,87438642,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 183 ⟨0,46195979,38342663,10608137,4853223,0,46195978,38342662,10608136,4853222⟩ = true)
    (hb3 : Ultra.pointCheck E T 183 ⟨0,41342757,34314488,24342757,0,0,41342756,34314487,24342756,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 183 ⟨0,17000000,83000000,0,0,0,17000000,83000000,0,0⟩ = true)
    : core E T 183 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 183) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 183) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 183) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 183) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 183) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 183) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU184 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 184 ⟨16532626,30420032,27986429,17165010,7895905,16532625,30420031,27986428,17165009,7895904⟩ = true)
    (ha3 : Ultra.pointCheck E T 184 ⟨13854386,25492070,23452704,37200841,0,13854385,25492069,23452703,37200840,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 184 ⟨4166667,7666667,88166667,0,0,4166666,7666666,88166666,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 184 ⟨0,45800297,38472249,10772230,4955226,0,45800296,38472248,10772229,4955225⟩ = true)
    (hb3 : Ultra.pointCheck E T 184 ⟨0,40845071,34309860,24845071,0,0,40845070,34309859,24845070,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 184 ⟨0,16000000,84000000,0,0,0,16000000,84000000,0,0⟩ = true)
    : core E T 184 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 184) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 184) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 184) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 184) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 184) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 184) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU185 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 185 ⟨16381134,30305098,28032216,17286533,7995022,16381133,30305097,28032215,17286532,7995021⟩ = true)
    (ha3 : Ultra.pointCheck E T 185 ⟨13672166,25293506,23396493,37637837,0,13672165,25293505,23396492,37637836,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 185 ⟨3896104,7207793,88896104,0,0,3896103,7207792,88896103,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 185 ⟨0,45408750,38597438,10935941,5057873,0,45408749,38597437,10935940,5057872⟩ = true)
    (hb3 : Ultra.pointCheck E T 185 ⟨0,40350878,34298246,25350878,0,0,40350877,34298245,25350877,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 185 ⟨0,15000000,85000000,0,0,0,15000000,85000000,0,0⟩ = true)
    : core E T 185 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 185) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 185) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 185) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 185) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 185) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 185) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU186 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 186 ⟨16231192,30190016,28076715,17407563,8094517,16231191,30190015,28076714,17407562,8094516⟩ = true)
    (ha3 : Ultra.pointCheck E T 186 ⟨13491444,25094086,23337500,38076973,0,13491443,25094085,23337499,38076972,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 186 ⟨3626944,6746114,89626944,0,0,3626943,6746113,89626943,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 186 ⟨0,45021291,38718310,11099249,5161151,0,45021290,38718309,11099248,5161150⟩ = true)
    (hb3 : Ultra.pointCheck E T 186 ⟨0,39860140,34279721,25860140,0,0,39860139,34279720,25860139,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 186 ⟨0,14000000,86000000,0,0,0,14000000,86000000,0,0⟩ = true)
    : core E T 186 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 186) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 186) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 186) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 186) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 186) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 186) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU187 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 187 ⟨16082782,30074801,28119939,17528096,8194385,16082781,30074800,28119938,17528095,8194384⟩ = true)
    (ha3 : Ultra.pointCheck E T 187 ⟨13312207,24893827,23275728,38518240,0,13312206,24893826,23275727,38518239,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 187 ⟨3359174,6281654,90359174,0,0,3359173,6281653,90359173,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 187 ⟨0,44637871,38834948,11262135,5265048,0,44637870,38834947,11262134,5265047⟩ = true)
    (hb3 : Ultra.pointCheck E T 187 ⟨0,39372823,34254356,26372823,0,0,39372822,34254355,26372822,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 187 ⟨0,13000000,87000000,0,0,0,13000000,87000000,0,0⟩ = true)
    : core E T 187 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 187) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 187) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 187) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 187) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 187) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 187) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU188 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 188 ⟨15935888,29959469,28161901,17648125,8294619,15935887,29959468,28161900,17648124,8294618⟩ = true)
    (ha3 : Ultra.pointCheck E T 188 ⟨13134441,24692748,23211184,38961629,0,13134440,24692747,23211183,38961628,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 188 ⟨3092784,5814433,91092784,0,0,3092783,5814432,91092783,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 188 ⟨0,44258441,38947429,11424579,5369553,0,44258440,38947428,11424578,5369552⟩ = true)
    (hb3 : Ultra.pointCheck E T 188 ⟨0,38888889,34222223,26888889,0,0,38888888,34222222,26888888,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 188 ⟨0,12000000,88000000,0,0,0,12000000,88000000,0,0⟩ = true)
    : core E T 188 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 188) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 188) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 188) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 188) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 188) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 188) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU189 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 189 ⟨15790495,29844035,28202613,17767646,8395213,15790494,29844034,28202612,17767645,8395212⟩ = true)
    (ha3 : Ultra.pointCheck E T 189 ⟨12958132,24490869,23143871,39407131,0,12958131,24490868,23143870,39407130,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 189 ⟨2827764,5344474,91827764,0,0,2827763,5344473,91827763,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 189 ⟨0,43882956,39055831,11586564,5474652,0,43882955,39055830,11586563,5474651⟩ = true)
    (hb3 : Ultra.pointCheck E T 189 ⟨0,38408305,34183392,27408305,0,0,38408304,34183391,27408304,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 189 ⟨0,11000000,89000000,0,0,0,11000000,89000000,0,0⟩ = true)
    : core E T 189 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 189) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 189) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 189) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 189) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 189) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 189) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU190 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 190 ⟨15646586,29728513,28242087,17886655,8496162,15646585,29728512,28242086,17886654,8496161⟩ = true)
    (ha3 : Ultra.pointCheck E T 190 ⟨12783266,24288205,23073795,39854736,0,12783265,24288204,23073794,39854735,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 190 ⟨2564103,4871795,92564103,0,0,2564102,4871794,92564102,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 190 ⟨0,43511368,39160231,11748070,5580333,0,43511367,39160230,11748069,5580332⟩ = true)
    (hb3 : Ultra.pointCheck E T 190 ⟨0,37931035,34137932,27931035,0,0,37931034,34137931,27931034,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 190 ⟨0,10000000,90000000,0,0,0,10000000,90000000,0,0⟩ = true)
    : core E T 190 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 190) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 190) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 190) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 190) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 190) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 190) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU191 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 191 ⟨15504145,29612917,28280336,18005147,8597458,15504144,29612916,28280335,18005146,8597457⟩ = true)
    (ha3 : Ultra.pointCheck E T 191 ⟨12609830,24084776,23000961,40304435,0,12609829,24084775,23000960,40304434,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 191 ⟨2301791,4396420,93301791,0,0,2301790,4396419,93301790,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 191 ⟨0,43143631,39260704,11909081,5686586,0,43143630,39260703,11909080,5686585⟩ = true)
    (hb3 : Ultra.pointCheck E T 191 ⟨0,37457045,34085911,28457045,0,0,37457044,34085910,28457044,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 191 ⟨0,9000000,91000000,0,0,0,9000000,91000000,0,0⟩ = true)
    : core E T 191 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 191) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 191) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 191) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 191) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 191) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 191) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU192 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 192 ⟨15363157,29497261,28317371,18123117,8699097,15363156,29497260,28317370,18123116,8699096⟩ = true)
    (ha3 : Ultra.pointCheck E T 192 ⟨12437811,23880598,22925374,40756219,0,12437810,23880597,22925373,40756218,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 192 ⟨2040817,3918368,94040817,0,0,2040816,3918367,94040816,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 192 ⟨0,42779700,39357324,12069580,5793399,0,42779699,39357323,12069579,5793398⟩ = true)
    (hb3 : Ultra.pointCheck E T 192 ⟨0,36986302,34027398,28986302,0,0,36986301,34027397,28986301,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 192 ⟨0,8000000,92000000,0,0,0,8000000,92000000,0,0⟩ = true)
    : core E T 192 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 192) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 192) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 192) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 192) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 192) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 192) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU193 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 193 ⟨15223606,29381559,28353204,18240562,8801071,15223605,29381558,28353203,18240561,8801070⟩ = true)
    (ha3 : Ultra.pointCheck E T 193 ⟨12267196,23675688,22847039,41210079,0,12267195,23675687,22847038,41210078,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 193 ⟨1781171,3437660,94781171,0,0,1781170,3437659,94781170,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 193 ⟨0,42419530,39450163,12229551,5900759,0,42419529,39450162,12229550,5900758⟩ = true)
    (hb3 : Ultra.pointCheck E T 193 ⟨0,36518772,33962458,29518772,0,0,36518771,33962457,29518771,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 193 ⟨0,7000000,93000000,0,0,0,7000000,93000000,0,0⟩ = true)
    : core E T 193 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 193) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 193) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 193) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 193) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 193) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 193) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU194 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 194 ⟨15085477,29265824,28387849,18357476,8903376,15085476,29265823,28387848,18357475,8903375⟩ = true)
    (ha3 : Ultra.pointCheck E T 194 ⟨12097971,23470064,22765962,41666005,0,12097970,23470063,22765961,41666004,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 194 ⟨1522843,2954315,95522843,0,0,1522842,2954314,95522842,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 194 ⟨0,42063077,39539292,12388979,6008655,0,42063076,39539291,12388978,6008654⟩ = true)
    (hb3 : Ultra.pointCheck E T 194 ⟨0,36054422,33891157,30054422,0,0,36054421,33891156,30054421,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 194 ⟨0,6000000,94000000,0,0,0,6000000,94000000,0,0⟩ = true)
    : core E T 194 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 194) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 194) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 194) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 194) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 194) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 194) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU195 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 195 ⟨14948754,29150069,28421318,18473857,9006005,14948753,29150068,28421317,18473856,9006004⟩ = true)
    (ha3 : Ultra.pointCheck E T 195 ⟨11930124,23263741,22682148,42123989,0,11930123,23263740,22682147,42123988,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 195 ⟨1265823,2468355,96265823,0,0,1265822,2468354,96265822,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 195 ⟨0,41710296,39624782,12547848,6117076,0,41710295,39624781,12547847,6117075⟩ = true)
    (hb3 : Ultra.pointCheck E T 195 ⟨0,35593221,33813560,30593221,0,0,35593220,33813559,30593220,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 195 ⟨0,5000000,95000000,0,0,0,5000000,95000000,0,0⟩ = true)
    : core E T 195 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 195) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 195) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 195) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 195) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 195) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 195) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU196 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 196 ⟨14813422,29034307,28453621,18589699,9108953,14813421,29034306,28453620,18589698,9108952⟩ = true)
    (ha3 : Ultra.pointCheck E T 196 ⟨11763642,23056737,22595603,42584020,0,11763641,23056736,22595602,42584019,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 196 ⟨1010102,1979798,97010102,0,0,1010101,1979797,97010101,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 196 ⟨0,41361146,39706700,12706144,6226011,0,41361145,39706699,12706143,6226010⟩ = true)
    (hb3 : Ultra.pointCheck E T 196 ⟨0,35135136,33729730,31135136,0,0,35135135,33729729,31135135,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 196 ⟨0,4000000,96000000,0,0,0,4000000,96000000,0,0⟩ = true)
    : core E T 196 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 196) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 196) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 196) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 196) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 196) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 196) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU197 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 197 ⟨14679467,28918550,28484772,18705000,9212213,14679466,28918549,28484771,18704999,9212212⟩ = true)
    (ha3 : Ultra.pointCheck E T 197 ⟨11598512,22849068,22506332,43046091,0,11598511,22849067,22506331,43046090,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 197 ⟨755668,1488665,97755668,0,0,755667,1488664,97755667,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 197 ⟨0,41015583,39785116,12863854,6335449,0,41015582,39785115,12863853,6335448⟩ = true)
    (hb3 : Ultra.pointCheck E T 197 ⟨0,34680135,33639731,31680135,0,0,34680134,33639730,31680134,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 197 ⟨0,3000000,97000000,0,0,0,3000000,97000000,0,0⟩ = true)
    : core E T 197 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 197) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 197) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 197) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 197) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 197) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 197) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU198 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 198 ⟨14546874,28802810,28514782,18819756,9315780,14546873,28802809,28514781,18819755,9315779⟩ = true)
    (ha3 : Ultra.pointCheck E T 198 ⟨11434722,22640748,22414341,43510191,0,11434721,22640747,22414340,43510190,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 198 ⟨502513,994975,98502513,0,0,502512,994974,98502512,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 198 ⟨0,40673566,39860094,13020964,6445378,0,40673565,39860093,13020963,6445377⟩ = true)
    (hb3 : Ultra.pointCheck E T 198 ⟨0,34228188,33543625,32228188,0,0,34228187,33543624,32228187,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 198 ⟨0,2000000,98000000,0,0,0,2000000,98000000,0,0⟩ = true)
    : core E T 198 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 198) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 198) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 198) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 198) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 198) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 198) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU199 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 199 ⟨14415628,28687099,28543664,18933964,9419647,14415627,28687098,28543663,18933963,9419646⟩ = true)
    (ha3 : Ultra.pointCheck E T 199 ⟨11272259,22431795,22319636,43976312,0,11272258,22431794,22319635,43976311,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 199 ⟨250627,498747,99250627,0,0,250626,498746,99250626,0,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 199 ⟨0,40335052,39931701,13177462,6555787,0,40335051,39931700,13177461,6555786⟩ = true)
    (hb3 : Ultra.pointCheck E T 199 ⟨0,33779265,33441472,32779265,0,0,33779264,33441471,32779264,0⟩ = true)
    (hb2 : Ultra.pointCheck E T 199 ⟨0,1000000,99000000,0,0,0,1000000,99000000,0,0⟩ = true)
    : core E T 199 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 199) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 199) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 199) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 199) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 199) hb3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b2 199) hb2 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericU200 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 200 ⟨14285715,28571429,28571429,19047620,9523810,14285714,28571428,28571428,19047619,9523809⟩ = true)
    (ha3 : Ultra.pointCheck E T 200 ⟨11111112,22222223,22222223,44444445,0,11111111,22222222,22222222,44444444,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 200 ⟨0,40000000,40000000,13333334,6666667,0,40000000,40000000,13333333,6666666⟩ = true)
    (hb3 : Ultra.pointCheck E T 200 ⟨0,33333334,33333334,33333334,0,0,33333333,33333333,33333333,0⟩ = true)
    : core E T 200 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 200) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 200) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 200) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 200) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU201 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 201 ⟨14157120,28455811,28598090,19160720,9628262,14157119,28455810,28598089,19160719,9628261⟩ = true)
    (ha3 : Ultra.pointCheck E T 201 ⟨10951267,22012047,22122107,44914581,0,10951266,22012046,22122106,44914580,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 201 ⟨0,39747603,39946341,13514848,6791211,0,39747602,39946340,13514847,6791210⟩ = true)
    (hb3 : Ultra.pointCheck E T 201 ⟨0,32945092,33109817,33945092,0,0,32945091,33109816,33945091,0⟩ = true)
    : core E T 201 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 201) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 201) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 201) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 201) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU202 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 202 ⟨14029829,28340255,28623657,19273263,9732998,14029828,28340254,28623656,19273262,9732997⟩ = true)
    (ha3 : Ultra.pointCheck E T 202 ⟨10792714,21801282,22019295,45386710,0,10792713,21801281,22019294,45386709,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 202 ⟨0,39497066,39892037,13694950,6915950,0,39497065,39892036,13694949,6915949⟩ = true)
    (hb3 : Ultra.pointCheck E T 202 ⟨0,32558140,32883721,34558140,0,0,32558139,32883720,34558139,0⟩ = true)
    : core E T 202 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 202) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 202) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 202) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 202) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU203 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 203 ⟨13903829,28224773,28648144,19385244,9838012,13903828,28224772,28648143,19385243,9838011⟩ = true)
    (ha3 : Ultra.pointCheck E T 203 ⟨10635441,21589944,21913793,45860824,0,10635440,21589943,21913792,45860823,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 203 ⟨0,39248376,39837102,13873647,7040876,0,39248375,39837101,13873646,7040875⟩ = true)
    (hb3 : Ultra.pointCheck E T 203 ⟨0,32172471,32655059,35172471,0,0,32172470,32655058,35172470,0⟩ = true)
    : core E T 203 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 203) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 203) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 203) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 203) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU204 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 204 ⟨13779105,28109375,28671562,19496662,9943298,13779104,28109374,28671561,19496661,9943297⟩ = true)
    (ha3 : Ultra.pointCheck E T 204 ⟨10479435,21378046,21805607,46336914,0,10479434,21378045,21805606,46336913,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 204 ⟨0,39001520,39781550,14050948,7165984,0,39001519,39781549,14050947,7165983⟩ = true)
    (hb3 : Ultra.pointCheck E T 204 ⟨0,31788080,32423842,35788080,0,0,31788079,32423841,35788079,0⟩ = true)
    : core E T 204 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 204) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 204) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 204) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 204) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU205 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 205 ⟨13655644,27994071,28693922,19607514,10048851,13655643,27994070,28693921,19607513,10048850⟩ = true)
    (ha3 : Ultra.pointCheck E T 205 ⟨10324685,21165603,21694743,46814971,0,10324684,21165602,21694742,46814970,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 205 ⟨0,38756483,39725395,14226859,7291266,0,38756482,39725394,14226858,7291265⟩ = true)
    (hb3 : Ultra.pointCheck E T 205 ⟨0,31404959,32190083,36404959,0,0,31404958,32190082,36404958,0⟩ = true)
    : core E T 205 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 205) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 205) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 205) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 205) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU206 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 206 ⟨13533433,27878871,28715237,19717796,10154665,13533432,27878870,28715236,19717795,10154664⟩ = true)
    (ha3 : Ultra.pointCheck E T 206 ⟨10171179,20952629,21581208,47294986,0,10171178,20952628,21581207,47294985,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 206 ⟨0,38513250,39668648,14401388,7416715,0,38513249,39668647,14401387,7416714⟩ = true)
    (hb3 : Ultra.pointCheck E T 206 ⟨0,31023103,31953796,37023103,0,0,31023102,31953795,37023102,0⟩ = true)
    : core E T 206 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 206) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 206) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 206) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 206) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU207 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 207 ⟨13412457,27763785,28735518,19827507,10260735,13412456,27763784,28735517,19827506,10260734⟩ = true)
    (ha3 : Ultra.pointCheck E T 207 ⟨10018907,20739137,21465007,47776951,0,10018906,20739136,21465006,47776950,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 207 ⟨0,38271810,39611323,14574543,7542326,0,38271809,39611322,14574542,7542325⟩ = true)
    (hb3 : Ultra.pointCheck E T 207 ⟨0,30642505,31714992,37642505,0,0,30642504,31714991,37642504,0⟩ = true)
    : core E T 207 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 207) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 207) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 207) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 207) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU208 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 208 ⟨13292704,27648823,28754776,19936645,10367055,13292703,27648822,28754775,19936644,10367054⟩ = true)
    (ha3 : Ultra.pointCheck E T 208 ⟨9867857,20525142,21346148,48260855,0,9867856,20525141,21346147,48260854,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 208 ⟨0,38032146,39553432,14746331,7668092,0,38032145,39553431,14746330,7668091⟩ = true)
    (hb3 : Ultra.pointCheck E T 208 ⟨0,30263158,31473685,38263158,0,0,30263157,31473684,38263157,0⟩ = true)
    : core E T 208 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 208) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 208) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 208) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 208) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU209 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 209 ⟨13174160,27533993,28773023,20045206,10473620,13174159,27533992,28773022,20045205,10473619⟩ = true)
    (ha3 : Ultra.pointCheck E T 209 ⟨9718018,20310657,21224636,48746691,0,9718017,20310656,21224635,48746690,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 209 ⟨0,37794247,39494988,14916760,7794007,0,37794246,39494987,14916759,7794006⟩ = true)
    (hb3 : Ultra.pointCheck E T 209 ⟨0,29885058,31229886,38885058,0,0,29885057,31229885,38885057,0⟩ = true)
    : core E T 209 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 209) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 209) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 209) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 209) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU210 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 210 ⟨13056812,27419305,28790271,20153190,10580425,13056811,27419304,28790270,20153189,10580424⟩ = true)
    (ha3 : Ultra.pointCheck E T 210 ⟨9569378,20095694,21100479,49234450,0,9569377,20095693,21100478,49234449,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 210 ⟨0,37558098,39436003,15085836,7920064,0,37558097,39436002,15085835,7920063⟩ = true)
    (hb3 : Ultra.pointCheck E T 210 ⟨0,29508197,30983607,39508197,0,0,29508196,30983606,39508196,0⟩ = true)
    : core E T 210 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 210) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 210) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 210) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 210) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU211 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 211 ⟨12940649,27304768,28806530,20260593,10687463,12940648,27304767,28806529,20260592,10687462⟩ = true)
    (ha3 : Ultra.pointCheck E T 211 ⟨9421928,19880268,20973683,49724123,0,9421927,19880267,20973682,49724122,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 211 ⟨0,37323686,39376489,15253569,8046258,0,37323685,39376488,15253568,8046257⟩ = true)
    (hb3 : Ultra.pointCheck E T 211 ⟨0,29132570,30734861,40132570,0,0,29132569,30734860,40132569,0⟩ = true)
    : core E T 211 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 211) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 211) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 211) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 211) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU212 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 212 ⟨12825656,27190389,28821813,20367415,10794730,12825655,27190388,28821812,20367414,10794729⟩ = true)
    (ha3 : Ultra.pointCheck E T 212 ⟨9275656,19664390,20844254,50215702,0,9275655,19664389,20844253,50215701,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 212 ⟨0,37090998,39316458,15419965,8172581,0,37090997,39316457,15419964,8172580⟩ = true)
    (hb3 : Ultra.pointCheck E T 212 ⟨0,28758170,30483661,40758170,0,0,28758169,30483660,40758169,0⟩ = true)
    : core E T 212 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 212) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 212) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 212) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 212) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU213 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 213 ⟨12711821,27076179,28836130,20473653,10902220,12711820,27076178,28836129,20473652,10902219⟩ = true)
    (ha3 : Ultra.pointCheck E T 213 ⟨9130552,19448074,20712199,50709177,0,9130551,19448073,20712198,50709176,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 213 ⟨0,36860020,39255921,15585031,8299029,0,36860019,39255920,15585030,8299028⟩ = true)
    (hb3 : Ultra.pointCheck E T 213 ⟨0,28384992,30230017,41384992,0,0,28384991,30230016,41384991,0⟩ = true)
    : core E T 213 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 213) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 213) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 213) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 213) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU214 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 214 ⟨12599133,26962143,28849493,20579305,11009929,12599132,26962142,28849492,20579304,11009928⟩ = true)
    (ha3 : Ultra.pointCheck E T 214 ⟨8986604,19231332,20577526,51204540,0,8986603,19231331,20577525,51204539,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 214 ⟨0,36630739,39194891,15748776,8425595,0,36630738,39194890,15748775,8425594⟩ = true)
    (hb3 : Ultra.pointCheck E T 214 ⟨0,28013030,29973942,42013030,0,0,28013029,29973941,42013029,0⟩ = true)
    : core E T 214 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 214) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 214) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 214) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 214) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU215 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 215 ⟨12487578,26848291,28861913,20684371,11117850,12487577,26848290,28861912,20684370,11117849⟩ = true)
    (ha3 : Ultra.pointCheck E T 215 ⟨8843803,19014177,20440240,51701782,0,8843802,19014176,20440239,51701781,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 215 ⟨0,36403143,39133378,15911207,8552274,0,36403142,39133377,15911206,8552273⟩ = true)
    (hb3 : Ultra.pointCheck E T 215 ⟨0,27642277,29715448,42642277,0,0,27642276,29715447,42642276,0⟩ = true)
    : core E T 215 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 215) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 215) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 215) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 215) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU216 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 216 ⟨12377144,26734630,28873401,20788849,11225979,12377143,26734629,28873400,20788848,11225978⟩ = true)
    (ha3 : Ultra.pointCheck E T 216 ⟨8702139,18796619,20300349,52200896,0,8702138,18796618,20300348,52200895,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 216 ⟨0,36177217,39071394,16072332,8679059,0,36177216,39071393,16072331,8679058⟩ = true)
    (hb3 : Ultra.pointCheck E T 216 ⟨0,27272728,29454546,43272728,0,0,27272727,29454545,43272727,0⟩ = true)
    : core E T 216 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 216) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 216) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 216) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 216) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU217 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 217 ⟨12267820,26621168,28883968,20892737,11334310,12267819,26621167,28883967,20892736,11334309⟩ = true)
    (ha3 : Ultra.pointCheck E T 217 ⟨8561600,18578672,20157859,52701871,0,8561599,18578671,20157858,52701870,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 217 ⟨0,35952949,39008950,16232158,8805946,0,35952948,39008949,16232157,8805945⟩ = true)
    (hb3 : Ultra.pointCheck E T 217 ⟨0,26904377,29191248,43904377,0,0,26904376,29191247,43904376,0⟩ = true)
    : core E T 217 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 217) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 217) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 217) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 217) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU218 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 218 ⟨12159593,26507912,28893624,20996034,11442839,12159592,26507911,28893623,20996033,11442838⟩ = true)
    (ha3 : Ultra.pointCheck E T 218 ⟨8422178,18360346,20012778,53204700,0,8422177,18360345,20012777,53204699,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 218 ⟨0,35730327,38946056,16390692,8932927,0,35730326,38946055,16390691,8932926⟩ = true)
    (hb3 : Ultra.pointCheck E T 218 ⟨0,26537217,28925567,44537217,0,0,26537216,28925566,44537216,0⟩ = true)
    : core E T 218 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 218) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 218) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 218) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 218) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU219 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 219 ⟨12052452,26394869,28902382,21098739,11551560,12052451,26394868,28902381,21098738,11551559⟩ = true)
    (ha3 : Ultra.pointCheck E T 219 ⟨8283861,18141655,19865112,53709375,0,8283860,18141654,19865111,53709374,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 219 ⟨0,35509337,38882724,16547943,9059999,0,35509336,38882723,16547942,9059998⟩ = true)
    (hb3 : Ultra.pointCheck E T 219 ⟨0,26171244,28657513,45171244,0,0,26171243,28657512,45171243,0⟩ = true)
    : core E T 219 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 219) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 219) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 219) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 219) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU220 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 220 ⟨11946385,26282047,28910251,21200851,11660468,11946384,26282046,28910250,21200850,11660467⟩ = true)
    (ha3 : Ultra.pointCheck E T 220 ⟨8146640,17922607,19714868,54215886,0,8146639,17922606,19714867,54215885,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 220 ⟨0,35289966,38818963,16703918,9187155,0,35289965,38818962,16703917,9187154⟩ = true)
    (hb3 : Ultra.pointCheck E T 220 ⟨0,25806452,28387097,45806452,0,0,25806451,28387096,45806451,0⟩ = true)
    : core E T 220 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 220) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 220) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 220) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 220) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU221 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 221 ⟨11841381,26169451,28917243,21302369,11769559,11841380,26169450,28917242,21302368,11769558⟩ = true)
    (ha3 : Ultra.pointCheck E T 221 ⟨8010505,17703216,19562054,54724226,0,8010504,17703215,19562053,54724225,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 221 ⟨0,35072203,38754785,16858624,9314390,0,35072202,38754784,16858623,9314389⟩ = true)
    (hb3 : Ultra.pointCheck E T 221 ⟨0,25442835,28114332,46442835,0,0,25442834,28114331,46442834,0⟩ = true)
    : core E T 221 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 221) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 221) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 221) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 221) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU222 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 222 ⟨11737427,26057088,28923368,21403292,11878827,11737426,26057087,28923367,21403291,11878826⟩ = true)
    (ha3 : Ultra.pointCheck E T 222 ⟨7875447,17483492,19406676,55234386,0,7875446,17483491,19406675,55234385,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 222 ⟨0,34856035,38690199,17012069,9441699,0,34856034,38690198,17012068,9441698⟩ = true)
    (hb3 : Ultra.pointCheck E T 222 ⟨0,25080386,27839229,47080386,0,0,25080385,27839228,47080385,0⟩ = true)
    : core E T 222 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 222) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 222) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 222) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 222) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU223 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 223 ⟨11634514,25944965,28928636,21503620,11988268,11634513,25944964,28928635,21503619,11988267⟩ = true)
    (ha3 : Ultra.pointCheck E T 223 ⟨7741456,17263446,19248743,55746357,0,7741455,17263445,19248742,55746356,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 223 ⟨0,34641449,38625216,17164261,9569076,0,34641448,38625215,17164260,9569075⟩ = true)
    (hb3 : Ultra.pointCheck E T 223 ⟨0,24719102,27561798,47719102,0,0,24719101,27561797,47719101,0⟩ = true)
    : core E T 223 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 223) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 223) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 223) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 223) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU224 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 224 ⟨11532629,25833088,28933059,21603351,12097877,11532628,25833087,28933058,21603350,12097876⟩ = true)
    (ha3 : Ultra.pointCheck E T 224 ⟨7608522,17043089,19088259,56260132,0,7608521,17043088,19088258,56260131,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 224 ⟨0,34428433,38559845,17315207,9696516,0,34428432,38559844,17315206,9696515⟩ = true)
    (hb3 : Ultra.pointCheck E T 224 ⟨0,24358975,27282052,48358975,0,0,24358974,27282051,48358974,0⟩ = true)
    : core E T 224 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 224) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 224) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 224) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 224) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU225 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 225 ⟨11431762,25721463,28936646,21702484,12207648,11431761,25721462,28936645,21702483,12207647⟩ = true)
    (ha3 : Ultra.pointCheck E T 225 ⟨7476636,16822430,18925234,56775701,0,7476635,16822429,18925233,56775700,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 225 ⟨0,34216975,38494097,17464915,9824015,0,34216974,38494096,17464914,9824014⟩ = true)
    (hb3 : Ultra.pointCheck E T 225 ⟨0,24000000,27000000,49000000,0,0,24000000,27000000,49000000,0⟩ = true)
    : core E T 225 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 225) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 225) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 225) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 225) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU226 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 226 ⟨11331901,25610096,28939408,21801021,12317577,11331900,25610095,28939407,21801020,12317576⟩ = true)
    (ha3 : Ultra.pointCheck E T 226 ⟨7345789,16601482,18759674,57293058,0,7345788,16601481,18759673,57293057,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 226 ⟨0,34007063,38427981,17613392,9951567,0,34007062,38427980,17613391,9951566⟩ = true)
    (hb3 : Ultra.pointCheck E T 226 ⟨0,23642173,26715655,49642173,0,0,23642172,26715654,49642172,0⟩ = true)
    : core E T 226 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 226) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 226) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 226) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 226) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU227 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 227 ⟨11233036,25498992,28941356,21898959,12427660,11233035,25498991,28941355,21898958,12427659⟩ = true)
    (ha3 : Ultra.pointCheck E T 227 ⟨7215971,16380252,18591586,57812193,0,7215970,16380251,18591585,57812192,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 227 ⟨0,33798684,38361506,17760645,10079166,0,33798683,38361505,17760644,10079165⟩ = true)
    (hb3 : Ultra.pointCheck E T 227 ⟨0,23285487,26429028,50285487,0,0,23285486,26429027,50285486,0⟩ = true)
    : core E T 227 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 227) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 227) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 227) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 227) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU228 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 228 ⟨11135157,25388157,28942499,21996299,12537891,11135156,25388156,28942498,21996298,12537890⟩ = true)
    (ha3 : Ultra.pointCheck E T 228 ⟨7087173,16158753,18420979,58333098,0,7087172,16158752,18420978,58333097,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 228 ⟨0,33591827,38294682,17906683,10206810,0,33591826,38294681,17906682,10206809⟩ = true)
    (hb3 : Ultra.pointCheck E T 228 ⟨0,22929937,26140128,50929937,0,0,22929936,26140127,50929936,0⟩ = true)
    : core E T 228 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 228) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 228) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 228) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 228) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU229 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 229 ⟨11038252,25277596,28942848,22093041,12648266,11038251,25277595,28942847,22093040,12648265⟩ = true)
    (ha3 : Ultra.pointCheck E T 229 ⟨6959386,15936994,18247858,58855765,0,6959385,15936993,18247857,58855764,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 229 ⟨0,33386479,38227518,18051513,10334491,0,33386478,38227517,18051512,10334490⟩ = true)
    (hb3 : Ultra.pointCheck E T 229 ⟨0,22575517,25848967,51575517,0,0,22575516,25848966,51575516,0⟩ = true)
    : core E T 229 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 229) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 229) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 229) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 229) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU230 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 230 ⟨10942311,25167315,28942412,22189183,12758780,10942310,25167314,28942411,22189182,12758779⟩ = true)
    (ha3 : Ultra.pointCheck E T 230 ⟨6832602,15714983,18072231,59380186,0,6832601,15714982,18072230,59380185,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 230 ⟨0,33182629,38160024,18195142,10462207,0,33182628,38160023,18195141,10462206⟩ = true)
    (hb3 : Ultra.pointCheck E T 230 ⟨0,22222223,25555556,52222223,0,0,22222222,25555555,52222222,0⟩ = true)
    : core E T 230 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 230) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 230) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 230) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 230) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU231 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 231 ⟨10847324,25057319,28941203,22284726,12869430,10847323,25057318,28941202,22284725,12869429⟩ = true)
    (ha3 : Ultra.pointCheck E T 231 ⟨6706811,15492732,17894106,59906353,0,6706810,15492731,17894105,59906352,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 231 ⟨0,32980266,38092207,18337578,10589951,0,32980265,38092206,18337577,10589950⟩ = true)
    (hb3 : Ultra.pointCheck E T 231 ⟨0,21870048,25259905,52870048,0,0,21870047,25259904,52870047,0⟩ = true)
    : core E T 231 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 231) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 231) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 231) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 231) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU232 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 232 ⟨10753281,24947612,28939229,22379671,12980209,10753280,24947611,28939228,22379670,12980208⟩ = true)
    (ha3 : Ultra.pointCheck E T 232 ⟨6582005,15270250,17713490,60434258,0,6582004,15270249,17713489,60434257,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 232 ⟨0,32779377,38024077,18478828,10717720,0,32779376,38024076,18478827,10717719⟩ = true)
    (hb3 : Ultra.pointCheck E T 232 ⟨0,21518988,24962026,53518988,0,0,21518987,24962025,53518987,0⟩ = true)
    : core E T 232 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 232) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 232) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 232) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 232) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU233 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 233 ⟨10660171,24838199,28936501,22474016,13091115,10660170,24838198,28936500,22474015,13091114⟩ = true)
    (ha3 : Ultra.pointCheck E T 233 ⟨6458174,15047545,17530390,60963893,0,6458173,15047544,17530389,60963892,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 233 ⟨0,32579951,37955643,18618899,10845509,0,32579950,37955642,18618898,10845508⟩ = true)
    (hb3 : Ultra.pointCheck E T 233 ⟨0,21169037,24661928,54169037,0,0,21169036,24661927,54169036,0⟩ = true)
    : core E T 233 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 233) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 233) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 233) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 233) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU234 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 234 ⟨10567985,24729085,28933029,22567763,13202141,10567984,24729084,28933028,22567762,13202140⟩ = true)
    (ha3 : Ultra.pointCheck E T 234 ⟨6335311,14824628,17344814,61495249,0,6335310,14824627,17344813,61495248,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 234 ⟨0,32381977,37886912,18757800,10973313,0,32381976,37886911,18757799,10973312⟩ = true)
    (hb3 : Ultra.pointCheck E T 234 ⟨0,20820190,24359622,54820190,0,0,20820189,24359621,54820189,0⟩ = true)
    : core E T 234 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 234) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 234) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 234) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 234) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU235 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 235 ⟨10476712,24620274,28928821,22660910,13313285,10476711,24620273,28928820,22660909,13313284⟩ = true)
    (ha3 : Ultra.pointCheck E T 235 ⟨6213407,14601506,17156770,62028319,0,6213406,14601505,17156769,62028318,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 235 ⟨0,32185442,37817895,18895537,11101128,0,32185441,37817894,18895536,11101127⟩ = true)
    (hb3 : Ultra.pointCheck E T 235 ⟨0,20472441,24055119,55472441,0,0,20472440,24055118,55472440,0⟩ = true)
    : core E T 235 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 235) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 235) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 235) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 235) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU236 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 236 ⟨10386344,24511770,28923889,22753459,13424541,10386343,24511769,28923888,22753458,13424540⟩ = true)
    (ha3 : Ultra.pointCheck E T 236 ⟨6092453,14378190,16966264,62563095,0,6092452,14378189,16966263,62563094,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 236 ⟨0,31990337,37748597,19032118,11228950,0,31990336,37748596,19032117,11228949⟩ = true)
    (hb3 : Ultra.pointCheck E T 236 ⟨0,20125787,23748428,56125787,0,0,20125786,23748427,56125786,0⟩ = true)
    : core E T 236 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 236) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 236) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 236) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 236) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU237 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 237 ⟨10296869,24403578,28918240,22845410,13535906,10296868,24403577,28918239,22845409,13535905⟩ = true)
    (ha3 : Ultra.pointCheck E T 237 ⟨5972442,14154687,16773304,63099570,0,5972441,14154686,16773303,63099569,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 237 ⟨0,31796649,37679029,19167550,11356774,0,31796648,37679028,19167549,11356773⟩ = true)
    (hb3 : Ultra.pointCheck E T 237 ⟨0,19780220,23439561,56780220,0,0,19780219,23439560,56780219,0⟩ = true)
    : core E T 237 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 237) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 237) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 237) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 237) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU238 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 238 ⟨10208278,24295702,28911885,22936763,13647374,10208277,24295701,28911884,22936762,13647373⟩ = true)
    (ha3 : Ultra.pointCheck E T 238 ⟨5853364,13931006,16577897,63637734,0,5853363,13931005,16577896,63637733,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 238 ⟨0,31604368,37609198,19301841,11484596,0,31604367,37609197,19301840,11484595⟩ = true)
    (hb3 : Ultra.pointCheck E T 238 ⟨0,19435737,23128527,57435737,0,0,19435736,23128526,57435736,0⟩ = true)
    : core E T 238 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 238) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 238) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 238) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 238) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU239 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 239 ⟨10120563,24188146,28904834,23027518,13758942,10120562,24188145,28904833,23027517,13758941⟩ = true)
    (ha3 : Ultra.pointCheck E T 239 ⟨5735212,13707157,16380052,64177581,0,5735211,13707156,16380051,64177580,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 239 ⟨0,31413482,37539111,19434998,11612411,0,31413481,37539110,19434997,11612410⟩ = true)
    (hb3 : Ultra.pointCheck E T 239 ⟨0,19092332,22815337,58092332,0,0,19092331,22815336,58092331,0⟩ = true)
    : core E T 239 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 239) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 239) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 239) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 239) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]


end Reservations.Exterior.CertKernel.Ultra
