import Reservations.UltraPairing

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericU240 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 240 ⟨10033714,24080912,28897095,23117676,13870606,10033713,24080911,28897094,23117675,13870605⟩ = true)
    (ha3 : Ultra.pointCheck E T 240 ⟨5617978,13483147,16179776,64719102,0,5617977,13483146,16179775,64719101,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 240 ⟨0,31223981,37468777,19567028,11740217,0,31223980,37468776,19567027,11740216⟩ = true)
    (hb3 : Ultra.pointCheck E T 240 ⟨0,18750000,22500000,58750000,0,0,18750000,22500000,58750000,0⟩ = true)
    : core E T 240 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 240) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 240) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 240) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 240) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU241 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 241 ⟨9947721,23974006,28888677,23207238,13982361,9947720,23974005,28888676,23207237,13982360⟩ = true)
    (ha3 : Ultra.pointCheck E T 241 ⟨5501653,13258984,15977075,65262289,0,5501652,13258983,15977074,65262288,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 241 ⟨0,31035853,37398202,19697939,11868008,0,31035852,37398201,19697938,11868007⟩ = true)
    (hb3 : Ultra.pointCheck E T 241 ⟨0,18408737,22182528,59408737,0,0,18408736,22182527,59408736,0⟩ = true)
    : core E T 241 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 241) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 241) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 241) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 241) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU242 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 242 ⟨9862575,23867430,28879591,23296203,14094203,9862574,23867429,28879590,23296202,14094202⟩ = true)
    (ha3 : Ultra.pointCheck E T 242 ⟨5386230,13034677,15771959,65807136,0,5386229,13034676,15771958,65807135,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 242 ⟨0,30849088,37327396,19827737,11995781,0,30849087,37327395,19827736,11995780⟩ = true)
    (hb3 : Ultra.pointCheck E T 242 ⟨0,18068536,21862929,60068536,0,0,18068535,21862928,60068535,0⟩ = true)
    : core E T 242 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 242) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 242) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 242) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 242) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU243 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 243 ⟨9778267,23761189,28869844,23384574,14206129,9778266,23761188,28869843,23384573,14206128⟩ = true)
    (ha3 : Ultra.pointCheck E T 243 ⟨5271701,12810233,15564433,66353635,0,5271700,12810232,15564432,66353634,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 243 ⟨0,30663675,37256365,19956431,12123532,0,30663674,37256364,19956430,12123531⟩ = true)
    (hb3 : Ultra.pointCheck E T 243 ⟨0,17729394,21541214,60729394,0,0,17729393,21541213,60729393,0⟩ = true)
    : core E T 243 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 243) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 243) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 243) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 243) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU244 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 244 ⟨9694789,23655284,28859446,23472350,14318134,9694788,23655283,28859445,23472349,14318133⟩ = true)
    (ha3 : Ultra.pointCheck E T 244 ⟨5158058,12585661,15354506,66901776,0,5158057,12585660,15354505,66901775,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 244 ⟨0,30479603,37185116,20084027,12251256,0,30479602,37185115,20084026,12251255⟩ = true)
    (hb3 : Ultra.pointCheck E T 244 ⟨0,17391305,21217392,61391305,0,0,17391304,21217391,61391304,0⟩ = true)
    : core E T 244 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 244) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 244) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 244) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 244) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU245 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 245 ⟨9612131,23549720,28848406,23559532,14430214,9612130,23549719,28848405,23559531,14430213⟩ = true)
    (ha3 : Ultra.pointCheck E T 245 ⟨5045293,12360968,15142186,67451554,0,5045292,12360967,15142185,67451553,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 245 ⟨0,30296862,37113656,20210532,12378951,0,30296861,37113655,20210531,12378950⟩ = true)
    (hb3 : Ultra.pointCheck E T 245 ⟨0,17054264,20891473,62054264,0,0,17054263,20891472,62054263,0⟩ = true)
    : core E T 245 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 245) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 245) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 245) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 245) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU246 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 246 ⟨9530284,23444499,28836733,23646121,14542365,9530283,23444498,28836732,23646120,14542364⟩ = true)
    (ha3 : Ultra.pointCheck E T 246 ⟨4933400,12136162,14927480,68002961,0,4933399,12136161,14927479,68002960,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 246 ⟨0,30115442,37041994,20335954,12506612,0,30115441,37041993,20335953,12506611⟩ = true)
    (hb3 : Ultra.pointCheck E T 246 ⟨0,16718267,20563468,62718267,0,0,16718266,20563467,62718266,0⟩ = true)
    : core E T 246 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 246) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 246) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 246) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 246) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU247 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 247 ⟨9449241,23339624,28824436,23732119,14654583,9449240,23339623,28824435,23732118,14654582⟩ = true)
    (ha3 : Ultra.pointCheck E T 247 ⟨4822369,11911251,14710395,68555988,0,4822368,11911250,14710394,68555987,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 247 ⟨0,29935332,36970134,20460300,12634236,0,29935331,36970133,20460299,12634235⟩ = true)
    (hb3 : Ultra.pointCheck E T 247 ⟨0,16383308,20233385,63383308,0,0,16383307,20233384,63383307,0⟩ = true)
    : core E T 247 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 247) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 247) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 247) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 247) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU248 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 248 ⟨9368992,23235098,28811522,23817525,14766866,9368991,23235097,28811521,23817524,14766865⟩ = true)
    (ha3 : Ultra.pointCheck E T 248 ⟨4712194,11686241,14490939,69110628,0,4712193,11686240,14490938,69110627,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 248 ⟨0,29756521,36898086,20583577,12761818,0,29756520,36898085,20583576,12761817⟩ = true)
    (hb3 : Ultra.pointCheck E T 248 ⟨0,16049383,19901235,64049383,0,0,16049382,19901234,64049382,0⟩ = true)
    : core E T 248 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 248) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 248) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 248) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 248) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU249 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 249 ⟨9289528,23130925,28798001,23902341,14879207,9289527,23130924,28798000,23902340,14879206⟩ = true)
    (ha3 : Ultra.pointCheck E T 249 ⟨4602868,11461140,14269119,69666875,0,4602867,11461139,14269118,69666874,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 249 ⟨0,29578999,36825854,20705793,12889356,0,29578998,36825853,20705792,12889355⟩ = true)
    (hb3 : Ultra.pointCheck E T 249 ⟨0,15716487,19567027,64716487,0,0,15716486,19567026,64716486,0⟩ = true)
    : core E T 249 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 249) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 249) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 249) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 249) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU250 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 250 ⟨9210842,23027105,28783882,23986568,14991605,9210841,23027104,28783881,23986567,14991604⟩ = true)
    (ha3 : Ultra.pointCheck E T 250 ⟨4494383,11235956,14044944,70224720,0,4494382,11235955,14044943,70224719,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 250 ⟨0,29402757,36753446,20826953,13016846,0,29402756,36753445,20826952,13016845⟩ = true)
    (hb3 : Ultra.pointCheck E T 250 ⟨0,15384616,19230770,65384616,0,0,15384615,19230769,65384615,0⟩ = true)
    : core E T 250 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 250) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 250) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 250) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 250) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU251 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 251 ⟨9132926,22923643,28769172,24070207,15104055,9132925,22923642,28769171,24070206,15104054⟩ = true)
    (ha3 : Ultra.pointCheck E T 251 ⟨4386731,11010694,13818421,70784155,0,4386730,11010693,13818420,70784154,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 251 ⟨0,29227784,36680869,20947066,13144284,0,29227783,36680868,20947065,13144283⟩ = true)
    (hb3 : Ultra.pointCheck E T 251 ⟨0,15053764,18892474,66053764,0,0,15053763,18892473,66053763,0⟩ = true)
    : core E T 251 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 251) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 251) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 251) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 251) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU252 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 252 ⟨9055770,22820540,28753880,24153259,15216554,9055769,22820539,28753879,24153258,15216553⟩ = true)
    (ha3 : Ultra.pointCheck E T 252 ⟨4279906,10785363,13589558,71345175,0,4279905,10785362,13589557,71345174,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 252 ⟨0,29054070,36608128,21066138,13271667,0,29054069,36608127,21066137,13271666⟩ = true)
    (hb3 : Ultra.pointCheck E T 252 ⟨0,14723927,18552148,66723927,0,0,14723926,18552147,66723926,0⟩ = true)
    : core E T 252 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 252) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 252) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 252) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 252) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU253 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 253 ⟨8979367,22717798,28738015,24235726,15329097,8979366,22717797,28738014,24235725,15329096⟩ = true)
    (ha3 : Ultra.pointCheck E T 253 ⟨4173901,10559969,13358361,71907771,0,4173900,10559968,13358360,71907770,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 253 ⟨0,28881605,36535230,21184176,13398991,0,28881604,36535229,21184175,13398990⟩ = true)
    (hb3 : Ultra.pointCheck E T 253 ⟨0,14395100,18209801,67395100,0,0,14395099,18209800,67395099,0⟩ = true)
    : core E T 253 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 253) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 253) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 253) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 253) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU254 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 254 ⟨8903709,22615421,28721584,24317608,15441681,8903708,22615420,28721583,24317607,15441680⟩ = true)
    (ha3 : Ultra.pointCheck E T 254 ⟨4068709,10334519,13124839,72471935,0,4068708,10334518,13124838,72471934,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 254 ⟨0,28710379,36462181,21301187,13526254,0,28710378,36462180,21301186,13526253⟩ = true)
    (hb3 : Ultra.pointCheck E T 254 ⟨0,14067279,17865444,68067279,0,0,14067278,17865443,68067278,0⟩ = true)
    : core E T 254 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 254) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 254) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 254) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 254) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU255 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 255 ⟨8828788,22513409,28704596,24398907,15554303,8828787,22513408,28704595,24398906,15554302⟩ = true)
    (ha3 : Ultra.pointCheck E T 255 ⟨3964322,10109019,12889000,73037662,0,3964321,10109018,12888999,73037661,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 255 ⟨0,28540383,36388988,21417179,13653452,0,28540382,36388987,21417178,13653451⟩ = true)
    (hb3 : Ultra.pointCheck E T 255 ⟨0,13740459,17519084,68740459,0,0,13740458,17519083,68740458,0⟩ = true)
    : core E T 255 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 255) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 255) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 255) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 255) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU256 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 256 ⟨8754596,22411765,28687059,24479624,15666959,8754595,22411764,28687058,24479623,15666958⟩ = true)
    (ha3 : Ultra.pointCheck E T 256 ⟨3860733,9883477,12650850,73604942,0,3860732,9883476,12650849,73604941,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 256 ⟨0,28371606,36315656,21532158,13780581,0,28371605,36315655,21532157,13780580⟩ = true)
    (hb3 : Ultra.pointCheck E T 256 ⟨0,13414635,17170732,69414635,0,0,13414634,17170731,69414634,0⟩ = true)
    : core E T 256 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 256) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 256) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 256) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 256) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU257 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 257 ⟨8681125,22310491,28668981,24559760,15779646,8681124,22310490,28668980,24559759,15779645⟩ = true)
    (ha3 : Ultra.pointCheck E T 257 ⟨3757937,9657897,12410398,74173770,0,3757936,9657896,12410397,74173769,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 257 ⟨0,28204040,36242192,21646131,13907639,0,28204039,36242191,21646130,13907638⟩ = true)
    (hb3 : Ultra.pointCheck E T 257 ⟨0,13089803,16820396,70089803,0,0,13089802,16820395,70089802,0⟩ = true)
    : core E T 257 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 257) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 257) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 257) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 257) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU258 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 258 ⟨8608368,22209588,28650369,24639317,15892360,8608367,22209587,28650368,24639316,15892359⟩ = true)
    (ha3 : Ultra.pointCheck E T 258 ⟨3655926,9432288,12167651,74744138,0,3655925,9432287,12167650,74744137,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 258 ⟨0,28037675,36168600,21759105,14034623,0,28037674,36168599,21759104,14034622⟩ = true)
    (hb3 : Ultra.pointCheck E T 258 ⟨0,12765958,16468086,70765958,0,0,12765957,16468085,70765957,0⟩ = true)
    : core E T 258 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 258) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 258) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 258) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 258) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU259 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 259 ⟨8536317,22109059,28631232,24718297,16005097,8536316,22109058,28631231,24718296,16005096⟩ = true)
    (ha3 : Ultra.pointCheck E T 259 ⟨3554693,9206654,11922617,75316039,0,3554692,9206653,11922616,75316038,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 259 ⟨0,27872500,36094887,21871086,14161529,0,27872499,36094886,21871085,14161528⟩ = true)
    (hb3 : Ultra.pointCheck E T 259 ⟨0,12443096,16113809,71443096,0,0,12443095,16113808,71443095,0⟩ = true)
    : core E T 259 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 259) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 259) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 259) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 259) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU260 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 260 ⟨8464964,22008906,28611577,24796700,16117855,8464963,22008905,28611576,24796699,16117854⟩ = true)
    (ha3 : Ultra.pointCheck E T 260 ⟨3454232,8981002,11675303,75889465,0,3454231,8981001,11675302,75889464,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 260 ⟨0,27708507,36021059,21982082,14288354,0,27708506,36021058,21982081,14288353⟩ = true)
    (hb3 : Ultra.pointCheck E T 260 ⟨0,12121213,15757576,72121213,0,0,12121212,15757575,72121212,0⟩ = true)
    : core E T 260 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 260) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 260) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 260) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 260) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU261 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 261 ⟨8394302,21909128,28591412,24874529,16230630,8394301,21909127,28591411,24874528,16230629⟩ = true)
    (ha3 : Ultra.pointCheck E T 261 ⟨3354536,8755339,11425717,76464410,0,3354535,8755338,11425716,76464409,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 261 ⟨0,27545686,35947121,22092100,14415095,0,27545685,35947120,22092099,14415094⟩ = true)
    (hb3 : Ultra.pointCheck E T 261 ⟨0,11800303,15399395,72800303,0,0,11800302,15399394,72800302,0⟩ = true)
    : core E T 261 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 261) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 261) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 261) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 261) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU262 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 262 ⟨8324325,21809729,28570745,24951784,16343419,8324324,21809728,28570744,24951783,16343418⟩ = true)
    (ha3 : Ultra.pointCheck E T 262 ⟨3255599,8529669,11173867,77040867,0,3255598,8529668,11173866,77040866,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 262 ⟨0,27384029,35873078,22201145,14541750,0,27384028,35873077,22201144,14541749⟩ = true)
    (hb3 : Ultra.pointCheck E T 262 ⟨0,11480363,15039275,73480363,0,0,11480362,15039274,73480362,0⟩ = true)
    : core E T 262 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 262) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 262) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 262) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 262) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU263 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 263 ⟨8255023,21710710,28549583,25028468,16456218,8255022,21710709,28549582,25028467,16456217⟩ = true)
    (ha3 : Ultra.pointCheck E T 263 ⟨3157415,8304000,10919760,77618828,0,3157414,8303999,10919759,77618827,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 263 ⟨0,27223525,35798936,22309225,14668316,0,27223524,35798935,22309224,14668315⟩ = true)
    (hb3 : Ultra.pointCheck E T 263 ⟨0,11161388,14677225,74161388,0,0,11161387,14677224,74161387,0⟩ = true)
    : core E T 263 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 263) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 263) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 263) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 263) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU264 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 264 ⟨8186391,21612071,28527934,25104582,16569024,8186390,21612070,28527933,25104581,16569023⟩ = true)
    (ha3 : Ultra.pointCheck E T 264 ⟨3059976,8078336,10663403,78198287,0,3059975,8078335,10663402,78198286,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 264 ⟨0,27064166,35724699,22416347,14794789,0,27064165,35724698,22416346,14794788⟩ = true)
    (hb3 : Ultra.pointCheck E T 264 ⟨0,10843374,14313254,74843374,0,0,10843373,14313253,74843373,0⟩ = true)
    : core E T 264 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 264) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 264) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 264) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 264) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU265 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 265 ⟨8118421,21513815,28505805,25180127,16681835,8118420,21513814,28505804,25180126,16681834⟩ = true)
    (ha3 : Ultra.pointCheck E T 265 ⟨2963277,7852683,10404805,78779236,0,2963276,7852682,10404804,78779235,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 265 ⟨0,26905943,35650375,22522517,14921167,0,26905942,35650374,22522516,14921166⟩ = true)
    (hb3 : Ultra.pointCheck E T 265 ⟨0,10526316,13947369,75526316,0,0,10526315,13947368,75526315,0⟩ = true)
    : core E T 265 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 265) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 265) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 265) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 265) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU266 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 266 ⟨8051106,21415942,28483202,25255106,16794646,8051105,21415941,28483201,25255105,16794645⟩ = true)
    (ha3 : Ultra.pointCheck E T 266 ⟨2867311,7627048,10143973,79361670,0,2867310,7627047,10143972,79361669,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 266 ⟨0,26748847,35575966,22627741,15047448,0,26748846,35575965,22627740,15047447⟩ = true)
    (hb3 : Ultra.pointCheck E T 266 ⟨0,10210211,13579580,76210211,0,0,10210210,13579579,76210210,0⟩ = true)
    : core E T 266 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 266) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 266) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 266) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 266) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU267 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 267 ⟨7984440,21318453,28460135,25329520,16907455,7984439,21318452,28460134,25329519,16907454⟩ = true)
    (ha3 : Ultra.pointCheck E T 267 ⟨2772073,7401434,9880915,79945580,0,2772072,7401433,9880914,79945579,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 267 ⟨0,26592868,35501479,22732027,15173628,0,26592867,35501478,22732026,15173627⟩ = true)
    (hb3 : Ultra.pointCheck E T 267 ⟨0,9895053,13209896,76895053,0,0,9895052,13209895,76895052,0⟩ = true)
    : core E T 267 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 267) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 267) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 267) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 267) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU268 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 268 ⟨7918415,21221350,28436609,25403371,17020258,7918414,21221349,28436608,25403370,17020257⟩ = true)
    (ha3 : Ultra.pointCheck E T 268 ⟨2677556,7175849,9615637,80530960,0,2677555,7175848,9615636,80530959,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 268 ⟨0,26437998,35426918,22835381,15299705,0,26437997,35426917,22835380,15299704⟩ = true)
    (hb3 : Ultra.pointCheck E T 268 ⟨0,9580839,12838324,77580839,0,0,9580838,12838323,77580838,0⟩ = true)
    : core E T 268 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 268) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 268) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 268) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 268) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU269 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 269 ⟨7853024,21124633,28412632,25476660,17133054,7853023,21124632,28412631,25476659,17133053⟩ = true)
    (ha3 : Ultra.pointCheck E T 269 ⟨2583754,6950297,9348149,81117803,0,2583753,6950296,9348148,81117802,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 269 ⟨0,26284229,35352288,22937809,15425676,0,26284228,35352287,22937808,15425675⟩ = true)
    (hb3 : Ultra.pointCheck E T 269 ⟨0,9267564,12464873,78267564,0,0,9267563,12464872,78267563,0⟩ = true)
    : core E T 269 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 269) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 269) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 269) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 269) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU270 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 270 ⟨7788261,21028304,28388210,25549389,17245838,7788260,21028303,28388209,25549388,17245837⟩ = true)
    (ha3 : Ultra.pointCheck E T 270 ⟨2490661,6724783,9078456,81706103,0,2490660,6724782,9078455,81706102,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 270 ⟨0,26131551,35277594,23039318,15551540,0,26131550,35277593,23039317,15551539⟩ = true)
    (hb3 : Ultra.pointCheck E T 270 ⟨0,8955224,12089553,78955224,0,0,8955223,12089552,78955223,0⟩ = true)
    : core E T 270 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 270) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 270) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 270) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 270) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU271 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 271 ⟨7724119,20932363,28363352,25621561,17358608,7724118,20932362,28363351,25621560,17358607⟩ = true)
    (ha3 : Ultra.pointCheck E T 271 ⟨2398270,6499312,8806568,82295852,0,2398269,6499311,8806567,82295851,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 271 ⟨0,25979956,35202840,23139914,15677292,0,25979955,35202839,23139913,15677291⟩ = true)
    (hb3 : Ultra.pointCheck E T 271 ⟨0,8643816,11712370,79643816,0,0,8643815,11712369,79643815,0⟩ = true)
    : core E T 271 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 271) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 271) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 271) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 271) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU272 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 272 ⟨7660592,20836811,28338062,25693177,17471360,7660591,20836810,28338061,25693176,17471359⟩ = true)
    (ha3 : Ultra.pointCheck E T 272 ⟨2306578,6273890,8532490,82887044,0,2306577,6273889,8532489,82887043,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 272 ⟨0,25829435,35128032,23239604,15802931,0,25829434,35128031,23239603,15802930⟩ = true)
    (hb3 : Ultra.pointCheck E T 272 ⟨0,8333334,11333334,80333334,0,0,8333333,11333333,80333333,0⟩ = true)
    : core E T 272 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 272) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 272) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 272) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 272) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU273 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 273 ⟨7597674,20741648,28312350,25764238,17584093,7597673,20741647,28312349,25764237,17584092⟩ = true)
    (ha3 : Ultra.pointCheck E T 273 ⟨2215576,6048522,8256232,83479673,0,2215575,6048521,8256231,83479672,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 273 ⟨0,25679980,35053173,23338394,15928454,0,25679979,35053172,23338393,15928453⟩ = true)
    (hb3 : Ultra.pointCheck E T 273 ⟨0,8023775,10952452,81023775,0,0,8023774,10952451,81023774,0⟩ = true)
    : core E T 273 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 273) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 273) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 273) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 273) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU274 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 274 ⟨7535357,20646876,28286220,25834748,17696802,7535356,20646875,28286219,25834747,17696801⟩ = true)
    (ha3 : Ultra.pointCheck E T 274 ⟨2125260,5823212,7977800,84073731,0,2125259,5823211,7977799,84073730,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 274 ⟨0,25531583,34978268,23436291,16053860,0,25531582,34978267,23436290,16053859⟩ = true)
    (hb3 : Ultra.pointCheck E T 274 ⟨0,7715134,10569733,81715134,0,0,7715133,10569732,81715133,0⟩ = true)
    : core E T 274 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 274) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 274) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 274) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 274) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU275 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 275 ⟨7473635,20552495,28259680,25904707,17809486,7473634,20552494,28259679,25904706,17809485⟩ = true)
    (ha3 : Ultra.pointCheck E T 275 ⟨2035624,5597965,7697202,84669212,0,2035623,5597964,7697201,84669211,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 275 ⟨0,25384235,34903322,23533301,16179144,0,25384234,34903321,23533300,16179143⟩ = true)
    (hb3 : Ultra.pointCheck E T 275 ⟨0,7407408,10185186,82407408,0,0,7407407,10185185,82407407,0⟩ = true)
    : core E T 275 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 275) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 275) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 275) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 275) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU276 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 276 ⟨7412502,20458505,28232737,25974118,17922141,7412501,20458504,28232736,25974117,17922140⟩ = true)
    (ha3 : Ultra.pointCheck E T 276 ⟨1946662,5372786,7414445,85266109,0,1946661,5372785,7414444,85266108,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 276 ⟨0,25237927,34828339,23629430,16304307,0,25237926,34828338,23629429,16304306⟩ = true)
    (hb3 : Ultra.pointCheck E T 276 ⟨0,7100592,9798817,83100592,0,0,7100591,9798816,83100591,0⟩ = true)
    : core E T 276 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 276) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 276) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 276) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 276) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU277 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 277 ⟨7351952,20364907,28205396,26042982,18034765,7351951,20364906,28205395,26042981,18034764⟩ = true)
    (ha3 : Ultra.pointCheck E T 277 ⟨1858369,5147680,7129537,85864416,0,1858368,5147679,7129536,85864415,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 277 ⟨0,25092652,34753322,23724684,16429344,0,25092651,34753321,23724683,16429343⟩ = true)
    (hb3 : Ultra.pointCheck E T 277 ⟨0,6794683,9410636,83794683,0,0,6794682,9410635,83794682,0⟩ = true)
    : core E T 277 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 277) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 277) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 277) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 277) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU278 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 278 ⟨7291979,20271701,28177664,26111302,18147355,7291978,20271700,28177663,26111301,18147354⟩ = true)
    (ha3 : Ultra.pointCheck E T 278 ⟨1770738,4922651,6842485,86464127,0,1770737,4922650,6842484,86464126,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 278 ⟨0,24948401,34678277,23819070,16554254,0,24948400,34678276,23819069,16554253⟩ = true)
    (hb3 : Ultra.pointCheck E T 278 ⟨0,6489676,9020649,84489676,0,0,6489675,9020648,84489675,0⟩ = true)
    : core E T 278 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 278) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 278) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 278) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 278) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU279 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 279 ⟨7232577,20178888,28149549,26179080,18259909,7232576,20178887,28149548,26179079,18259908⟩ = true)
    (ha3 : Ultra.pointCheck E T 279 ⟨1683765,4697705,6553298,87065234,0,1683764,4697704,6553297,87065233,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 279 ⟨0,24805167,34603207,23912594,16679034,0,24805166,34603206,23912593,16679033⟩ = true)
    (hb3 : Ultra.pointCheck E T 279 ⟨0,6185568,8628866,85185568,0,0,6185567,8628865,85185567,0⟩ = true)
    : core E T 279 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 279) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 279) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 279) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 279) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU280 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 280 ⟨7173739,20086468,28121055,26246318,18372423,7173738,20086467,28121054,26246317,18372422⟩ = true)
    (ha3 : Ultra.pointCheck E T 280 ⟨1597445,4472844,6261981,87667732,0,1597444,4472843,6261980,87667731,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 280 ⟨0,24662940,34528116,24005262,16803683,0,24662939,34528115,24005261,16803682⟩ = true)
    (hb3 : Ultra.pointCheck E T 280 ⟨0,5882353,8235295,85882353,0,0,5882352,8235294,85882352,0⟩ = true)
    : core E T 280 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 280) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 280) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 280) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 280) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU281 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 281 ⟨7115460,19994441,28092189,26313017,18484895,7115459,19994440,28092188,26313016,18484894⟩ = true)
    (ha3 : Ultra.pointCheck E T 281 ⟨1511770,4248074,5968544,88271614,0,1511769,4248073,5968543,88271613,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 281 ⟨0,24521714,34453009,24097080,16928199,0,24521713,34453008,24097079,16928198⟩ = true)
    (hb3 : Ultra.pointCheck E T 281 ⟨0,5580030,7839942,86580030,0,0,5580029,7839941,86580029,0⟩ = true)
    : core E T 281 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 281) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 281) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 281) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 281) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU282 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 282 ⟨7057733,19902807,28062958,26379181,18597323,7057732,19902806,28062957,26379180,18597322⟩ = true)
    (ha3 : Ultra.pointCheck E T 282 ⟨1426738,4023399,5672992,88876873,0,1426737,4023398,5672991,88876872,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 282 ⟨0,24381481,34377888,24188055,17052579,0,24381480,34377887,24188054,17052578⟩ = true)
    (hb3 : Ultra.pointCheck E T 282 ⟨0,5278593,7442816,87278593,0,0,5278592,7442815,87278592,0⟩ = true)
    : core E T 282 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 282) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 282) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 282) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 282) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU283 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 283 ⟨7000554,19811567,28033368,26444810,18709703,7000553,19811566,28033367,26444809,18709702⟩ = true)
    (ha3 : Ultra.pointCheck E T 283 ⟨1342341,3798823,5375335,89483504,0,1342340,3798822,5375334,89483503,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 283 ⟨0,24242232,34302758,24278191,17176821,0,24242231,34302757,24278190,17176820⟩ = true)
    (hb3 : Ultra.pointCheck E T 283 ⟨0,4978039,7043924,87978039,0,0,4978038,7043923,87978038,0⟩ = true)
    : core E T 283 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 283) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 283) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 283) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 283) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU284 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 284 ⟨6943916,19720721,28003423,26509908,18822035,6943915,19720720,28003422,26509907,18822034⟩ = true)
    (ha3 : Ultra.pointCheck E T 284 ⟨1258575,3574351,5075578,90091499,0,1258574,3574350,5075577,90091498,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 284 ⟨0,24103960,34227623,24367497,17300923,0,24103959,34227622,24367496,17300922⟩ = true)
    (hb3 : Ultra.pointCheck E T 284 ⟨0,4678363,6643275,88678363,0,0,4678362,6643274,88678362,0⟩ = true)
    : core E T 284 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 284) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 284) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 284) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 284) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU285 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 285 ⟨6887814,19630268,27973132,26574475,18934314,6887813,19630267,27973131,26574474,18934313⟩ = true)
    (ha3 : Ultra.pointCheck E T 285 ⟨1175434,3349986,4773730,90700853,0,1175433,3349985,4773729,90700852,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 285 ⟨0,23966657,34152486,24455976,17424883,0,23966656,34152485,24455975,17424882⟩ = true)
    (hb3 : Ultra.pointCheck E T 285 ⟨0,4379563,6240876,89379563,0,0,4379562,6240875,89379562,0⟩ = true)
    : core E T 285 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 285) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 285) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 285) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 285) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU286 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 286 ⟨6832241,19540209,27942499,26638515,19046539,6832240,19540208,27942498,26638514,19046538⟩ = true)
    (ha3 : Ultra.pointCheck E T 286 ⟨1092914,3125732,4469797,91311559,0,1092913,3125731,4469796,91311558,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 286 ⟨0,23830315,34077351,24543636,17548700,0,23830314,34077350,24543635,17548699⟩ = true)
    (hb3 : Ultra.pointCheck E T 286 ⟨0,4081633,5836735,90081633,0,0,4081632,5836734,90081632,0⟩ = true)
    : core E T 286 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 286) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 286) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 286) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 286) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU287 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 287 ⟨6777193,19450543,27911529,26702030,19158707,6777192,19450542,27911528,26702029,19158706⟩ = true)
    (ha3 : Ultra.pointCheck E T 287 ⟨1011009,2901594,4163788,91923611,0,1011008,2901593,4163787,91923610,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 287 ⟨0,23694928,34002221,24630482,17672371,0,23694927,34002220,24630481,17672370⟩ = true)
    (hb3 : Ultra.pointCheck E T 287 ⟨0,3784571,5430859,90784571,0,0,3784570,5430858,90784570,0⟩ = true)
    : core E T 287 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 287) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 287) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 287) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 287) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU288 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 288 ⟨6722664,19361271,27880230,26765021,19270815,6722663,19361270,27880229,26765020,19270814⟩ = true)
    (ha3 : Ultra.pointCheck E T 288 ⟨929714,2677576,3855709,92537003,0,929713,2677575,3855708,92537002,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 288 ⟨0,23560486,33927100,24716521,17795895,0,23560485,33927099,24716520,17795894⟩ = true)
    (hb3 : Ultra.pointCheck E T 288 ⟨0,3488373,5023256,91488373,0,0,3488372,5023255,91488372,0⟩ = true)
    : core E T 288 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 288) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 288) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 288) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 288) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU289 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 289 ⟨6668648,19272393,27848607,26827492,19382863,6668647,19272392,27848606,26827491,19382862⟩ = true)
    (ha3 : Ultra.pointCheck E T 289 ⟨849025,2453680,3545568,93151729,0,849024,2453679,3545567,93151728,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 289 ⟨0,23426984,33851991,24801757,17919270,0,23426983,33851990,24801756,17919269⟩ = true)
    (hb3 : Ultra.pointCheck E T 289 ⟨0,3193034,4613934,92193034,0,0,3193033,4613933,92193033,0⟩ = true)
    : core E T 289 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 289) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 289) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 289) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 289) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU290 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 290 ⟨6615141,19183907,27816665,26889443,19494846,6615140,19183906,27816664,26889442,19494845⟩ = true)
    (ha3 : Ultra.pointCheck E T 290 ⟨768936,2229912,3233372,93767782,0,768935,2229911,3233371,93767781,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 290 ⟨0,23294413,33776898,24886198,18042493,0,23294412,33776897,24886197,18042492⟩ = true)
    (hb3 : Ultra.pointCheck E T 290 ⟨0,2898551,4202899,92898551,0,0,2898550,4202898,92898550,0⟩ = true)
    : core E T 290 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 290) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 290) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 290) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 290) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU291 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 291 ⟨6562136,19095815,27784410,26950878,19606764,6562135,19095814,27784409,26950877,19606763⟩ = true)
    (ha3 : Ultra.pointCheck E T 291 ⟨689442,2006274,2919129,94385157,0,689441,2006273,2919128,94385156,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 291 ⟨0,23162766,33701824,24969848,18165564,0,23162765,33701823,24969847,18165563⟩ = true)
    (hb3 : Ultra.pointCheck E T 291 ⟨0,2604921,3790160,93604921,0,0,2604920,3790159,93604920,0⟩ = true)
    : core E T 291 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 291) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 291) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 291) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 291) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU292 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 292 ⟨6509629,19008115,27751848,27011798,19718613,6509628,19008114,27751847,27011797,19718612⟩ = true)
    (ha3 : Ultra.pointCheck E T 292 ⟨610538,1782771,2602846,95003847,0,610537,1782770,2602845,95003846,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 292 ⟨0,23032036,33626772,25052713,18288481,0,23032035,33626771,25052712,18288480⟩ = true)
    (hb3 : Ultra.pointCheck E T 292 ⟨0,2312139,3375723,94312139,0,0,2312138,3375722,94312138,0⟩ = true)
    : core E T 292 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 292) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 292) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 292) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 292) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU293 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 293 ⟨6457614,18920808,27718983,27072207,19830392,6457613,18920807,27718982,27072206,19830391⟩ = true)
    (ha3 : Ultra.pointCheck E T 293 ⟨532221,1559406,2284529,95623846,0,532220,1559405,2284528,95623845,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 293 ⟨0,22902216,33551746,25134800,18411241,0,22902215,33551745,25134799,18411240⟩ = true)
    (hb3 : Ultra.pointCheck E T 293 ⟨0,2020203,2959596,95020203,0,0,2020202,2959595,95020202,0⟩ = true)
    : core E T 293 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 293) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 293) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 293) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 293) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU294 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 294 ⟨6406086,18833892,27685822,27132105,19942097,6406085,18833891,27685821,27132104,19942096⟩ = true)
    (ha3 : Ultra.pointCheck E T 294 ⟨454484,1336182,1964187,96245149,0,454483,1336181,1964186,96245148,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 294 ⟨0,22773298,33476747,25216113,18533843,0,22773297,33476746,25216112,18533842⟩ = true)
    (hb3 : Ultra.pointCheck E T 294 ⟨0,1729107,2541787,95729107,0,0,1729106,2541786,95729106,0⟩ = true)
    : core E T 294 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 294) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 294) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 294) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 294) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU295 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 295 ⟨6355041,18747369,27652369,27191496,20053728,6355040,18747368,27652368,27191495,20053727⟩ = true)
    (ha3 : Ultra.pointCheck E T 295 ⟨377323,1113103,1641827,96867749,0,377322,1113102,1641826,96867748,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 295 ⟨0,22645275,33401781,25296659,18656287,0,22645274,33401780,25296658,18656286⟩ = true)
    (hb3 : Ultra.pointCheck E T 295 ⟨0,1438849,2122303,96438849,0,0,1438848,2122302,96438848,0⟩ = true)
    : core E T 295 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 295) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 295) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 295) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 295) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU296 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 296 ⟨6304472,18661237,27618630,27250381,20165282,6304471,18661236,27618629,27250380,20165281⟩ = true)
    (ha3 : Ultra.pointCheck E T 296 ⟨300734,890173,1317455,97491640,0,300733,890172,1317454,97491639,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 296 ⟨0,22518141,33326849,25376444,18778569,0,22518140,33326848,25376443,18778568⟩ = true)
    (hb3 : Ultra.pointCheck E T 296 ⟨0,1149426,1701150,97149426,0,0,1149425,1701149,97149425,0⟩ = true)
    : core E T 296 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 296) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 296) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 296) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 296) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU297 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 297 ⟨6254376,18575495,27584610,27308764,20276757,6254375,18575494,27584609,27308763,20276756⟩ = true)
    (ha3 : Ultra.pointCheck E T 297 ⟨224712,667394,991079,98116817,0,224711,667393,991078,98116816,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 297 ⟨0,22391888,33251954,25455472,18900688,0,22391887,33251953,25455471,18900687⟩ = true)
    (hb3 : Ultra.pointCheck E T 297 ⟨0,860833,1278336,97860833,0,0,860832,1278335,97860832,0⟩ = true)
    : core E T 297 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 297) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 297) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 297) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 297) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU298 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 298 ⟨6204747,18490144,27550315,27366646,20388151,6204746,18490143,27550314,27366645,20388150⟩ = true)
    (ha3 : Ultra.pointCheck E T 298 ⟨149252,444770,662707,98743273,0,149251,444769,662706,98743272,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 298 ⟨0,22266510,33177100,25533749,19022643,0,22266509,33177099,25533748,19022642⟩ = true)
    (hb3 : Ultra.pointCheck E T 298 ⟨0,573066,853869,98573066,0,0,573065,853868,98573065,0⟩ = true)
    : core E T 298 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 298) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 298) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 298) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 298) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU299 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 299 ⟨6155580,18405183,27515748,27424029,20499462,6155579,18405182,27515747,27424028,20499461⟩ = true)
    (ha3 : Ultra.pointCheck E T 299 ⟨74350,222305,332345,99371003,0,74349,222304,332344,99371002,0⟩ = true)
    (hb4 : Ultra.pointCheck E T 299 ⟨0,22141999,33102289,25611281,19144433,0,22141998,33102288,25611280,19144432⟩ = true)
    (hb3 : Ultra.pointCheck E T 299 ⟨0,286124,427754,99286124,0,0,286123,427753,99286123,0⟩ = true)
    : core E T 299 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 299) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 299) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 299) hb4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b3 299) hb3 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem numericU300 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 300 ⟨6106871,18320611,27480917,27480917,20610688,6106870,18320610,27480916,27480916,20610687⟩ = true)
    (hb4 : Ultra.pointCheck E T 300 ⟨0,22018349,33027523,25688074,19266056,0,22018348,33027522,25688073,19266055⟩ = true)
    : core E T 300 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 300) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.b4 300) hb4 (by decide +kernel) (by rfl)) ?_
  simp [Count.active, Count.c4, Nat.blt]


end Reservations.Exterior.CertKernel.Ultra
