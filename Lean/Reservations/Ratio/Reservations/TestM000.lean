import Reservations.UltraPairing
import Reservations.MixedRows

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericM000 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    : tested E T false 0 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 0) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 0) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 0) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 0) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM001 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 1 ⟨99004984,990050,4951,17,1,99004983,990049,4950,16,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 1 ⟨99004984,990050,4951,17,0,99004983,990049,4950,16,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 1 ⟨99004976,990050,4976,0,0,99004975,990049,4975,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 1 ⟨99000000,1000000,0,0,0,99000000,1000000,0,0,0⟩ = true)
    : tested E T false 1 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 1) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 1) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 1) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 1) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM002 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 2 ⟨98019868,1960398,19604,131,1,98019867,1960397,19603,130,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 2 ⟨98019868,1960398,19604,132,0,98019867,1960397,19603,131,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 2 ⟨98019802,1960397,19802,0,0,98019801,1960396,19801,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 2 ⟨98000000,2000000,0,0,0,98000000,2000000,0,0,0⟩ = true)
    : tested E T false 2 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 2) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 2) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 2) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 2) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM003 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 3 ⟨97044554,2911337,43671,437,4,97044553,2911336,43670,436,3⟩ = true)
    (ha3 : Ultra.pointCheck E T 3 ⟨97044553,2911337,43671,442,0,97044552,2911336,43670,441,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 3 ⟨97044335,2911331,44335,0,0,97044334,2911330,44334,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 3 ⟨97000000,3000000,0,0,0,97000000,3000000,0,0,0⟩ = true)
    : tested E T false 3 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 3) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 3) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 3) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 3) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM004 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 4 ⟨96078944,3843158,76864,1025,11,96078943,3843157,76863,1024,10⟩ = true)
    (ha3 : Ultra.pointCheck E T 4 ⟨96078941,3843158,76864,1039,0,96078940,3843157,76863,1038,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 4 ⟨96078432,3843138,78432,0,0,96078431,3843137,78431,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 4 ⟨96000000,4000000,0,0,0,96000000,4000000,0,0,0⟩ = true)
    : tested E T false 4 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 4) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 4) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 4) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 4) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM005 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 5 ⟨95122943,4756148,118904,1982,25,95122942,4756147,118903,1981,24⟩ = true)
    (ha3 : Ultra.pointCheck E T 5 ⟨95122935,4756147,118904,2016,0,95122934,4756146,118903,2015,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 5 ⟨95121952,4756098,121952,0,0,95121951,4756097,121951,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 5 ⟨95000000,5000000,0,0,0,95000000,5000000,0,0,0⟩ = true)
    : tested E T false 5 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 5) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 5) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 5) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 5) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM006 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 6 ⟨94176454,5650588,169518,3391,51,94176453,5650587,169517,3390,50⟩ = true)
    (ha3 : Ultra.pointCheck E T 6 ⟨94176437,5650587,169518,3460,0,94176436,5650586,169517,3459,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 6 ⟨94174758,5650486,174758,0,0,94174757,5650485,174757,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 6 ⟨94000000,6000000,0,0,0,94000000,6000000,0,0,0⟩ = true)
    : tested E T false 6 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 6) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 6) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 6) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 6) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM007 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 7 ⟨93239384,6526757,228437,5331,94,93239383,6526756,228436,5330,93⟩ = true)
    (ha3 : Ultra.pointCheck E T 7 ⟨93239352,6526755,228437,5458,0,93239351,6526754,228436,5457,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 7 ⟨93236715,6526571,236715,0,0,93236714,6526570,236714,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 7 ⟨93000000,7000000,0,0,0,93000000,7000000,0,0,0⟩ = true)
    : tested E T false 7 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 7) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 7) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 7) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 7) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM008 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 8 ⟨92311637,7384931,295398,7878,158,92311636,7384930,295397,7877,157⟩ = true)
    (ha3 : Ultra.pointCheck E T 8 ⟨92311584,7384927,295398,8094,0,92311583,7384926,295397,8093,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 8 ⟨92307693,7384616,307693,0,0,92307692,7384615,307692,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 8 ⟨92000000,8000000,0,0,0,92000000,8000000,0,0,0⟩ = true)
    : tested E T false 8 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 8) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 8) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 8) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 8) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM009 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 9 ⟨91393123,8225382,370143,11105,250,91393122,8225381,370142,11104,249⟩ = true)
    (ha3 : Ultra.pointCheck E T 9 ⟨91393038,8225374,370142,11448,0,91393037,8225373,370141,11447,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 9 ⟨91387560,8224881,387560,0,0,91387559,8224880,387559,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 9 ⟨91000000,9000000,0,0,0,91000000,9000000,0,0,0⟩ = true)
    : tested E T false 9 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 9) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 9) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 9) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 9) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM010 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 10 ⟨90483749,9048375,452419,15081,378,90483748,9048374,452418,15080,377⟩ = true)
    (ha3 : Ultra.pointCheck E T 10 ⟨90483620,9048362,452419,15601,0,90483619,9048361,452418,15600,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 10 ⟨90476191,9047620,476191,0,0,90476190,9047619,476190,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 10 ⟨90000000,10000000,0,0,0,90000000,10000000,0,0,0⟩ = true)
    : tested E T false 10 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 10) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 10) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 10) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 10) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM011 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 11 ⟨89583425,9854177,541980,19873,547,89583424,9854176,541979,19872,546⟩ = true)
    (ha3 : Ultra.pointCheck E T 11 ⟨89583237,9854157,541979,20629,0,89583236,9854156,541978,20628,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 11 ⟨89573460,9853081,573460,0,0,89573459,9853080,573459,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 11 ⟨89000000,11000000,0,0,0,89000000,11000000,0,0,0⟩ = true)
    : tested E T false 11 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 11) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 11) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 11) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 11) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM012 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 12 ⟨88692061,10643048,638583,25544,767,88692060,10643047,638582,25543,766⟩ = true)
    (ha3 : Ultra.pointCheck E T 12 ⟨88691797,10643016,638581,26608,0,88691796,10643015,638580,26607,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 12 ⟨88679246,10641510,679246,0,0,88679245,10641509,679245,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 12 ⟨88000000,12000000,0,0,0,88000000,12000000,0,0,0⟩ = true)
    : tested E T false 12 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 12) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 12) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 12) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 12) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM013 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 13 ⟨87809568,11415244,741991,32153,1045,87809567,11415243,741990,32152,1044⟩ = true)
    (ha3 : Ultra.pointCheck E T 13 ⟨87809207,11415197,741988,33610,0,87809206,11415196,741987,33609,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 13 ⟨87793428,11413146,793428,0,0,87793427,11413145,793427,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 13 ⟨87000000,13000000,0,0,0,87000000,13000000,0,0,0⟩ = true)
    : tested E T false 13 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 13) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 13) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 13) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 13) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM014 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 14 ⟨86935859,12171021,851972,39759,1392,86935858,12171020,851971,39758,1391⟩ = true)
    (ha3 : Ultra.pointCheck E T 14 ⟨86935377,12170953,851967,41705,0,86935376,12170952,851966,41704,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 14 ⟨86915888,12168225,915888,0,0,86915887,12168224,915887,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 14 ⟨86000000,14000000,0,0,0,86000000,14000000,0,0,0⟩ = true)
    : tested E T false 14 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 14) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 14) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 14) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 14) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM015 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 15 ⟨86070846,12910627,968298,48415,1816,86070845,12910626,968297,48414,1815⟩ = true)
    (ha3 : Ultra.pointCheck E T 15 ⟨86070216,12910533,968290,50963,0,86070215,12910532,968289,50962,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 15 ⟨86046512,12906977,1046512,0,0,86046511,12906976,1046511,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 15 ⟨85000000,15000000,0,0,0,85000000,15000000,0,0,0⟩ = true)
    : tested E T false 15 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 15) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 15) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 15) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 15) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM016 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 16 ⟨85214445,13634312,1090745,58174,2327,85214444,13634311,1090744,58173,2326⟩ = true)
    (ha3 : Ultra.pointCheck E T 16 ⟨85213635,13634182,1090735,61450,0,85213634,13634181,1090734,61449,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 16 ⟨85185186,13629630,1185186,0,0,85185185,13629629,1185185,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 16 ⟨84000000,16000000,0,0,0,84000000,16000000,0,0,0⟩ = true)
    : tested E T false 16 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 16) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 16) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 16) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 16) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM017 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 17 ⟨84366569,14342317,1219097,69083,2936,84366568,14342316,1219096,69082,2935⟩ = true)
    (ha3 : Ultra.pointCheck E T 17 ⟨84365545,14342143,1219083,73232,0,84365544,14342142,1219082,73231,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 17 ⟨84331798,14336406,1331798,0,0,84331797,14336405,1331797,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 17 ⟨83000000,17000000,0,0,0,83000000,17000000,0,0,0⟩ = true)
    : tested E T false 17 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 17) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 17) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 17) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 17) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM018 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 18 ⟨83527135,15034885,1353140,81189,3654,83527134,15034884,1353139,81188,3653⟩ = true)
    (ha3 : Ultra.pointCheck E T 18 ⟨83525858,15034655,1353119,86370,0,83525857,15034654,1353118,86369,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 18 ⟨83486239,15027523,1486239,0,0,83486238,15027522,1486238,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 18 ⟨82000000,18000000,0,0,0,82000000,18000000,0,0,0⟩ = true)
    : tested E T false 18 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 18) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 18) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 18) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 18) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM019 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 19 ⟨82696060,15712252,1492664,94536,4491,82696059,15712251,1492663,94535,4490⟩ = true)
    (ha3 : Ultra.pointCheck E T 19 ⟨82694487,15711953,1492636,100926,0,82694486,15711952,1492635,100925,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 19 ⟨82648402,15703197,1648402,0,0,82648401,15703196,1648401,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 19 ⟨81000000,19000000,0,0,0,81000000,19000000,0,0,0⟩ = true)
    : tested E T false 19 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 19) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 19) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 19) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 19) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM020 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 20 ⟨81873261,16374653,1637466,109165,5459,81873260,16374652,1637465,109164,5458⟩ = true)
    (ha3 : Ultra.pointCheck E T 20 ⟨81871346,16374270,1637427,116960,0,81871345,16374269,1637426,116959,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 20 ⟨81818182,16363637,1818182,0,0,81818181,16363636,1818181,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 20 ⟨80000000,20000000,0,0,0,80000000,20000000,0,0,0⟩ = true)
    : tested E T false 20 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 20) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 20) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 20) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 20) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM021 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 21 ⟨81058657,17022318,1787344,125115,6569,81058656,17022317,1787343,125114,6568⟩ = true)
    (ha3 : Ultra.pointCheck E T 21 ⟨81056348,17021833,1787293,134528,0,81056347,17021832,1787292,134527,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 21 ⟨80995476,17009050,1995476,0,0,80995475,17009049,1995475,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 21 ⟨79000000,21000000,0,0,0,79000000,21000000,0,0,0⟩ = true)
    : tested E T false 21 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 21) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 21) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 21) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 21) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM022 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 22 ⟨80252167,17655477,1942103,142421,7834,80252166,17655476,1942102,142420,7833⟩ = true)
    (ha3 : Ultra.pointCheck E T 22 ⟨80249409,17654870,1942036,153687,0,80249408,17654869,1942035,153686,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 22 ⟨80180181,17639640,2180181,0,0,80180180,17639639,2180180,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 22 ⟨78000000,22000000,0,0,0,78000000,22000000,0,0,0⟩ = true)
    : tested E T false 22 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 22) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 22) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 22) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 22) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM023 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 23 ⟨79453713,18274354,2101551,161119,9265,79453712,18274353,2101550,161118,9264⟩ = true)
    (ha3 : Ultra.pointCheck E T 23 ⟨79450444,18273603,2101465,174490,0,79450443,18273602,2101464,174489,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 23 ⟨79372198,18255606,2372198,0,0,79372197,18255605,2372197,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 23 ⟨77000000,23000000,0,0,0,77000000,23000000,0,0,0⟩ = true)
    : tested E T false 23 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 23) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 23) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 23) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 23) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM024 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 24 ⟨78663214,18879172,2265501,181241,10875,78663213,18879171,2265500,181240,10874⟩ = true)
    (ha3 : Ultra.pointCheck E T 24 ⟨78659371,18878249,2265390,196991,0,78659370,18878248,2265389,196990,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 24 ⟨78571429,18857143,2571429,0,0,78571428,18857142,2571428,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 24 ⟨76000000,24000000,0,0,0,76000000,24000000,0,0,0⟩ = true)
    : tested E T false 24 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 24) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 24) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 24) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 24) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM025 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 25 ⟨77880594,19470149,2433769,202815,12676,77880593,19470148,2433768,202814,12675⟩ = true)
    (ha3 : Ultra.pointCheck E T 25 ⟨77876107,19469027,2433629,221239,0,77876106,19469026,2433628,221238,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 25 ⟨77777778,19444445,2777778,0,0,77777777,19444444,2777777,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 25 ⟨75000000,25000000,0,0,0,75000000,25000000,0,0,0⟩ = true)
    : tested E T false 25 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 25) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 25) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 25) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 25) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM026 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 26 ⟨77105774,20047502,2606176,225869,14682,77105773,20047501,2606175,225868,14681⟩ = true)
    (ha3 : Ultra.pointCheck E T 26 ⟨77100569,20046148,2606000,247285,0,77100568,20046147,2605999,247284,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 26 ⟨76991151,20017700,2991151,0,0,76991150,20017699,2991150,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 26 ⟨74000000,26000000,0,0,0,74000000,26000000,0,0,0⟩ = true)
    : tested E T false 26 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 26) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 26) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 26) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 26) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM027 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 27 ⟨76338679,20611444,2782545,250430,16904,76338678,20611443,2782544,250429,16903⟩ = true)
    (ha3 : Ultra.pointCheck E T 27 ⟨76332677,20609823,2782327,275176,0,76332676,20609822,2782326,275175,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 27 ⟨76211454,20577093,3211454,0,0,76211453,20577092,3211453,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 27 ⟨73000000,27000000,0,0,0,73000000,27000000,0,0,0⟩ = true)
    : tested E T false 27 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 27) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 27) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 27) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 27) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM028 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 28 ⟨75579234,21162186,2962706,276520,19357,75579233,21162185,2962705,276519,19356⟩ = true)
    (ha3 : Ultra.pointCheck E T 28 ⟨75572350,21160258,2962437,304957,0,75572349,21160257,2962436,304956,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 28 ⟨75438597,21122808,3438597,0,0,75438596,21122807,3438596,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 28 ⟨72000000,28000000,0,0,0,72000000,28000000,0,0,0⟩ = true)
    : tested E T false 28 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 28) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 28) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 28) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 28) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM029 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 29 ⟨74827363,21699935,3146491,304161,22052,74827362,21699934,3146490,304160,22051⟩ = true)
    (ha3 : Ultra.pointCheck E T 29 ⟨74819509,21697658,3146161,336674,0,74819508,21697657,3146160,336673,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 29 ⟨74672490,21655022,3672490,0,0,74672489,21655021,3672489,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 29 ⟨71000000,29000000,0,0,0,71000000,29000000,0,0,0⟩ = true)
    : tested E T false 29 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 29) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 29) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 29) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 29) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM030 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 30 ⟨74082992,22224898,3333735,333374,25004,74082991,22224897,3333734,333373,25003⟩ = true)
    (ha3 : Ultra.pointCheck E T 30 ⟨74074075,22222223,3333334,370371,0,74074074,22222222,3333333,370370,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 30 ⟨73913044,22173914,3913044,0,0,73913043,22173913,3913043,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 30 ⟨70000000,30000000,0,0,0,70000000,30000000,0,0,0⟩ = true)
    : tested E T false 30 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 30) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 30) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 30) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 30) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM031 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 31 ⟨73346049,22737276,3524278,364176,28224,73346048,22737275,3524277,364175,28223⟩ = true)
    (ha3 : Ultra.pointCheck E T 31 ⟨73335969,22734151,3523794,406088,0,73335968,22734150,3523793,406087,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 31 ⟨73160174,22679654,4160174,0,0,73160173,22679653,4160173,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 31 ⟨69000000,31000000,0,0,0,69000000,31000000,0,0,0⟩ = true)
    : tested E T false 31 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 31) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 31) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 31) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 31) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM032 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 32 ⟨72616461,23237268,3717963,396583,31727,72616460,23237267,3717962,396582,31726⟩ = true)
    (ha3 : Ultra.pointCheck E T 32 ⟨72605115,23233637,3717382,443867,0,72605114,23233636,3717381,443866,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 32 ⟨72413794,23172414,4413794,0,0,72413793,23172413,4413793,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 32 ⟨68000000,32000000,0,0,0,68000000,32000000,0,0,0⟩ = true)
    : tested E T false 32 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 32) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 32) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 32) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 32) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM033 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 33 ⟨71894157,23725072,3914637,430611,35526,71894156,23725071,3914636,430610,35525⟩ = true)
    (ha3 : Ultra.pointCheck E T 33 ⟨71881437,23720874,3913945,483746,0,71881436,23720873,3913944,483745,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 33 ⟨71673820,23652361,4673820,0,0,71673819,23652360,4673819,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 33 ⟨67000000,33000000,0,0,0,67000000,33000000,0,0,0⟩ = true)
    : tested E T false 33 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 33) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 33) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 33) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 33) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM034 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 34 ⟨71179065,24200883,4114150,466271,39633,71179064,24200882,4114149,466270,39632⟩ = true)
    (ha3 : Ultra.pointCheck E T 34 ⟨71164857,24196052,4113329,525764,0,71164856,24196051,4113328,525763,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 34 ⟨70940171,24119659,4940171,0,0,70940170,24119658,4940170,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 34 ⟨66000000,34000000,0,0,0,66000000,34000000,0,0,0⟩ = true)
    : tested E T false 34 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 34) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 34) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 34) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 34) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM035 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 35 ⟨70471116,24664891,4316356,503575,44063,70471115,24664890,4316355,503574,44062⟩ = true)
    (ha3 : Ultra.pointCheck E T 35 ⟨70455301,24659356,4315388,569957,0,70455300,24659355,4315387,569956,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 35 ⟨70212766,24574469,5212766,0,0,70212765,24574468,5212765,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 35 ⟨65000000,35000000,0,0,0,65000000,35000000,0,0,0⟩ = true)
    : tested E T false 35 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 35) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 35) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 35) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 35) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM036 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 36 ⟨69770241,25117287,4521112,542534,48829,69770240,25117286,4521111,542533,48828⟩ = true)
    (ha3 : Ultra.pointCheck E T 36 ⟨69752695,25110971,4519975,616361,0,69752694,25110970,4519974,616360,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 36 ⟨69491526,25016950,5491526,0,0,69491525,25016949,5491525,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 36 ⟨64000000,36000000,0,0,0,64000000,36000000,0,0,0⟩ = true)
    : tested E T false 36 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 36) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 36) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 36) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 36) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM037 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 37 ⟨69076370,25558257,4728278,583155,53942,69076369,25558256,4728277,583154,53941⟩ = true)
    (ha3 : Ultra.pointCheck E T 37 ⟨69056966,25551078,4726950,665009,0,69056965,25551077,4726949,665008,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 37 ⟨68776372,25447258,5776372,0,0,68776371,25447257,5776371,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 37 ⟨63000000,37000000,0,0,0,63000000,37000000,0,0,0⟩ = true)
    : tested E T false 37 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 37) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 37) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 37) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 37) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM038 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 38 ⟨68389436,25987986,4937718,625445,59418,68389435,25987985,4937717,625444,59417⟩ = true)
    (ha3 : Ultra.pointCheck E T 38 ⟨68368040,25979855,4936173,715934,0,68368039,25979854,4936172,715933,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 38 ⟨68067227,25865547,6067227,0,0,68067226,25865546,6067226,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 38 ⟨62000000,38000000,0,0,0,62000000,38000000,0,0,0⟩ = true)
    : tested E T false 38 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 38) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 38) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 38) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 38) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM039 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 39 ⟨67709372,26406655,5149298,669409,65268,67709371,26406654,5149297,669408,65267⟩ = true)
    (ha3 : Ultra.pointCheck E T 39 ⟨67685845,26397480,5147509,769168,0,67685844,26397479,5147508,769167,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 39 ⟨67364017,26271967,6364017,0,0,67364016,26271966,6364016,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 39 ⟨61000000,39000000,0,0,0,61000000,39000000,0,0,0⟩ = true)
    : tested E T false 39 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 39) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 39) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 39) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 39) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM040 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 40 ⟨67036111,26814445,5362889,715052,71506,67036110,26814444,5362888,715051,71505⟩ = true)
    (ha3 : Ultra.pointCheck E T 40 ⟨67010310,26804124,5360825,824743,0,67010309,26804123,5360824,824742,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 40 ⟨66666667,26666667,6666667,0,0,66666666,26666666,6666666,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 40 ⟨60000000,40000000,0,0,0,60000000,40000000,0,0,0⟩ = true)
    : tested E T false 40 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 40) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 40) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 40) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 40) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM041 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 41 ⟨66369587,27211531,5578364,762377,78144,66369586,27211530,5578363,762376,78143⟩ = true)
    (ha3 : Ultra.pointCheck E T 41 ⟨66341364,27199960,5575992,882686,0,66341363,27199959,5575991,882685,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 41 ⟨65975104,27049793,6975104,0,0,65975103,27049792,6975103,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 41 ⟨59000000,41000000,0,0,0,59000000,41000000,0,0,0⟩ = true)
    : tested E T false 41 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 41) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 41) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 41) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 41) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM042 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 42 ⟨65709735,27598089,5795599,811384,85196,65709734,27598088,5795598,811383,85195⟩ = true)
    (ha3 : Ultra.pointCheck E T 42 ⟨65678937,27585154,5792883,943028,0,65678936,27585153,5792882,943027,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 42 ⟨65289257,27421488,7289257,0,0,65289256,27421487,7289256,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 42 ⟨58000000,42000000,0,0,0,58000000,42000000,0,0,0⟩ = true)
    : tested E T false 42 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 42) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 42) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 42) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 42) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM043 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 43 ⟨65056490,27974291,6014473,862075,92673,65056489,27974290,6014472,862074,92672⟩ = true)
    (ha3 : Ultra.pointCheck E T 43 ⟨65022961,27959873,6011373,1005794,0,65022960,27959872,6011372,1005793,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 43 ⟨64609054,27781894,7609054,0,0,64609053,27781893,7609053,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 43 ⟨57000000,43000000,0,0,0,57000000,43000000,0,0,0⟩ = true)
    : tested E T false 43 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 43) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 43) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 43) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 43) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM044 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 44 ⟨64409789,28340308,6234868,914448,100590,64409788,28340307,6234867,914447,100589⟩ = true)
    (ha3 : Ultra.pointCheck E T 44 ⟨64373366,28324281,6231342,1071012,0,64373365,28324280,6231341,1071011,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 44 ⟨63934427,28131148,7934427,0,0,63934426,28131147,7934426,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 44 ⟨56000000,44000000,0,0,0,56000000,44000000,0,0,0⟩ = true)
    : tested E T false 44 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 44) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 44) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 44) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 44) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM045 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 45 ⟨63769569,28696306,6456669,968501,108957,63769568,28696305,6456668,968500,108956⟩ = true)
    (ha3 : Ultra.pointCheck E T 45 ⟨63730085,28678538,6452672,1138707,0,63730084,28678537,6452671,1138706,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 45 ⟨63265307,28469388,8265307,0,0,63265306,28469387,8265306,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 45 ⟨55000000,45000000,0,0,0,55000000,45000000,0,0,0⟩ = true)
    : tested E T false 45 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 45) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 45) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 45) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 45) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM046 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 46 ⟨63135767,29042453,6679765,1024231,117787,63135766,29042452,6679764,1024230,117786⟩ = true)
    (ha3 : Ultra.pointCheck E T 46 ⟨63093050,29022803,6675245,1208903,0,63093049,29022802,6675244,1208902,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 46 ⟨62601627,28796748,8601627,0,0,62601626,28796747,8601626,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 46 ⟨54000000,46000000,0,0,0,54000000,46000000,0,0,0⟩ = true)
    : tested E T false 46 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 46) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 46) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 46) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 46) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM047 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 47 ⟨62508321,29378911,6904044,1081634,127092,62508320,29378910,6904043,1081633,127091⟩ = true)
    (ha3 : Ultra.pointCheck E T 47 ⟨62462196,29357232,6898950,1281624,0,62462195,29357231,6898949,1281623,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 47 ⟨61943320,29113361,8943320,0,0,61943319,29113360,8943319,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 47 ⟨53000000,47000000,0,0,0,53000000,47000000,0,0,0⟩ = true)
    : tested E T false 47 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 47) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 47) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 47) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 47) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM048 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 48 ⟨61887169,29705841,7129402,1140705,136885,61887168,29705840,7129401,1140704,136884⟩ = true)
    (ha3 : Ultra.pointCheck E T 48 ⟨61837456,29681979,7123675,1356891,0,61837455,29681978,7123674,1356890,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 48 ⟨61290323,29419355,9290323,0,0,61290322,29419354,9290322,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 48 ⟨52000000,48000000,0,0,0,52000000,48000000,0,0,0⟩ = true)
    : tested E T false 48 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 48) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 48) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 48) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 48) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM049 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 49 ⟨61272251,30023403,7355734,1201437,147176,61272250,30023402,7355733,1201436,147175⟩ = true)
    (ha3 : Ultra.pointCheck E T 49 ⟨61218766,29997196,7349313,1434727,0,61218765,29997195,7349312,1434726,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 49 ⟨60642571,29714860,9642571,0,0,60642570,29714859,9642570,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 49 ⟨51000000,49000000,0,0,0,51000000,49000000,0,0,0⟩ = true)
    : tested E T false 49 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 49) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 49) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 49) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 49) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM050 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 50 ⟨60663508,30331754,7582939,1263824,157978,60663507,30331753,7582938,1263823,157977⟩ = true)
    (ha3 : Ultra.pointCheck E T 50 ⟨60606061,30303031,7575758,1515152,0,60606060,30303030,7575757,1515151,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 50 ⟨60000000,30000000,10000000,0,0,60000000,30000000,10000000,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 50 ⟨50000000,50000000,0,0,0,50000000,50000000,0,0,0⟩ = true)
    : tested E T false 50 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 50) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 50) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 50) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 50) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM051 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 51 ⟨60060878,30631048,7810918,1327856,169302,60060877,30631047,7810917,1327855,169301⟩ = true)
    (ha3 : Ultra.pointCheck E T 51 ⟨59999278,30599632,7802906,1598186,0,59999277,30599631,7802905,1598185,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 51 ⟨59362550,30274901,10362550,0,0,59362549,30274900,10362549,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 51 ⟨49000000,51000000,0,0,0,49000000,51000000,0,0,0⟩ = true)
    : tested E T false 51 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 51) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 51) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 51) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 51) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM052 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 52 ⟨59464304,30921438,8039574,1393527,181159,59464303,30921437,8039573,1393526,181158⟩ = true)
    (ha3 : Ultra.pointCheck E T 52 ⟨59398353,30887144,8030658,1683848,0,59398352,30887143,8030657,1683847,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 52 ⟨58730159,30539683,10730159,0,0,58730158,30539682,10730158,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 52 ⟨48000000,52000000,0,0,0,48000000,52000000,0,0,0⟩ = true)
    : tested E T false 52 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 52) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 52) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 52) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 52) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM053 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 53 ⟨58873727,31203076,8268815,1460824,193560,58873726,31203075,8268814,1460823,193559⟩ = true)
    (ha3 : Ultra.pointCheck E T 53 ⟨58803224,31165709,8258913,1772156,0,58803223,31165708,8258912,1772155,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 53 ⟨58102767,30794467,11102767,0,0,58102766,30794466,11102766,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 53 ⟨47000000,53000000,0,0,0,47000000,53000000,0,0,0⟩ = true)
    : tested E T false 53 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 53) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 53) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 53) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 53) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM054 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 54 ⟨58289090,31476109,8498550,1529739,206515,58289089,31476108,8498549,1529738,206514⟩ = true)
    (ha3 : Ultra.pointCheck E T 54 ⟨58213830,31435468,8487577,1863127,0,58213829,31435467,8487576,1863126,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 54 ⟨57480315,31039371,11480315,0,0,57480314,31039370,11480314,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 54 ⟨46000000,54000000,0,0,0,46000000,54000000,0,0,0⟩ = true)
    : tested E T false 54 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 54) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 54) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 54) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 54) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM055 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 55 ⟨57710334,31740684,8728688,1600260,220036,57710333,31740683,8728687,1600259,220035⟩ = true)
    (ha3 : Ultra.pointCheck E T 55 ⟨57630109,31696560,8716554,1956778,0,57630108,31696559,8716553,1956777,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 55 ⟨56862746,31274510,11862746,0,0,56862745,31274509,11862745,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 55 ⟨45000000,55000000,0,0,0,45000000,55000000,0,0,0⟩ = true)
    : tested E T false 55 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 55) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 55) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 55) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 55) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM056 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 56 ⟨57137404,31996946,8959145,1672374,234133,57137403,31996945,8959144,1672373,234132⟩ = true)
    (ha3 : Ultra.pointCheck E T 56 ⟨57052002,31949121,8945754,2053124,0,57052001,31949120,8945753,2053123,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 56 ⟨56250000,31500000,12250000,0,0,56250000,31500000,12250000,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 56 ⟨44000000,56000000,0,0,0,44000000,56000000,0,0,0⟩ = true)
    : tested E T false 56 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 56) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 56) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 56) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 56) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM057 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 57 ⟨56570243,32245039,9189836,1746069,248815,56570242,32245038,9189835,1746068,248814⟩ = true)
    (ha3 : Ultra.pointCheck E T 57 ⟨56479448,32193286,9175087,2152181,0,56479447,32193285,9175086,2152180,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 57 ⟨55642024,31715954,12642024,0,0,55642023,31715953,12642023,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 57 ⟨43000000,57000000,0,0,0,43000000,57000000,0,0,0⟩ = true)
    : tested E T false 57 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 57) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 57) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 57) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 57) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM058 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 58 ⟨56008796,32485102,9420680,1821332,264094,56008795,32485101,9420679,1821331,264093⟩ = true)
    (ha3 : Ultra.pointCheck E T 58 ⟨55912389,32429186,9404464,2253963,0,55912388,32429185,9404463,2253962,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 58 ⟨55038760,31922481,13038760,0,0,55038759,31922480,13038759,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 58 ⟨42000000,58000000,0,0,0,42000000,58000000,0,0,0⟩ = true)
    : tested E T false 58 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 58) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 58) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 58) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 58) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM059 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 59 ⟨55453007,32717274,9651596,1898148,279977,55453006,32717273,9651595,1898147,279976⟩ = true)
    (ha3 : Ultra.pointCheck E T 59 ⟨55350766,32656952,9633801,2358483,0,55350765,32656951,9633800,2358482,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 59 ⟨54440155,32119692,13440155,0,0,54440154,32119691,13440154,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 59 ⟨41000000,59000000,0,0,0,41000000,59000000,0,0,0⟩ = true)
    : tested E T false 59 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 59) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 59) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 59) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 59) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM060 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 60 ⟨54902823,32941694,9882508,1976502,296476,54902822,32941693,9882507,1976501,296475⟩ = true)
    (ha3 : Ultra.pointCheck E T 60 ⟨54794521,32876713,9863014,2465754,0,54794520,32876712,9863013,2465753,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 60 ⟨53846154,32307693,13846154,0,0,53846153,32307692,13846153,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 60 ⟨40000000,60000000,0,0,0,40000000,60000000,0,0,0⟩ = true)
    : tested E T false 60 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 60) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 60) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 60) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 60) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM061 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 61 ⟨54358188,33158495,10113341,2056380,313598,54358187,33158494,10113340,2056379,313597⟩ = true)
    (ha3 : Ultra.pointCheck E T 61 ⟨54243597,33088595,10092022,2575788,0,54243596,33088594,10092021,2575787,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 61 ⟨53256705,32486591,14256705,0,0,53256704,32486590,14256704,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 61 ⟨39000000,61000000,0,0,0,39000000,61000000,0,0,0⟩ = true)
    : tested E T false 61 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 61) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 61) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 61) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 61) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM062 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 62 ⟨53819050,33367811,10344022,2137765,331354,53819049,33367810,10344021,2137764,331353⟩ = true)
    (ha3 : Ultra.pointCheck E T 62 ⟨53697938,33292722,10320744,2688598,0,53697937,33292721,10320743,2688597,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 62 ⟨52671756,32656489,14671756,0,0,52671755,32656488,14671755,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 62 ⟨38000000,62000000,0,0,0,38000000,62000000,0,0,0⟩ = true)
    : tested E T false 62 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 62) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 62) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 62) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 62) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM063 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 63 ⟨53285356,33569775,10574479,2220641,349751,53285355,33569774,10574478,2220640,349750⟩ = true)
    (ha3 : Ultra.pointCheck E T 63 ⟨53157488,33489218,10549104,2804193,0,53157487,33489217,10549103,2804192,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 63 ⟨52091255,32817491,15091255,0,0,52091254,32817490,15091254,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 63 ⟨37000000,63000000,0,0,0,37000000,63000000,0,0,0⟩ = true)
    : tested E T false 63 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 63) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 63) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 63) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 63) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM064 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 64 ⟨52757053,33764514,10804645,2304991,368799,52757052,33764513,10804644,2304990,368798⟩ = true)
    (ha3 : Ultra.pointCheck E T 64 ⟨52622191,33678202,10777025,2922583,0,52622190,33678201,10777024,2922582,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 64 ⟨51515152,32969697,15515152,0,0,51515151,32969696,15515151,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 64 ⟨36000000,64000000,0,0,0,36000000,64000000,0,0,0⟩ = true)
    : tested E T false 64 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 64) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 64) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 64) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 64) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM065 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 65 ⟨52234089,33952158,11034452,2390798,388505,52234088,33952157,11034451,2390797,388504⟩ = true)
    (ha3 : Ultra.pointCheck E T 65 ⟨52091993,33859795,11004434,3043780,0,52091992,33859794,11004433,3043779,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 65 ⟨50943397,33113208,15943397,0,0,50943396,33113207,15943396,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 65 ⟨35000000,65000000,0,0,0,35000000,65000000,0,0,0⟩ = true)
    : tested E T false 65 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 65) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 65) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 65) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 65) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM066 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 66 ⟨51716413,34132833,11263835,2478044,408878,51716412,34132832,11263834,2478043,408877⟩ = true)
    (ha3 : Ultra.pointCheck E T 66 ⟨51566839,34034114,11231258,3167791,0,51566838,34034113,11231257,3167790,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 66 ⟨50375940,33248121,16375940,0,0,50375939,33248120,16375939,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 66 ⟨34000000,66000000,0,0,0,34000000,66000000,0,0,0⟩ = true)
    : tested E T false 66 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 66) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 66) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 66) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 66) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM067 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 67 ⟨51203973,34306662,11492732,2566711,429924,51203972,34306661,11492731,2566710,429923⟩ = true)
    (ha3 : Ultra.pointCheck E T 67 ⟨51046676,34201273,11457427,3294625,0,51046675,34201272,11457426,3294624,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 67 ⟨49812735,33374532,16812735,0,0,49812734,33374531,16812734,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 67 ⟨33000000,67000000,0,0,0,33000000,67000000,0,0,0⟩ = true)
    : tested E T false 67 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 67) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 67) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 67) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 67) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM068 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 68 ⟨50696719,34473769,11721082,2656779,451653,50696718,34473768,11721081,2656778,451652⟩ = true)
    (ha3 : Ultra.pointCheck E T 68 ⟨50531452,34361388,11682872,3424290,0,50531451,34361387,11682871,3424289,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 68 ⟨49253732,33492538,17253732,0,0,49253731,33492537,17253731,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 68 ⟨32000000,68000000,0,0,0,32000000,68000000,0,0,0⟩ = true)
    : tested E T false 68 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 68) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 68) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 68) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 68) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM069 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 69 ⟨50194602,34634275,11948825,2748230,474070,50194601,34634274,11948824,2748229,474069⟩ = true)
    (ha3 : Ultra.pointCheck E T 69 ⟨50021113,34514568,11907526,3556794,0,50021112,34514567,11907525,3556793,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 69 ⟨48698885,33602231,17698885,0,0,48698884,33602230,17698884,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 69 ⟨31000000,69000000,0,0,0,31000000,69000000,0,0,0⟩ = true)
    : tested E T false 69 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 69) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 69) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 69) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 69) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM070 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 70 ⟨49697570,34788299,12175905,2841045,497183,49697569,34788298,12175904,2841044,497182⟩ = true)
    (ha3 : Ultra.pointCheck E T 70 ⟨49515609,34660926,12131325,3692143,0,49515608,34660925,12131324,3692142,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 70 ⟨48148149,33703704,18148149,0,0,48148148,33703703,18148148,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 70 ⟨30000000,70000000,0,0,0,30000000,70000000,0,0,0⟩ = true)
    : tested E T false 70 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 70) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 70) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 70) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 70) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM071 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 71 ⟨49205576,34935959,12402266,2935203,520999,49205575,34935958,12402265,2935202,520998⟩ = true)
    (ha3 : Ultra.pointCheck E T 71 ⟨49014887,34800570,12354203,3830343,0,49014886,34800569,12354202,3830342,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 71 ⟨47601477,33797048,18601477,0,0,47601476,33797047,18601476,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 71 ⟨29000000,71000000,0,0,0,29000000,71000000,0,0,0⟩ = true)
    : tested E T false 71 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 71) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 71) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 71) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 71) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM072 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 72 ⟨48718570,35077370,12627854,3030685,545524,48718569,35077369,12627853,3030684,545523⟩ = true)
    (ha3 : Ultra.pointCheck E T 72 ⟨48518897,34933606,12576099,3971400,0,48518896,34933605,12576098,3971399,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 72 ⟨47058824,33882353,19058824,0,0,47058823,33882352,19058823,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 72 ⟨28000000,72000000,0,0,0,28000000,72000000,0,0,0⟩ = true)
    : tested E T false 72 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 72) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 72) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 72) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 72) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM073 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 73 ⟨48236504,35212648,12852617,3127470,570764,48236503,35212647,12852616,3127469,570763⟩ = true)
    (ha3 : Ultra.pointCheck E T 73 ⟨48027590,35060141,12796952,4115320,0,48027589,35060140,12796951,4115319,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 73 ⟨46520147,33959707,19520147,0,0,46520146,33959706,19520146,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 73 ⟨27000000,73000000,0,0,0,27000000,73000000,0,0,0⟩ = true)
    : tested E T false 73 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 73) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 73) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 73) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 73) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM074 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 74 ⟨47759330,35341904,13076505,3225538,596725,47759329,35341903,13076504,3225537,596724⟩ = true)
    (ha3 : Ultra.pointCheck E T 74 ⟨47540915,35180277,13016703,4262107,0,47540914,35180276,13016702,4262106,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 74 ⟨45985402,34029198,19985402,0,0,45985401,34029197,19985401,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 74 ⟨26000000,74000000,0,0,0,26000000,74000000,0,0,0⟩ = true)
    : tested E T false 74 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 74) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 74) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 74) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 74) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM075 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 75 ⟨47287001,35465251,13299469,3324868,623413,47287000,35465250,13299468,3324867,623412⟩ = true)
    (ha3 : Ultra.pointCheck E T 75 ⟨47058824,35294118,13235295,4411765,0,47058823,35294117,13235294,4411764,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 75 ⟨45454546,34090910,20454546,0,0,45454545,34090909,20454545,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 75 ⟨25000000,75000000,0,0,0,25000000,75000000,0,0,0⟩ = true)
    : tested E T false 75 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 75) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 75) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 75) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 75) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM076 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 76 ⟨46819470,35582798,13521463,3425438,650834,46819469,35582797,13521462,3425437,650833⟩ = true)
    (ha3 : Ultra.pointCheck E T 76 ⟨46581268,35401764,13452671,4564299,0,46581267,35401763,13452670,4564298,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 76 ⟨44927537,34144928,20927537,0,0,44927536,34144927,20927536,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 76 ⟨24000000,76000000,0,0,0,24000000,76000000,0,0,0⟩ = true)
    : tested E T false 76 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 76) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 76) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 76) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 76) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM077 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 77 ⟨46356691,35694652,13742441,3527227,678992,46356690,35694651,13742440,3527226,678991⟩ = true)
    (ha3 : Ultra.pointCheck E T 77 ⟨46108200,35503314,13668776,4719712,0,46108199,35503313,13668775,4719711,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 77 ⟨44404333,34191336,21404333,0,0,44404332,34191335,21404332,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 77 ⟨23000000,77000000,0,0,0,23000000,77000000,0,0,0⟩ = true)
    : tested E T false 77 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 77) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 77) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 77) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 77) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM078 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 78 ⟨45898616,35800921,13962359,3630214,707892,45898615,35800920,13962358,3630213,707891⟩ = true)
    (ha3 : Ultra.pointCheck E T 78 ⟨45639571,35598866,13883558,4878007,0,45639570,35598865,13883557,4878006,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 78 ⟨43884893,34230216,21884893,0,0,43884892,34230215,21884892,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 78 ⟨22000000,78000000,0,0,0,22000000,78000000,0,0,0⟩ = true)
    : tested E T false 78 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 78) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 78) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 78) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 78) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericM079 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 79 ⟨45445201,35901709,14181175,3734377,737540,45445200,35901708,14181174,3734376,737539⟩ = true)
    (ha3 : Ultra.pointCheck E T 79 ⟨45175336,35688516,14096964,5039187,0,45175335,35688515,14096963,5039186,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 79 ⟨43369176,34261649,22369176,0,0,43369175,34261648,22369175,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 79 ⟨21000000,79000000,0,0,0,21000000,79000000,0,0,0⟩ = true)
    : tested E T false 79 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (Count.a4 79) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a3 79) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a2 79) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (Count.a1 79) ha1 (by decide +kernel) (by rfl)) ?_
  simp


end Reservations.Exterior.CertKernel.Mixed
