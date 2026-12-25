import Reservations.UltraPairing
import Reservations.MixedRows

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem numericS000 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 0 ⟨100000000,0,0,0,0,100000000,0,0,0,0⟩ = true)
    : tested E T true 0 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a4 0)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 0)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 0)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 0)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS001 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 1 ⟨99004984,990050,4951,17,1,99004983,990049,4950,16,0⟩ = true)
    (ha5 : Ultra.pointCheck E T 1 ⟨99004984,990050,4951,17,1,99004983,990049,4950,16,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 1 ⟨99004984,990050,4951,17,0,99004983,990049,4950,16,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 1 ⟨99004976,990050,4976,0,0,99004975,990049,4975,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 1 ⟨99000000,1000000,0,0,0,99000000,1000000,0,0,0⟩ = true)
    : tested E T true 1 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 1 (Count.a4 1)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 1 (Count.a4 1)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 1)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 1)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 1)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS002 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 2 ⟨98019868,1960398,19604,131,1,98019867,1960397,19603,130,0⟩ = true)
    (ha5 : Ultra.pointCheck E T 2 ⟨98019868,1960398,19604,131,1,98019867,1960397,19603,130,0⟩ = true)
    (ha3 : Ultra.pointCheck E T 2 ⟨98019868,1960398,19604,132,0,98019867,1960397,19603,131,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 2 ⟨98019802,1960397,19802,0,0,98019801,1960396,19801,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 2 ⟨98000000,2000000,0,0,0,98000000,2000000,0,0,0⟩ = true)
    : tested E T true 2 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 2 (Count.a4 2)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 2 (Count.a4 2)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 2)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 2)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 2)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS003 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 3 ⟨97044554,2911337,43671,437,4,97044553,2911336,43670,436,3⟩ = true)
    (ha5 : Ultra.pointCheck E T 3 ⟨97044554,2911337,43671,437,4,97044553,2911336,43670,436,3⟩ = true)
    (ha3 : Ultra.pointCheck E T 3 ⟨97044553,2911337,43671,442,0,97044552,2911336,43670,441,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 3 ⟨97044335,2911331,44335,0,0,97044334,2911330,44334,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 3 ⟨97000000,3000000,0,0,0,97000000,3000000,0,0,0⟩ = true)
    : tested E T true 3 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 3 (Count.a4 3)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 3 (Count.a4 3)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 3)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 3)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 3)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS004 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 4 ⟨96078944,3843158,76864,1025,11,96078943,3843157,76863,1024,10⟩ = true)
    (ha5 : Ultra.pointCheck E T 4 ⟨96078944,3843158,76864,1025,11,96078943,3843157,76863,1024,10⟩ = true)
    (ha3 : Ultra.pointCheck E T 4 ⟨96078941,3843158,76864,1039,0,96078940,3843157,76863,1038,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 4 ⟨96078432,3843138,78432,0,0,96078431,3843137,78431,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 4 ⟨96000000,4000000,0,0,0,96000000,4000000,0,0,0⟩ = true)
    : tested E T true 4 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 4 (Count.a4 4)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 4 (Count.a4 4)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 4)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 4)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 4)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS005 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 5 ⟨95122943,4756148,118904,1982,26,95122942,4756147,118903,1981,25⟩ = true)
    (ha5 : Ultra.pointCheck E T 5 ⟨95122943,4756148,118904,1982,25,95122942,4756147,118903,1981,24⟩ = true)
    (ha3 : Ultra.pointCheck E T 5 ⟨95122935,4756147,118904,2016,0,95122934,4756146,118903,2015,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 5 ⟨95121952,4756098,121952,0,0,95121951,4756097,121951,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 5 ⟨95000000,5000000,0,0,0,95000000,5000000,0,0,0⟩ = true)
    : tested E T true 5 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 5 (Count.a4 5)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 5 (Count.a4 5)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 5)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 5)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 5)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS006 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 6 ⟨94176454,5650588,169518,3391,52,94176453,5650587,169517,3390,51⟩ = true)
    (ha5 : Ultra.pointCheck E T 6 ⟨94176454,5650588,169518,3391,51,94176453,5650587,169517,3390,50⟩ = true)
    (ha3 : Ultra.pointCheck E T 6 ⟨94176437,5650587,169518,3460,0,94176436,5650586,169517,3459,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 6 ⟨94174758,5650486,174758,0,0,94174757,5650485,174757,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 6 ⟨94000000,6000000,0,0,0,94000000,6000000,0,0,0⟩ = true)
    : tested E T true 6 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 6 (Count.a4 6)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 6 (Count.a4 6)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 6)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 6)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 6)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS007 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 7 ⟨93239382,6526757,228437,5331,95,93239381,6526756,228436,5330,94⟩ = true)
    (ha5 : Ultra.pointCheck E T 7 ⟨93239382,6526757,228437,5331,94,93239381,6526756,228436,5330,93⟩ = true)
    (ha3 : Ultra.pointCheck E T 7 ⟨93239352,6526755,228437,5458,0,93239351,6526754,228436,5457,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 7 ⟨93236715,6526571,236715,0,0,93236714,6526570,236714,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 7 ⟨93000000,7000000,0,0,0,93000000,7000000,0,0,0⟩ = true)
    : tested E T true 7 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 7 (Count.a4 7)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 7 (Count.a4 7)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 7)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 7)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 7)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS008 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 8 ⟨92311635,7384931,295398,7878,161,92311634,7384930,295397,7877,160⟩ = true)
    (ha5 : Ultra.pointCheck E T 8 ⟨92311635,7384931,295398,7878,158,92311634,7384930,295397,7877,157⟩ = true)
    (ha3 : Ultra.pointCheck E T 8 ⟨92311584,7384927,295398,8094,0,92311583,7384926,295397,8093,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 8 ⟨92307693,7384616,307693,0,0,92307692,7384615,307692,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 8 ⟨92000000,8000000,0,0,0,92000000,8000000,0,0,0⟩ = true)
    : tested E T true 8 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 8 (Count.a4 8)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 8 (Count.a4 8)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 8)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 8)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 8)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS009 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 9 ⟨91393118,8225381,370143,11105,256,91393117,8225380,370142,11104,255⟩ = true)
    (ha5 : Ultra.pointCheck E T 9 ⟨91393119,8225381,370143,11105,250,91393118,8225380,370142,11104,249⟩ = true)
    (ha3 : Ultra.pointCheck E T 9 ⟨91393038,8225374,370142,11448,0,91393037,8225373,370141,11447,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 9 ⟨91387560,8224881,387560,0,0,91387559,8224880,387559,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 9 ⟨91000000,9000000,0,0,0,91000000,9000000,0,0,0⟩ = true)
    : tested E T true 9 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 9 (Count.a4 9)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 9 (Count.a4 9)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 9)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 9)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 9)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS010 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 10 ⟨90483740,9048374,452419,15081,387,90483739,9048373,452418,15080,386⟩ = true)
    (ha5 : Ultra.pointCheck E T 10 ⟨90483742,9048375,452419,15081,378,90483741,9048374,452418,15080,377⟩ = true)
    (ha3 : Ultra.pointCheck E T 10 ⟨90483620,9048362,452419,15601,0,90483619,9048361,452418,15600,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 10 ⟨90476191,9047620,476191,0,0,90476190,9047619,476190,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 10 ⟨90000000,10000000,0,0,0,90000000,10000000,0,0,0⟩ = true)
    : tested E T true 10 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 10 (Count.a4 10)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 10 (Count.a4 10)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 10)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 10)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 10)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS011 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 11 ⟨89583411,9854176,541980,19873,562,89583410,9854175,541979,19872,561⟩ = true)
    (ha5 : Ultra.pointCheck E T 11 ⟨89583414,9854176,541980,19873,547,89583413,9854175,541979,19872,546⟩ = true)
    (ha3 : Ultra.pointCheck E T 11 ⟨89583237,9854157,541979,20629,0,89583236,9854156,541978,20628,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 11 ⟨89573460,9853081,573460,0,0,89573459,9853080,573459,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 11 ⟨89000000,11000000,0,0,0,89000000,11000000,0,0,0⟩ = true)
    : tested E T true 11 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 11 (Count.a4 11)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 11 (Count.a4 11)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 11)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 11)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 11)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS012 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 12 ⟨88692040,10643045,638583,25544,790,88692039,10643044,638582,25543,789⟩ = true)
    (ha5 : Ultra.pointCheck E T 12 ⟨88692044,10643046,638583,25544,767,88692043,10643045,638582,25543,766⟩ = true)
    (ha3 : Ultra.pointCheck E T 12 ⟨88691797,10643016,638581,26608,0,88691796,10643015,638580,26607,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 12 ⟨88679246,10641510,679246,0,0,88679245,10641509,679245,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 12 ⟨88000000,12000000,0,0,0,88000000,12000000,0,0,0⟩ = true)
    : tested E T true 12 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 12 (Count.a4 12)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 12 (Count.a4 12)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 12)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 12)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 12)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS013 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 13 ⟨87809537,11415240,741991,32153,1081,87809536,11415239,741990,32152,1080⟩ = true)
    (ha5 : Ultra.pointCheck E T 13 ⟨87809544,11415241,741991,32153,1045,87809543,11415240,741990,32152,1044⟩ = true)
    (ha3 : Ultra.pointCheck E T 13 ⟨87809207,11415197,741988,33610,0,87809206,11415196,741987,33609,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 13 ⟨87793428,11413146,793428,0,0,87793427,11413145,793427,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 13 ⟨87000000,13000000,0,0,0,87000000,13000000,0,0,0⟩ = true)
    : tested E T true 13 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 13 (Count.a4 13)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 13 (Count.a4 13)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 13)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 13)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 13)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS014 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 14 ⟨86935815,12171015,851971,39759,1443,86935814,12171014,851970,39758,1442⟩ = true)
    (ha5 : Ultra.pointCheck E T 14 ⟨86935824,12171016,851972,39759,1392,86935823,12171015,851971,39758,1391⟩ = true)
    (ha3 : Ultra.pointCheck E T 14 ⟨86935377,12170953,851967,41705,0,86935376,12170952,851966,41704,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 14 ⟨86915888,12168225,915888,0,0,86915887,12168224,915887,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 14 ⟨86000000,14000000,0,0,0,86000000,14000000,0,0,0⟩ = true)
    : tested E T true 14 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 14 (Count.a4 14)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 14 (Count.a4 14)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 14)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 14)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 14)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS015 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 15 ⟨86070785,12910618,968297,48415,1887,86070784,12910617,968296,48414,1886⟩ = true)
    (ha5 : Ultra.pointCheck E T 15 ⟨86070798,12910620,968297,48415,1816,86070797,12910619,968296,48414,1815⟩ = true)
    (ha3 : Ultra.pointCheck E T 15 ⟨86070216,12910533,968290,50963,0,86070215,12910532,968289,50962,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 15 ⟨86046512,12906977,1046512,0,0,86046511,12906976,1046511,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 15 ⟨85000000,15000000,0,0,0,85000000,15000000,0,0,0⟩ = true)
    : tested E T true 15 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 15 (Count.a4 15)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 15 (Count.a4 15)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 15)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 15)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 15)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS016 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 16 ⟨85214362,13634298,1090744,58174,2424,85214361,13634297,1090743,58173,2423⟩ = true)
    (ha5 : Ultra.pointCheck E T 16 ⟨85214379,13634301,1090745,58174,2327,85214378,13634300,1090744,58173,2326⟩ = true)
    (ha3 : Ultra.pointCheck E T 16 ⟨85213635,13634182,1090735,61450,0,85213634,13634181,1090734,61449,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 16 ⟨85185186,13629630,1185186,0,0,85185185,13629629,1185185,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 16 ⟨84000000,16000000,0,0,0,84000000,16000000,0,0,0⟩ = true)
    : tested E T true 16 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 16 (Count.a4 16)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 16 (Count.a4 16)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 16)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 16)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 16)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS017 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 17 ⟨84366459,14342298,1219096,69083,3067,84366458,14342297,1219095,69082,3066⟩ = true)
    (ha5 : Ultra.pointCheck E T 17 ⟨84366482,14342302,1219096,69083,2936,84366481,14342301,1219095,69082,2935⟩ = true)
    (ha3 : Ultra.pointCheck E T 17 ⟨84365545,14342143,1219083,73232,0,84365544,14342142,1219082,73231,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 17 ⟨84331798,14336406,1331798,0,0,84331797,14336405,1331797,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 17 ⟨83000000,17000000,0,0,0,83000000,17000000,0,0,0⟩ = true)
    : tested E T true 17 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 17 (Count.a4 17)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 17 (Count.a4 17)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 17)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 17)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 17)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS018 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 18 ⟨83526991,15034859,1353138,81189,3826,83526990,15034858,1353137,81188,3825⟩ = true)
    (ha5 : Ultra.pointCheck E T 18 ⟨83527022,15034864,1353138,81189,3654,83527021,15034863,1353137,81188,3653⟩ = true)
    (ha3 : Ultra.pointCheck E T 18 ⟨83525858,15034655,1353119,86370,0,83525857,15034654,1353118,86369,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 18 ⟨83486239,15027523,1486239,0,0,83486238,15027522,1486238,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 18 ⟨82000000,18000000,0,0,0,82000000,18000000,0,0,0⟩ = true)
    : tested E T true 18 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 18 (Count.a4 18)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 18 (Count.a4 18)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 18)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 18)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 18)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS019 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 19 ⟨82695874,15712217,1492661,94536,4715,82695873,15712216,1492660,94535,4714⟩ = true)
    (ha5 : Ultra.pointCheck E T 19 ⟨82695914,15712224,1492662,94536,4491,82695913,15712223,1492661,94535,4490⟩ = true)
    (ha3 : Ultra.pointCheck E T 19 ⟨82694487,15711953,1492636,100926,0,82694486,15711952,1492635,100925,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 19 ⟨82648402,15703197,1648402,0,0,82648401,15703196,1648401,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 19 ⟨81000000,19000000,0,0,0,81000000,19000000,0,0,0⟩ = true)
    : tested E T true 19 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 19 (Count.a4 19)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 19 (Count.a4 19)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 19)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 19)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 19)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS020 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 20 ⟨81873025,16374605,1637461,109165,5746,81873024,16374604,1637460,109164,5745⟩ = true)
    (ha5 : Ultra.pointCheck E T 20 ⟨81873076,16374616,1637462,109165,5459,81873075,16374615,1637461,109164,5458⟩ = true)
    (ha3 : Ultra.pointCheck E T 20 ⟨81871346,16374270,1637427,116960,0,81871345,16374269,1637426,116959,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 20 ⟨81818182,16363637,1818182,0,0,81818181,16363636,1818181,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 20 ⟨80000000,20000000,0,0,0,80000000,20000000,0,0,0⟩ = true)
    : tested E T true 20 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 20 (Count.a4 20)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 20 (Count.a4 20)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 20)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 20)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 20)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS021 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 21 ⟨81058362,17022256,1787337,125114,6933,81058361,17022255,1787336,125113,6932⟩ = true)
    (ha5 : Ultra.pointCheck E T 21 ⟨81058425,17022270,1787339,125114,6569,81058424,17022269,1787338,125113,6568⟩ = true)
    (ha3 : Ultra.pointCheck E T 21 ⟨81056348,17021833,1787293,134528,0,81056347,17021832,1787292,134527,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 21 ⟨80995476,17009050,1995476,0,0,80995475,17009049,1995475,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 21 ⟨79000000,21000000,0,0,0,79000000,21000000,0,0,0⟩ = true)
    : tested E T true 21 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 21 (Count.a4 21)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 21 (Count.a4 21)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 21)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 21)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 21)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS022 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 22 ⟨80251801,17655397,1942094,142421,8290,80251800,17655396,1942093,142420,8289⟩ = true)
    (ha5 : Ultra.pointCheck E T 22 ⟨80251881,17655414,1942096,142421,7834,80251880,17655413,1942095,142420,7833⟩ = true)
    (ha3 : Ultra.pointCheck E T 22 ⟨80249409,17654870,1942036,153687,0,80249408,17654869,1942035,153686,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 22 ⟨80180181,17639640,2180181,0,0,80180180,17639639,2180180,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 22 ⟨78000000,22000000,0,0,0,78000000,22000000,0,0,0⟩ = true)
    : tested E T true 22 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 22 (Count.a4 22)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 22 (Count.a4 22)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 22)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 22)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 22)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS023 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 23 ⟨79453264,18274251,2101539,161118,9830,79453263,18274250,2101538,161117,9829⟩ = true)
    (ha5 : Ultra.pointCheck E T 23 ⟨79453361,18274273,2101542,161119,9265,79453360,18274272,2101541,161118,9264⟩ = true)
    (ha3 : Ultra.pointCheck E T 23 ⟨79450444,18273603,2101465,174490,0,79450443,18273602,2101464,174489,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 23 ⟨79372198,18255606,2372198,0,0,79372197,18255605,2372197,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 23 ⟨77000000,23000000,0,0,0,77000000,23000000,0,0,0⟩ = true)
    : tested E T true 23 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 23 (Count.a4 23)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 23 (Count.a4 23)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 23)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 23)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 23)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS024 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 24 ⟨78662668,18879041,2265485,181239,11569,78662667,18879040,2265484,181238,11568⟩ = true)
    (ha5 : Ultra.pointCheck E T 24 ⟨78662787,18879069,2265489,181240,10875,78662786,18879068,2265488,181239,10874⟩ = true)
    (ha3 : Ultra.pointCheck E T 24 ⟨78659371,18878249,2265390,196991,0,78659370,18878248,2265389,196990,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 24 ⟨78571429,18857143,2571429,0,0,78571428,18857142,2571428,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 24 ⟨76000000,24000000,0,0,0,76000000,24000000,0,0,0⟩ = true)
    : tested E T true 24 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 24 (Count.a4 24)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 24 (Count.a4 24)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 24)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 24)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 24)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS025 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 25 ⟨77879936,19469984,2433748,202813,13521,77879935,19469983,2433747,202812,13520⟩ = true)
    (ha5 : Ultra.pointCheck E T 25 ⟨77880080,19470020,2433753,202813,12676,77880079,19470019,2433752,202812,12675⟩ = true)
    (ha3 : Ultra.pointCheck E T 25 ⟨77876107,19469027,2433629,221239,0,77876106,19469026,2433628,221238,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 25 ⟨77777778,19444445,2777778,0,0,77777777,19444444,2777777,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 25 ⟨75000000,25000000,0,0,0,75000000,25000000,0,0,0⟩ = true)
    : tested E T true 25 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 25 (Count.a4 25)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 25 (Count.a4 25)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 25)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 25)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 25)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS026 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 26 ⟨77104987,20047297,2606149,225867,15702,77104986,20047296,2606148,225866,15701⟩ = true)
    (ha5 : Ultra.pointCheck E T 26 ⟨77105160,20047342,2606155,225867,14682,77105159,20047341,2606154,225866,14681⟩ = true)
    (ha3 : Ultra.pointCheck E T 26 ⟨77100569,20046148,2606000,247285,0,77100568,20046147,2605999,247284,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 26 ⟨76991151,20017700,2991151,0,0,76991150,20017699,2991150,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 26 ⟨74000000,26000000,0,0,0,74000000,26000000,0,0,0⟩ = true)
    : tested E T true 26 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 26 (Count.a4 26)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 26 (Count.a4 26)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 26)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 26)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 26)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS027 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 27 ⟨76337745,20611192,2782511,250426,18128,76337744,20611191,2782510,250425,18127⟩ = true)
    (ha5 : Ultra.pointCheck E T 27 ⟨76337951,20611247,2782519,250427,16904,76337950,20611246,2782518,250426,16903⟩ = true)
    (ha3 : Ultra.pointCheck E T 27 ⟨76332677,20609823,2782327,275176,0,76332676,20609822,2782326,275175,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 27 ⟨76211454,20577093,3211454,0,0,76211453,20577092,3211453,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 27 ⟨73000000,27000000,0,0,0,73000000,27000000,0,0,0⟩ = true)
    : tested E T true 27 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 27 (Count.a4 27)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 27 (Count.a4 27)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 27)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 27)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 27)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS028 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 28 ⟨75578133,21161877,2962663,276516,20813,75578132,21161876,2962662,276515,20812⟩ = true)
    (ha5 : Ultra.pointCheck E T 28 ⟨75578376,21161946,2962673,276517,19357,75578375,21161945,2962672,276516,19356⟩ = true)
    (ha3 : Ultra.pointCheck E T 28 ⟨75572350,21160258,2962437,304957,0,75572349,21160257,2962436,304956,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 28 ⟨75438597,21122808,3438597,0,0,75438596,21122807,3438596,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 28 ⟨72000000,28000000,0,0,0,72000000,28000000,0,0,0⟩ = true)
    : tested E T true 28 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 28 (Count.a4 28)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 28 (Count.a4 28)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 28)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 28)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 28)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS029 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 29 ⟨74826073,21699561,3146437,304156,23775,74826072,21699560,3146436,304155,23774⟩ = true)
    (ha5 : Ultra.pointCheck E T 29 ⟨74826359,21699645,3146449,304157,22052,74826358,21699644,3146448,304156,22051⟩ = true)
    (ha3 : Ultra.pointCheck E T 29 ⟨74819509,21697658,3146161,336674,0,74819508,21697657,3146160,336673,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 29 ⟨74672490,21655022,3672490,0,0,74672489,21655021,3672489,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 29 ⟨71000000,29000000,0,0,0,71000000,29000000,0,0,0⟩ = true)
    : tested E T true 29 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 29 (Count.a4 29)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 29 (Count.a4 29)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 29)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 29)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 29)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS030 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 30 ⟨74081490,22224447,3333668,333367,27030,74081489,22224446,3333667,333366,27029⟩ = true)
    (ha5 : Ultra.pointCheck E T 30 ⟨74081825,22224548,3333683,333369,25003,74081824,22224547,3333682,333368,25002⟩ = true)
    (ha3 : Ultra.pointCheck E T 30 ⟨74074075,22222223,3333334,370371,0,74074074,22222222,3333333,370370,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 30 ⟨73913044,22173914,3913044,0,0,73913043,22173913,3913043,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 30 ⟨70000000,30000000,0,0,0,70000000,30000000,0,0,0⟩ = true)
    : tested E T true 30 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 30 (Count.a4 30)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 30 (Count.a4 30)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 30)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 30)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 30)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS031 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 31 ⟨73344310,22736736,3524195,364167,30594,73344309,22736735,3524194,364166,30593⟩ = true)
    (ha5 : Ultra.pointCheck E T 31 ⟨73344699,22736857,3524213,364169,28224,73344698,22736856,3524212,364168,28223⟩ = true)
    (ha3 : Ultra.pointCheck E T 31 ⟨73335969,22734151,3523794,406088,0,73335968,22734150,3523793,406087,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 31 ⟨73160174,22679654,4160174,0,0,73160173,22679653,4160173,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 31 ⟨69000000,31000000,0,0,0,69000000,31000000,0,0,0⟩ = true)
    : tested E T true 31 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 31 (Count.a4 31)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 31 (Count.a4 31)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 31)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 31)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 31)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS032 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 32 ⟨72614458,23236627,3717861,396572,34485,72614457,23236626,3717860,396571,34484⟩ = true)
    (ha5 : Ultra.pointCheck E T 32 ⟨72614908,23236771,3717884,396575,31726,72614907,23236770,3717883,396574,31725⟩ = true)
    (ha3 : Ultra.pointCheck E T 32 ⟨72605115,23233637,3717382,443867,0,72605114,23233636,3717381,443866,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 32 ⟨72413794,23172414,4413794,0,0,72413793,23172413,4413793,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 32 ⟨68000000,32000000,0,0,0,68000000,32000000,0,0,0⟩ = true)
    : tested E T true 32 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 32 (Count.a4 32)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 32 (Count.a4 32)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 32)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 32)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 32)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS033 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 33 ⟨71891860,23724314,3914512,430597,38719,71891859,23724313,3914511,430596,38718⟩ = true)
    (ha5 : Ultra.pointCheck E T 33 ⟨71892378,23724485,3914540,430600,35525,71892377,23724484,3914539,430599,35524⟩ = true)
    (ha3 : Ultra.pointCheck E T 33 ⟨71881437,23720874,3913945,483746,0,71881436,23720873,3913944,483745,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 33 ⟨71673820,23652361,4673820,0,0,71673819,23652360,4673819,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 33 ⟨67000000,33000000,0,0,0,67000000,33000000,0,0,0⟩ = true)
    : tested E T true 33 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 33 (Count.a4 33)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 33 (Count.a4 33)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 33)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 33)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 33)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS034 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 34 ⟨71176445,24199992,4113999,466254,43314,71176444,24199991,4113998,466253,43313⟩ = true)
    (ha5 : Ultra.pointCheck E T 34 ⟨71177038,24200193,4114033,466258,39632,71177037,24200192,4114032,466257,39631⟩ = true)
    (ha3 : Ultra.pointCheck E T 34 ⟨71164857,24196052,4113329,525764,0,71164856,24196051,4113328,525763,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 34 ⟨70940171,24119659,4940171,0,0,70940170,24119658,4940170,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 34 ⟨66000000,34000000,0,0,0,66000000,34000000,0,0,0⟩ = true)
    : tested E T true 34 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 34 (Count.a4 34)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 34 (Count.a4 34)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 34)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 34)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 34)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS035 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 35 ⟨70468139,24663849,4316174,503554,48286,70468138,24663848,4316173,503553,48285⟩ = true)
    (ha5 : Ultra.pointCheck E T 35 ⟨70468816,24664086,4316215,503559,44062,70468815,24664085,4316214,503558,44061⟩ = true)
    (ha3 : Ultra.pointCheck E T 35 ⟨70455301,24659356,4315388,569957,0,70455300,24659355,4315387,569956,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 35 ⟨70212766,24574469,5212766,0,0,70212765,24574468,5212765,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 35 ⟨65000000,35000000,0,0,0,65000000,35000000,0,0,0⟩ = true)
    : tested E T true 35 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 35 (Count.a4 35)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 35 (Count.a4 35)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 35)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 35)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 35)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS036 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 36 ⟨69766872,25116074,4520894,542508,53655,69766871,25116073,4520893,542507,53654⟩ = true)
    (ha5 : Ultra.pointCheck E T 36 ⟨69767641,25116351,4520944,542514,48827,69767640,25116350,4520943,542513,48826⟩ = true)
    (ha3 : Ultra.pointCheck E T 36 ⟨69752695,25110971,4519975,616361,0,69752694,25110970,4519974,616360,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 36 ⟨69491526,25016950,5491526,0,0,69491525,25016949,5491525,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 36 ⟨64000000,36000000,0,0,0,64000000,36000000,0,0,0⟩ = true)
    : tested E T true 36 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 36 (Count.a4 36)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 36 (Count.a4 36)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 36)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 36)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 36)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS037 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 37 ⟨69072572,25556852,4728018,583123,59437,69072571,25556851,4728017,583122,59436⟩ = true)
    (ha5 : Ultra.pointCheck E T 37 ⟨69073443,25557174,4728078,583130,53940,69073442,25557173,4728077,583129,53939⟩ = true)
    (ha3 : Ultra.pointCheck E T 37 ⟨69056966,25551078,4726950,665009,0,69056965,25551077,4726949,665008,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 37 ⟨68776372,25447258,5776372,0,0,68776371,25447257,5776371,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 37 ⟨63000000,37000000,0,0,0,63000000,37000000,0,0,0⟩ = true)
    : tested E T true 37 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 37 (Count.a4 37)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 37 (Count.a4 37)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 37)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 37)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 37)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS038 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 38 ⟨68385171,25986365,4937410,625406,65651,68385170,25986364,4937409,625405,65650⟩ = true)
    (ha5 : Ultra.pointCheck E T 38 ⟨68386153,25986738,4937481,625415,59415,68386152,25986737,4937480,625414,59414⟩ = true)
    (ha3 : Ultra.pointCheck E T 38 ⟨68368040,25979855,4936173,715934,0,68368039,25979854,4936172,715933,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 38 ⟨68067227,25865547,6067227,0,0,68067226,25865546,6067226,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 38 ⟨62000000,38000000,0,0,0,62000000,38000000,0,0,0⟩ = true)
    : tested E T true 38 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 38 (Count.a4 38)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 38 (Count.a4 38)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 38)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 38)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 38)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS039 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 39 ⟨67704598,26404794,5148935,669362,72314,67704597,26404793,5148934,669361,72313⟩ = true)
    (ha5 : Ultra.pointCheck E T 39 ⟨67705701,26405224,5149019,669373,65264,67705700,26405223,5149018,669372,65263⟩ = true)
    (ha3 : Ultra.pointCheck E T 39 ⟨67685845,26397480,5147509,769168,0,67685844,26397479,5147508,769167,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 39 ⟨67364017,26271967,6364017,0,0,67364016,26271966,6364016,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 39 ⟨61000000,39000000,0,0,0,61000000,39000000,0,0,0⟩ = true)
    : tested E T true 39 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 39 (Count.a4 39)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 39 (Count.a4 39)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 39)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 39)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 39)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS040 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 40 ⟨67030785,26812314,5362463,714996,79444,67030784,26812313,5362462,714995,79443⟩ = true)
    (ha5 : Ultra.pointCheck E T 40 ⟨67032020,26812808,5362562,715009,71501,67032019,26812807,5362561,715008,71500⟩ = true)
    (ha3 : Ultra.pointCheck E T 40 ⟨67010310,26804124,5360825,824743,0,67010309,26804123,5360824,824742,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 40 ⟨66666667,26666667,6666667,0,0,66666666,26666666,6666666,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 40 ⟨60000000,40000000,0,0,0,60000000,40000000,0,0,0⟩ = true)
    : tested E T true 40 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 40 (Count.a4 40)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 40 (Count.a4 40)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 40)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 40)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 40)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS041 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 41 ⟨66363664,27209103,5577866,762309,87061,66363663,27209102,5577865,762308,87060⟩ = true)
    (ha5 : Ultra.pointCheck E T 41 ⟨66365043,27209668,5577982,762325,78139,66365042,27209667,5577981,762324,78138⟩ = true)
    (ha3 : Ultra.pointCheck E T 41 ⟨66341364,27199960,5575992,882686,0,66341363,27199959,5575991,882685,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 41 ⟨65975104,27049793,6975104,0,0,65975103,27049792,6975103,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 41 ⟨59000000,41000000,0,0,0,59000000,41000000,0,0,0⟩ = true)
    : tested E T true 41 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 41 (Count.a4 41)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 41 (Count.a4 41)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 41)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 41)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 41)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS042 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 42 ⟨65703168,27595331,5795020,811303,95181,65703167,27595330,5795019,811302,95180⟩ = true)
    (ha5 : Ultra.pointCheck E T 42 ⟨65704703,27595976,5795155,811322,85189,65704702,27595975,5795154,811321,85188⟩ = true)
    (ha3 : Ultra.pointCheck E T 42 ⟨65678937,27585154,5792883,943028,0,65678936,27585153,5792882,943027,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 42 ⟨65289257,27421488,7289257,0,0,65289256,27421487,7289256,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 42 ⟨58000000,42000000,0,0,0,58000000,42000000,0,0,0⟩ = true)
    : tested E T true 42 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 42 (Count.a4 42)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 42 (Count.a4 42)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 42)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 42)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 42)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS043 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 43 ⟨65049229,27971169,6013802,861979,103824,65049228,27971168,6013801,861978,103823⟩ = true)
    (ha5 : Ultra.pointCheck E T 43 ⟨65050934,27971902,6013959,862001,92666,65050933,27971901,6013958,862000,92665⟩ = true)
    (ha3 : Ultra.pointCheck E T 43 ⟨65022961,27959873,6011373,1005794,0,65022960,27959872,6011372,1005793,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 43 ⟨64609054,27781894,7609054,0,0,64609053,27781893,7609053,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 43 ⟨57000000,43000000,0,0,0,57000000,43000000,0,0,0⟩ = true)
    : tested E T true 43 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 43 (Count.a4 43)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 43 (Count.a4 43)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 43)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 43)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 43)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS044 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 44 ⟨64401783,28336785,6234093,914334,113008,64401782,28336784,6234092,914333,113007⟩ = true)
    (ha5 : Ultra.pointCheck E T 44 ⟨64403670,28337615,6234276,914361,100580,64403669,28337614,6234275,914360,100579⟩ = true)
    (ha3 : Ultra.pointCheck E T 44 ⟨64373366,28324281,6231342,1071012,0,64373365,28324280,6231341,1071011,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 44 ⟨63934427,28131148,7934427,0,0,63934426,28131147,7934426,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 44 ⟨56000000,44000000,0,0,0,56000000,44000000,0,0,0⟩ = true)
    : tested E T true 44 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 44 (Count.a4 44)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 44 (Count.a4 44)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 44)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 44)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 44)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS045 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 45 ⟨63760763,28692344,6455778,968367,122751,63760762,28692343,6455777,968366,122750⟩ = true)
    (ha5 : Ultra.pointCheck E T 45 ⟨63762848,28693282,6455989,968399,108945,63762847,28693281,6455988,968398,108944⟩ = true)
    (ha3 : Ultra.pointCheck E T 45 ⟨63730085,28678538,6452672,1138707,0,63730084,28678537,6452671,1138706,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 45 ⟨63265307,28469388,8265307,0,0,63265306,28469387,8265306,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 45 ⟨55000000,45000000,0,0,0,55000000,45000000,0,0,0⟩ = true)
    : tested E T true 45 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 45 (Count.a4 45)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 45 (Count.a4 45)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 45)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 45)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 45)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS046 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 46 ⟨63126105,29038009,6678742,1024074,133072,63126104,29038008,6678741,1024073,133071⟩ = true)
    (ha5 : Ultra.pointCheck E T 46 ⟨63128402,29039065,6678985,1024112,117773,63128401,29039064,6678984,1024111,117772⟩ = true)
    (ha3 : Ultra.pointCheck E T 46 ⟨63093050,29022803,6675245,1208903,0,63093049,29022802,6675244,1208902,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 46 ⟨62601627,28796748,8601627,0,0,62601626,28796747,8601626,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 46 ⟨54000000,46000000,0,0,0,54000000,46000000,0,0,0⟩ = true)
    : tested E T true 46 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 46 (Count.a4 46)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 46 (Count.a4 46)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 46)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 46)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 46)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS047 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 47 ⟨62497745,29373940,6902876,1081451,143990,62497744,29373939,6902875,1081450,143989⟩ = true)
    (ha5 : Ultra.pointCheck E T 47 ⟨62500269,29375127,6903155,1081495,127076,62500268,29375126,6903154,1081494,127075⟩ = true)
    (ha3 : Ultra.pointCheck E T 47 ⟨62462196,29357232,6898950,1281624,0,62462195,29357231,6898949,1281623,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 47 ⟨61943320,29113361,8943320,0,0,61943319,29113360,8943319,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 47 ⟨53000000,47000000,0,0,0,53000000,47000000,0,0,0⟩ = true)
    : tested E T true 47 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 47 (Count.a4 47)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 47 (Count.a4 47)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 47)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 47)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 47)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS048 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 48 ⟨61875619,29700298,7128072,1140492,155522,61875618,29700297,7128071,1140491,155521⟩ = true)
    (ha5 : Ultra.pointCheck E T 48 ⟨61878387,29701626,7128391,1140543,136866,61878386,29701625,7128390,1140542,136865⟩ = true)
    (ha3 : Ultra.pointCheck E T 48 ⟨61837456,29681979,7123675,1356891,0,61837455,29681978,7123674,1356890,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 48 ⟨61290323,29419355,9290323,0,0,61290322,29419354,9290322,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 48 ⟨52000000,48000000,0,0,0,52000000,48000000,0,0,0⟩ = true)
    : tested E T true 48 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 48 (Count.a4 48)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 48 (Count.a4 48)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 48)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 48)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 48)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS049 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 49 ⟨61259665,30017236,7354223,1201190,167688,61259664,30017235,7354222,1201189,167687⟩ = true)
    (ha5 : Ultra.pointCheck E T 49 ⟨61262694,30018720,7354587,1201250,147154,61262693,30018719,7354586,1201249,147153⟩ = true)
    (ha3 : Ultra.pointCheck E T 49 ⟨61218766,29997196,7349313,1434727,0,61218765,29997195,7349312,1434726,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 49 ⟨60642571,29714860,9642571,0,0,60642570,29714859,9642570,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 49 ⟨51000000,49000000,0,0,0,51000000,49000000,0,0,0⟩ = true)
    : tested E T true 49 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 49 (Count.a4 49)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 49 (Count.a4 49)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 49)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 49)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 49)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS050 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 50 ⟨60649820,30324910,7581228,1263538,180506,60649819,30324909,7581227,1263537,180505⟩ = true)
    (ha5 : Ultra.pointCheck E T 50 ⟨60653127,30326564,7581641,1263607,157951,60653126,30326563,7581640,1263606,157950⟩ = true)
    (ha3 : Ultra.pointCheck E T 50 ⟨60606061,30303031,7575758,1515152,0,60606060,30303030,7575757,1515151,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 50 ⟨60000000,30000000,10000000,0,0,60000000,30000000,10000000,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 50 ⟨50000000,50000000,0,0,0,50000000,50000000,0,0,0⟩ = true)
    : tested E T true 50 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 50 (Count.a4 50)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 50 (Count.a4 50)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 50)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 50)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 50)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS051 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 51 ⟨60046023,30623472,7808986,1327528,193994,60046022,30623471,7808985,1327527,193993⟩ = true)
    (ha5 : Ultra.pointCheck E T 51 ⟨60049627,30625310,7809454,1327608,169270,60049626,30625309,7809453,1327607,169269⟩ = true)
    (ha3 : Ultra.pointCheck E T 51 ⟨59999278,30599632,7802906,1598186,0,59999277,30599631,7802905,1598185,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 51 ⟨59362550,30274901,10362550,0,0,59362549,30274900,10362549,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 51 ⟨49000000,51000000,0,0,0,49000000,51000000,0,0,0⟩ = true)
    : tested E T true 51 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 51 (Count.a4 51)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 51 (Count.a4 51)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 51)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 51)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 51)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS052 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 52 ⟨59448212,30913070,8037399,1393150,208172,59448211,30913069,8037398,1393149,208171⟩ = true)
    (ha5 : Ultra.pointCheck E T 52 ⟨59452132,30915109,8037929,1393241,181122,59452131,30915108,8037928,1393240,181121⟩ = true)
    (ha3 : Ultra.pointCheck E T 52 ⟨59398353,30887144,8030658,1683848,0,59398352,30887143,8030657,1683847,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 52 ⟨58730159,30539683,10730159,0,0,58730158,30539682,10730158,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 52 ⟨48000000,52000000,0,0,0,48000000,52000000,0,0,0⟩ = true)
    : tested E T true 52 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 52 (Count.a4 52)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 52 (Count.a4 52)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 52)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 52)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 52)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS053 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 53 ⟨58856327,31193854,8266372,1460393,223058,58856326,31193853,8266371,1460392,223057⟩ = true)
    (ha5 : Ultra.pointCheck E T 53 ⟨58860584,31196110,8266969,1460498,193516,58860583,31196109,8266968,1460497,193515⟩ = true)
    (ha3 : Ultra.pointCheck E T 53 ⟨58803224,31165709,8258913,1772156,0,58803223,31165708,8258912,1772155,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 53 ⟨58102767,30794467,11102767,0,0,58102766,30794466,11102766,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 53 ⟨47000000,53000000,0,0,0,47000000,53000000,0,0,0⟩ = true)
    : tested E T true 53 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 53 (Count.a4 53)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 53 (Count.a4 53)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 53)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 53)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 53)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS054 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 54 ⟨58270309,31465967,8495811,1529246,238669,58270308,31465966,8495810,1529245,238668⟩ = true)
    (ha5 : Ultra.pointCheck E T 54 ⟨58274922,31468458,8496484,1529368,206465,58274921,31468457,8496483,1529367,206464⟩ = true)
    (ha3 : Ultra.pointCheck E T 54 ⟨58213830,31435468,8487577,1863127,0,58213829,31435467,8487576,1863126,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 54 ⟨57480315,31039371,11480315,0,0,57480314,31039370,11480314,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 54 ⟨46000000,54000000,0,0,0,46000000,54000000,0,0,0⟩ = true)
    : tested E T true 54 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 54 (Count.a4 54)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 54 (Count.a4 54)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 54)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 54)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 54)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS055 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 55 ⟨57690097,31729554,8725628,1599699,255025,57690096,31729553,8725627,1599698,255024⟩ = true)
    (ha5 : Ultra.pointCheck E T 55 ⟨57695089,31732299,8726383,1599837,219978,57695088,31732298,8726382,1599836,219977⟩ = true)
    (ha3 : Ultra.pointCheck E T 55 ⟨57630109,31696560,8716554,1956778,0,57630108,31696559,8716553,1956777,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 55 ⟨56862746,31274510,11862746,0,0,56862745,31274509,11862745,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 55 ⟨45000000,55000000,0,0,0,45000000,55000000,0,0,0⟩ = true)
    : tested E T true 55 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 55 (Count.a4 55)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 55 (Count.a4 55)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 55)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 55)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 55)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS056 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 56 ⟨57115634,31984755,8955732,1671737,272144,57115633,31984754,8955731,1671736,272143⟩ = true)
    (ha5 : Ultra.pointCheck E T 56 ⟨57121027,31987775,8956577,1671895,234066,57121026,31987774,8956576,1671894,234065⟩ = true)
    (ha3 : Ultra.pointCheck E T 56 ⟨57052002,31949121,8945754,2053124,0,57052001,31949120,8945753,2053123,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 56 ⟨56250000,31500000,12250000,0,0,56250000,31500000,12250000,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 56 ⟨44000000,56000000,0,0,0,44000000,56000000,0,0,0⟩ = true)
    : tested E T true 56 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 56 (Count.a4 56)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 56 (Count.a4 56)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 56)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 56)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 56)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS057 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 57 ⟨56546862,32231711,9186038,1745348,290044,56546861,32231710,9186037,1745347,290043⟩ = true)
    (ha5 : Ultra.pointCheck E T 57 ⟨56552678,32235027,9186983,1745527,248738,56552677,32235026,9186982,1745526,248737⟩ = true)
    (ha3 : Ultra.pointCheck E T 57 ⟨56479448,32193286,9175087,2152181,0,56479447,32193285,9175086,2152180,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 57 ⟨55642024,31715954,12642024,0,0,55642023,31715953,12642023,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 57 ⟨43000000,57000000,0,0,0,43000000,57000000,0,0,0⟩ = true)
    : tested E T true 57 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 57 (Count.a4 57)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 57 (Count.a4 57)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 57)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 57)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 57)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS058 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 58 ⟨55983722,32470559,9416462,1820516,308743,55983721,32470558,9416461,1820515,308742⟩ = true)
    (ha5 : Ultra.pointCheck E T 58 ⟨55989985,32474192,9417516,1820720,264005,55989984,32474191,9417515,1820719,264004⟩ = true)
    (ha3 : Ultra.pointCheck E T 58 ⟨55912389,32429186,9404464,2253963,0,55912388,32429185,9404463,2253962,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 58 ⟨55038760,31922481,13038760,0,0,55038759,31922480,13038759,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 58 ⟨42000000,58000000,0,0,0,42000000,58000000,0,0,0⟩ = true)
    : tested E T true 58 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 58 (Count.a4 58)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 58 (Count.a4 58)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 58)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 58)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 58)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS059 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 59 ⟨55426158,32701433,9646923,1897229,328260,55426157,32701432,9646922,1897228,328259⟩ = true)
    (ha5 : Ultra.pointCheck E T 59 ⟨55432893,32705407,9648095,1897459,279876,55432892,32705406,9648094,1897458,279875⟩ = true)
    (ha3 : Ultra.pointCheck E T 59 ⟨55350766,32656952,9633801,2358483,0,55350765,32656951,9633800,2358482,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 59 ⟨54440155,32119692,13440155,0,0,54440154,32119691,13440154,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 59 ⟨41000000,59000000,0,0,0,41000000,59000000,0,0,0⟩ = true)
    : tested E T true 59 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 59 (Count.a4 59)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 59 (Count.a4 59)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 59)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 59)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 59)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS060 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 60 ⟨54874113,32924468,9877341,1975469,348613,54874112,32924467,9877340,1975468,348612⟩ = true)
    (ha5 : Ultra.pointCheck E T 60 ⟨54881345,32928807,9878642,1975729,296360,54881344,32928806,9878641,1975728,296359⟩ = true)
    (ha3 : Ultra.pointCheck E T 60 ⟨54794521,32876713,9863014,2465754,0,54794520,32876712,9863013,2465753,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 60 ⟨53846154,32307693,13846154,0,0,53846153,32307692,13846153,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 60 ⟨40000000,60000000,0,0,0,40000000,60000000,0,0,0⟩ = true)
    : tested E T true 60 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 60 (Count.a4 60)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 60 (Count.a4 60)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 60)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 60)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 60)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS061 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 61 ⟨54327532,33139794,10107638,2055220,369819,54327531,33139793,10107637,2055219,369818⟩ = true)
    (ha5 : Ultra.pointCheck E T 61 ⟨54335287,33144525,10109080,2055513,313466,54335286,33144524,10109079,2055512,313465⟩ = true)
    (ha3 : Ultra.pointCheck E T 61 ⟨54243597,33088595,10092022,2575788,0,54243596,33088594,10092021,2575787,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 61 ⟨53256705,32486591,14256705,0,0,53256704,32486590,14256704,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 61 ⟨39000000,61000000,0,0,0,39000000,61000000,0,0,0⟩ = true)
    : tested E T true 61 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 61 (Count.a4 61)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 61 (Count.a4 61)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 61)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 61)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 61)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS062 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 62 ⟨53786359,33347542,10337739,2136466,391897,53786358,33347541,10337738,2136465,391896⟩ = true)
    (ha5 : Ultra.pointCheck E T 62 ⟨53794663,33352691,10339335,2136796,331204,53794662,33352690,10339334,2136795,331203⟩ = true)
    (ha3 : Ultra.pointCheck E T 62 ⟨53697938,33292722,10320744,2688598,0,53697937,33292721,10320743,2688597,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 62 ⟨52671756,32656489,14671756,0,0,52671755,32656488,14671755,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 62 ⟨38000000,62000000,0,0,0,38000000,62000000,0,0,0⟩ = true)
    : tested E T true 62 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 62 (Count.a4 62)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 62 (Count.a4 62)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 62)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 62)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 62)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS063 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 63 ⟨53250539,33547840,10567570,2219190,414864,53250538,33547839,10567569,2219189,414863⟩ = true)
    (ha5 : Ultra.pointCheck E T 63 ⟨53259421,33553435,10569333,2219560,349581,53259420,33553434,10569332,2219559,349580⟩ = true)
    (ha3 : Ultra.pointCheck E T 63 ⟨53157488,33489218,10549104,2804193,0,53157487,33489217,10549103,2804192,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 63 ⟨52091255,32817491,15091255,0,0,52091254,32817490,15091254,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 63 ⟨37000000,63000000,0,0,0,37000000,63000000,0,0,0⟩ = true)
    : tested E T true 63 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 63 (Count.a4 63)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 63 (Count.a4 63)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 63)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 63)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 63)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS064 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 64 ⟨52720019,33740812,10797060,2303373,438738,52720018,33740811,10797059,2303372,438737⟩ = true)
    (ha5 : Ultra.pointCheck E T 64 ⟨52729506,33746884,10799003,2303788,368606,52729505,33746883,10799002,2303787,368605⟩ = true)
    (ha3 : Ultra.pointCheck E T 64 ⟨52622191,33678202,10777025,2922583,0,52622190,33678201,10777024,2922582,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 64 ⟨51515152,32969697,15515152,0,0,51515151,32969696,15515151,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 64 ⟨36000000,64000000,0,0,0,36000000,64000000,0,0,0⟩ = true)
    : tested E T true 64 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 64 (Count.a4 64)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 64 (Count.a4 64)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 64)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 64)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 64)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS065 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 65 ⟨52194744,33926584,11026140,2388997,463537,52194743,33926583,11026139,2388996,463536⟩ = true)
    (ha5 : Ultra.pointCheck E T 65 ⟨52204866,33933163,11028278,2389461,388288,52204865,33933162,11028277,2389460,388287⟩ = true)
    (ha3 : Ultra.pointCheck E T 65 ⟨52091993,33859795,11004434,3043780,0,52091992,33859794,11004433,3043779,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 65 ⟨50943397,33113208,15943397,0,0,50943396,33113207,15943396,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 65 ⟨35000000,65000000,0,0,0,35000000,65000000,0,0,0⟩ = true)
    : tested E T true 65 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 65 (Count.a4 65)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 65 (Count.a4 65)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 65)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 65)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 65)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS066 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 66 ⟨51674662,34105277,11254742,2476044,489278,51674661,34105276,11254741,2476043,489277⟩ = true)
    (ha5 : Ultra.pointCheck E T 66 ⟨51685449,34112396,11257091,2476560,408633,51685448,34112395,11257090,2476559,408632⟩ = true)
    (ha3 : Ultra.pointCheck E T 66 ⟨51566839,34034114,11231258,3167791,0,51566838,34034113,11231257,3167790,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 66 ⟨50375940,33248121,16375940,0,0,50375939,33248120,16375939,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 66 ⟨34000000,66000000,0,0,0,34000000,66000000,0,0,0⟩ = true)
    : tested E T true 66 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 66 (Count.a4 66)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 66 (Count.a4 66)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 66)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 66)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 66)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS067 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 67 ⟨51159719,34277012,11482799,2564492,515979,51159718,34277011,11482798,2564491,515978⟩ = true)
    (ha5 : Ultra.pointCheck E T 67 ⟨51171202,34284705,11485377,2565068,429649,51171201,34284704,11485376,2565067,429648⟩ = true)
    (ha3 : Ultra.pointCheck E T 67 ⟨51046676,34201273,11457427,3294625,0,51046675,34201272,11457426,3294624,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 67 ⟨49812735,33374532,16812735,0,0,49812734,33374531,16812734,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 67 ⟨33000000,67000000,0,0,0,33000000,67000000,0,0,0⟩ = true)
    : tested E T true 67 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 67 (Count.a4 67)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 67 (Count.a4 67)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 67)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 67)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 67)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS068 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 68 ⟨50649865,34441908,11710249,2654324,543657,50649864,34441907,11710248,2654323,543656⟩ = true)
    (ha5 : Ultra.pointCheck E T 68 ⟨50662074,34450210,11713072,2654963,451344,50662073,34450209,11713071,2654962,451343⟩ = true)
    (ha3 : Ultra.pointCheck E T 68 ⟨50531452,34361388,11682872,3424290,0,50531451,34361387,11682871,3424289,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 68 ⟨49253732,33492538,17253732,0,0,49253731,33492537,17253731,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 68 ⟨32000000,68000000,0,0,0,32000000,68000000,0,0,0⟩ = true)
    : tested E T true 68 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 68 (Count.a4 68)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 68 (Count.a4 68)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 68)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 68)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 68)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS069 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 69 ⟨50145046,34600082,11937029,2745517,572329,50145045,34600081,11937028,2745516,572328⟩ = true)
    (ha5 : Ultra.pointCheck E T 69 ⟨50158014,34609030,11940116,2746227,473725,50158013,34609029,11940115,2746226,473724⟩ = true)
    (ha3 : Ultra.pointCheck E T 69 ⟨50021113,34514568,11907526,3556794,0,50021112,34514567,11907525,3556793,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 69 ⟨48698885,33602231,17698885,0,0,48698884,33602230,17698884,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 69 ⟨31000000,69000000,0,0,0,31000000,69000000,0,0,0⟩ = true)
    : tested E T true 69 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 69 (Count.a4 69)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 69 (Count.a4 69)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 69)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 69)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 69)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS070 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 70 ⟨49645213,34751649,12163078,2838052,602011,49645212,34751648,12163077,2838051,602010⟩ = true)
    (ha5 : Ultra.pointCheck E T 70 ⟨49658972,34761281,12166449,2838838,496797,49658971,34761280,12166448,2838837,496796⟩ = true)
    (ha3 : Ultra.pointCheck E T 70 ⟨49515609,34660926,12131325,3692143,0,49515608,34660925,12131324,3692142,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 70 ⟨48148149,33703704,18148149,0,0,48148148,33703703,18148148,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 70 ⟨30000000,70000000,0,0,0,30000000,70000000,0,0,0⟩ = true)
    : tested E T true 70 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 70 (Count.a4 70)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 70 (Count.a4 70)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 70)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 70)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 70)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS071 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 71 ⟨49150314,34896723,12388337,2931907,632722,49150313,34896722,12388336,2931906,632721⟩ = true)
    (ha5 : Ultra.pointCheck E T 71 ⟨49164898,34907078,12392013,2932777,520568,49164897,34907077,12392012,2932776,520567⟩ = true)
    (ha3 : Ultra.pointCheck E T 71 ⟨49014887,34800570,12354203,3830343,0,49014886,34800569,12354202,3830342,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 71 ⟨47601477,33797048,18601477,0,0,47601476,33797047,18601476,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 71 ⟨29000000,71000000,0,0,0,29000000,71000000,0,0,0⟩ = true)
    : tested E T true 71 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 71 (Count.a4 71)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 71 (Count.a4 71)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 71)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 71)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 71)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS072 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 72 ⟨48660299,35035416,12612750,3027060,664477,48660298,35035415,12612749,3027059,664476⟩ = true)
    (ha5 : Ultra.pointCheck E T 72 ⟨48675744,35046536,12616753,3028021,545044,48675743,35046535,12616752,3028020,545043⟩ = true)
    (ha3 : Ultra.pointCheck E T 72 ⟨48518897,34933606,12576099,3971400,0,48518896,34933605,12576098,3971399,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 72 ⟨47058824,33882353,19058824,0,0,47058823,33882352,19058823,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 72 ⟨28000000,72000000,0,0,0,28000000,72000000,0,0,0⟩ = true)
    : tested E T true 72 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 72 (Count.a4 72)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 72 (Count.a4 72)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 72)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 72)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 72)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS073 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 73 ⟨48175120,35167838,12836261,3123491,697293,48175119,35167837,12836260,3123490,697292⟩ = true)
    (ha5 : Ultra.pointCheck E T 73 ⟨48191459,35179765,12840615,3124550,570231,48191458,35179764,12840614,3124549,570230⟩ = true)
    (ha3 : Ultra.pointCheck E T 73 ⟨48027590,35060141,12796952,4115320,0,48027589,35060140,12796951,4115319,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 73 ⟨46520147,33959707,19520147,0,0,46520146,33959706,19520146,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 73 ⟨27000000,73000000,0,0,0,27000000,73000000,0,0,0⟩ = true)
    : tested E T true 73 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 73 (Count.a4 73)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 73 (Count.a4 73)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 73)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 73)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 73)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS074 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 74 ⟨47694726,35294097,13058816,3221175,731187,47694725,35294096,13058815,3221174,731186⟩ = true)
    (ha5 : Ultra.pointCheck E T 74 ⟨47711996,35306877,13063545,3222341,596134,47711995,35306876,13063544,3222340,596133⟩ = true)
    (ha3 : Ultra.pointCheck E T 74 ⟨47540915,35180277,13016703,4262107,0,47540914,35180276,13016702,4262106,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 74 ⟨45985402,34029198,19985402,0,0,45985401,34029197,19985401,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 74 ⟨26000000,74000000,0,0,0,26000000,74000000,0,0,0⟩ = true)
    : tested E T true 74 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 74 (Count.a4 74)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 74 (Count.a4 74)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 74)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 74)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 74)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS075 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 75 ⟨47219070,35414302,13280364,3320091,766175,47219069,35414301,13280363,3320090,766174⟩ = true)
    (ha5 : Ultra.pointCheck E T 75 ⟨47237307,35427980,13285493,3321374,622758,47237306,35427979,13285492,3321373,622757⟩ = true)
    (ha3 : Ultra.pointCheck E T 75 ⟨47058824,35294118,13235295,4411765,0,47058823,35294117,13235294,4411764,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 75 ⟨45454546,34090910,20454546,0,0,45454545,34090909,20454545,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 75 ⟨25000000,75000000,0,0,0,25000000,75000000,0,0,0⟩ = true)
    : tested E T true 75 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 75 (Count.a4 75)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 75 (Count.a4 75)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 75)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 75)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 75)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS076 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 76 ⟨46748102,35528558,13500852,3420216,802273,46748101,35528557,13500851,3420215,802272⟩ = true)
    (ha5 : Ultra.pointCheck E T 76 ⟨46767345,35543182,13506409,3421624,650109,46767344,35543181,13506408,3421623,650108⟩ = true)
    (ha3 : Ultra.pointCheck E T 76 ⟨46581268,35401764,13452671,4564299,0,46581267,35401763,13452670,4564298,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 76 ⟨44927537,34144928,20927537,0,0,44927536,34144927,20927536,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 76 ⟨24000000,76000000,0,0,0,24000000,76000000,0,0,0⟩ = true)
    : tested E T true 76 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 76 (Count.a4 76)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 76 (Count.a4 76)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 76)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 76)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 76)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS077 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 77 ⟨46281777,35636968,13720233,3521527,839497,46281776,35636967,13720232,3521526,839496⟩ = true)
    (ha5 : Ultra.pointCheck E T 77 ⟨46302062,35652588,13726247,3523070,678191,46302061,35652587,13726246,3523069,678190⟩ = true)
    (ha3 : Ultra.pointCheck E T 77 ⟨46108200,35503314,13668776,4719712,0,46108199,35503313,13668775,4719711,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 77 ⟨44404333,34191336,21404333,0,0,44404332,34191335,21404332,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 77 ⟨23000000,77000000,0,0,0,23000000,77000000,0,0,0⟩ = true)
    : tested E T true 77 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 77 (Count.a4 77)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 77 (Count.a4 77)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 77)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 77)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 77)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS078 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 78 ⟨45820046,35739636,13938458,3624000,877864,45820045,35739635,13938457,3623999,877863⟩ = true)
    (ha5 : Ultra.pointCheck E T 78 ⟨45841412,35756302,13944958,3625689,707010,45841411,35756301,13944957,3625688,707009⟩ = true)
    (ha3 : Ultra.pointCheck E T 78 ⟨45639571,35598866,13883558,4878007,0,45639570,35598865,13883557,4878006,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 78 ⟨43884893,34230216,21884893,0,0,43884892,34230215,21884892,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 78 ⟨22000000,78000000,0,0,0,22000000,78000000,0,0,0⟩ = true)
    : tested E T true 78 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 78 (Count.a4 78)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 78 (Count.a4 78)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 78)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 78)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 78)) ha1 (by decide +kernel) (by rfl)) ?_
  simp

theorem numericS079 {E : Endpoint} {T : Ultra.Packed}
    (ha4 : Ultra.pointCheck E T 79 ⟨45362862,35836661,14155481,3727610,917387,45362861,35836660,14155480,3727609,917386⟩ = true)
    (ha5 : Ultra.pointCheck E T 79 ⟨45385350,35854426,14162499,3729458,736568,45385349,35854425,14162498,3729457,736567⟩ = true)
    (ha3 : Ultra.pointCheck E T 79 ⟨45175336,35688516,14096964,5039187,0,45175335,35688515,14096963,5039186,0⟩ = true)
    (ha2 : Ultra.pointCheck E T 79 ⟨43369176,34261649,22369176,0,0,43369175,34261648,22369175,0,0⟩ = true)
    (ha1 : Ultra.pointCheck E T 79 ⟨21000000,79000000,0,0,0,21000000,79000000,0,0,0⟩ = true)
    : tested E T true 79 = true := by
  apply List.all_eq_true.mpr
  refine Ultra.accept (Ultra.numeric_to_check (lift4 79 (Count.a4 79)) ha4 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (lift5 79 (Count.a4 79)) ha5 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a3 79)) ha3 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a2 79)) ha2 (by decide +kernel) (by rfl)) ?_
  refine Ultra.accept (Ultra.numeric_to_check (cut (Count.a1 79)) ha1 (by decide +kernel) (by rfl)) ?_
  simp


end Reservations.Exterior.CertKernel.Mixed
