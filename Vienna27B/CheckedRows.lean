module

public import Vienna27B.RationalCertificate

public section

namespace Vienna27B.RationalCertificate

set_option maxHeartbeats 0

private theorem row2 : checkRow 2 = true := by decide +kernel
private theorem row3 : checkRow 3 = true := by decide +kernel
private theorem row4 : checkRow 4 = true := by decide +kernel
private theorem row5 : checkRow 5 = true := by decide +kernel
private theorem row6 : checkRow 6 = true := by decide +kernel
private theorem row7 : checkRow 7 = true := by decide +kernel
private theorem row8 : checkRow 8 = true := by decide +kernel
private theorem row9 : checkRow 9 = true := by decide +kernel
private theorem row10 : checkRow 10 = true := by decide +kernel
private theorem row11 : checkRow 11 = true := by decide +kernel
private theorem row12 : checkRow 12 = true := by decide +kernel
private theorem row13 : checkRow 13 = true := by decide +kernel
private theorem row14 : checkRow 14 = true := by decide +kernel
private theorem row15 : checkRow 15 = true := by decide +kernel
private theorem row16 : checkRow 16 = true := by decide +kernel
private theorem row17 : checkRow 17 = true := by decide +kernel
private theorem row18 : checkRow 18 = true := by decide +kernel
private theorem row19 : checkRow 19 = true := by decide +kernel
private theorem row20 : checkRow 20 = true := by decide +kernel
private theorem row21 : checkRow 21 = true := by decide +kernel
private theorem row22 : checkRow 22 = true := by decide +kernel
private theorem row23 : checkRow 23 = true := by decide +kernel
private theorem row24 : checkRow 24 = true := by decide +kernel
private theorem row25 : checkRow 25 = true := by decide +kernel
private theorem row26 : checkRow 26 = true := by decide +kernel
private theorem row27 : checkRow 27 = true := by decide +kernel
private theorem row28 : checkRow 28 = true := by decide +kernel
private theorem row29 : checkRow 29 = true := by decide +kernel
private theorem row30 : checkRow 30 = true := by decide +kernel
private theorem row31 : checkRow 31 = true := by decide +kernel
private theorem row32 : checkRow 32 = true := by decide +kernel
private theorem row33 : checkRow 33 = true := by decide +kernel
private theorem row34 : checkRow 34 = true := by decide +kernel
private theorem row35 : checkRow 35 = true := by decide +kernel
private theorem row36 : checkRow 36 = true := by decide +kernel
private theorem row37 : checkRow 37 = true := by decide +kernel
private theorem row38 : checkRow 38 = true := by decide +kernel
private theorem row39 : checkRow 39 = true := by decide +kernel
private theorem row40 : checkRow 40 = true := by decide +kernel
private theorem row41 : checkRow 41 = true := by decide +kernel
private theorem row42 : checkRow 42 = true := by decide +kernel
private theorem row43 : checkRow 43 = true := by decide +kernel
private theorem row44 : checkRow 44 = true := by decide +kernel
private theorem row45 : checkRow 45 = true := by decide +kernel
private theorem row46 : checkRow 46 = true := by decide +kernel
private theorem row47 : checkRow 47 = true := by decide +kernel
private theorem row48 : checkRow 48 = true := by decide +kernel
private theorem row49 : checkRow 49 = true := by decide +kernel
private theorem row50 : checkRow 50 = true := by decide +kernel
private theorem row51 : checkRow 51 = true := by decide +kernel
private theorem row52 : checkRow 52 = true := by decide +kernel
private theorem row53 : checkRow 53 = true := by decide +kernel
private theorem row54 : checkRow 54 = true := by decide +kernel
private theorem row55 : checkRow 55 = true := by decide +kernel
private theorem row56 : checkRow 56 = true := by decide +kernel
private theorem row57 : checkRow 57 = true := by decide +kernel
private theorem row58 : checkRow 58 = true := by decide +kernel
private theorem row59 : checkRow 59 = true := by decide +kernel
private theorem row60 : checkRow 60 = true := by decide +kernel
private theorem row61 : checkRow 61 = true := by decide +kernel
private theorem row62 : checkRow 62 = true := by decide +kernel
private theorem row63 : checkRow 63 = true := by decide +kernel
private theorem row64 : checkRow 64 = true := by decide +kernel
private theorem row65 : checkRow 65 = true := by decide +kernel
private theorem row66 : checkRow 66 = true := by decide +kernel
private theorem row67 : checkRow 67 = true := by decide +kernel
private theorem row68 : checkRow 68 = true := by decide +kernel
private theorem row69 : checkRow 69 = true := by decide +kernel
private theorem row70 : checkRow 70 = true := by decide +kernel
private theorem row71 : checkRow 71 = true := by decide +kernel
private theorem row72 : checkRow 72 = true := by decide +kernel
private theorem row73 : checkRow 73 = true := by decide +kernel
private theorem row74 : checkRow 74 = true := by decide +kernel
private theorem row75 : checkRow 75 = true := by decide +kernel
private theorem row76 : checkRow 76 = true := by decide +kernel
private theorem row77 : checkRow 77 = true := by decide +kernel
private theorem row78 : checkRow 78 = true := by decide +kernel
private theorem row79 : checkRow 79 = true := by decide +kernel
private theorem row80 : checkRow 80 = true := by decide +kernel
private theorem row81 : checkRow 81 = true := by decide +kernel
private theorem row82 : checkRow 82 = true := by decide +kernel
private theorem row83 : checkRow 83 = true := by decide +kernel
private theorem row84 : checkRow 84 = true := by decide +kernel
private theorem row85 : checkRow 85 = true := by decide +kernel
private theorem row86 : checkRow 86 = true := by decide +kernel
private theorem row87 : checkRow 87 = true := by decide +kernel
private theorem row88 : checkRow 88 = true := by decide +kernel
private theorem row89 : checkRow 89 = true := by decide +kernel
private theorem row90 : checkRow 90 = true := by decide +kernel
private theorem row91 : checkRow 91 = true := by decide +kernel
private theorem row92 : checkRow 92 = true := by decide +kernel
private theorem row93 : checkRow 93 = true := by decide +kernel
private theorem row94 : checkRow 94 = true := by decide +kernel
private theorem row95 : checkRow 95 = true := by decide +kernel

private theorem extend {k : Nat} (hk : checkRow k = true)
    (prev : ∀ d, 2 ≤ d → d < k → checkRow d = true) :
    ∀ d, 2 ≤ d → d < k + 1 → checkRow d = true := by
  intro d hd h
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
  · exact prev d hd h
  · exact hk

theorem allRows : ∀ d, 2 ≤ d → d < 96 → checkRow d = true := by
  refine extend row95 ?_
  refine extend row94 ?_
  refine extend row93 ?_
  refine extend row92 ?_
  refine extend row91 ?_
  refine extend row90 ?_
  refine extend row89 ?_
  refine extend row88 ?_
  refine extend row87 ?_
  refine extend row86 ?_
  refine extend row85 ?_
  refine extend row84 ?_
  refine extend row83 ?_
  refine extend row82 ?_
  refine extend row81 ?_
  refine extend row80 ?_
  refine extend row79 ?_
  refine extend row78 ?_
  refine extend row77 ?_
  refine extend row76 ?_
  refine extend row75 ?_
  refine extend row74 ?_
  refine extend row73 ?_
  refine extend row72 ?_
  refine extend row71 ?_
  refine extend row70 ?_
  refine extend row69 ?_
  refine extend row68 ?_
  refine extend row67 ?_
  refine extend row66 ?_
  refine extend row65 ?_
  refine extend row64 ?_
  refine extend row63 ?_
  refine extend row62 ?_
  refine extend row61 ?_
  refine extend row60 ?_
  refine extend row59 ?_
  refine extend row58 ?_
  refine extend row57 ?_
  refine extend row56 ?_
  refine extend row55 ?_
  refine extend row54 ?_
  refine extend row53 ?_
  refine extend row52 ?_
  refine extend row51 ?_
  refine extend row50 ?_
  refine extend row49 ?_
  refine extend row48 ?_
  refine extend row47 ?_
  refine extend row46 ?_
  refine extend row45 ?_
  refine extend row44 ?_
  refine extend row43 ?_
  refine extend row42 ?_
  refine extend row41 ?_
  refine extend row40 ?_
  refine extend row39 ?_
  refine extend row38 ?_
  refine extend row37 ?_
  refine extend row36 ?_
  refine extend row35 ?_
  refine extend row34 ?_
  refine extend row33 ?_
  refine extend row32 ?_
  refine extend row31 ?_
  refine extend row30 ?_
  refine extend row29 ?_
  refine extend row28 ?_
  refine extend row27 ?_
  refine extend row26 ?_
  refine extend row25 ?_
  refine extend row24 ?_
  refine extend row23 ?_
  refine extend row22 ?_
  refine extend row21 ?_
  refine extend row20 ?_
  refine extend row19 ?_
  refine extend row18 ?_
  refine extend row17 ?_
  refine extend row16 ?_
  refine extend row15 ?_
  refine extend row14 ?_
  refine extend row13 ?_
  refine extend row12 ?_
  refine extend row11 ?_
  refine extend row10 ?_
  refine extend row9 ?_
  refine extend row8 ?_
  refine extend row7 ?_
  refine extend row6 ?_
  refine extend row5 ?_
  refine extend row4 ?_
  refine extend row3 ?_
  refine extend row2 ?_
  intro d hd h
  exact False.elim (Nat.not_lt_of_le hd h)

theorem checked {d m : Nat} (hd : 2 ≤ d) (hu : d < 96) (hm : 1 ≤ m)
    (hlt : m < d) : bound d m = true := by
  have h := allRows d hd hu
  unfold checkRow at h
  apply List.all_eq_true.mp h
  refine List.mem_range'.mpr ⟨m-1, by omega, ?_⟩
  omega

end Vienna27B.RationalCertificate
