module
public import Qutrit.Batch

public section
namespace Qutrit
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

private theorem mkRow {j : ℕ} (h : checkMatRow j j = true) : checkRow j j = true :=
  (checkMatRow_eq j j).symm.trans h

theorem rowCheck1 : checkRow 1 1 = true := mkRow (by decide)
theorem rowCheck2 : checkRow 2 2 = true := mkRow (by decide)
theorem rowCheck3 : checkRow 3 3 = true := mkRow (by decide)
theorem rowCheck4 : checkRow 4 4 = true := mkRow (by decide)
theorem rowCheck5 : checkRow 5 5 = true := mkRow (by decide)
theorem rowCheck6 : checkRow 6 6 = true := mkRow (by decide)
theorem rowCheck7 : checkRow 7 7 = true := mkRow (by decide)
theorem rowCheck8 : checkRow 8 8 = true := mkRow (by decide)
theorem rowCheck9 : checkRow 9 9 = true := mkRow (by decide)
theorem rowCheck10 : checkRow 10 10 = true := mkRow (by decide)
theorem rowCheck11 : checkRow 11 11 = true := mkRow (by decide)
theorem rowCheck12 : checkRow 12 12 = true := mkRow (by decide)
theorem rowCheck13 : checkRow 13 13 = true := mkRow (by decide)
theorem rowCheck14 : checkRow 14 14 = true := mkRow (by decide)
theorem rowCheck15 : checkRow 15 15 = true := mkRow (by decide)
theorem rowCheck16 : checkRow 16 16 = true := mkRow (by decide)
theorem rowCheck17 : checkRow 17 17 = true := mkRow (by decide)
theorem rowCheck18 : checkRow 18 18 = true := mkRow (by decide)
theorem rowCheck19 : checkRow 19 19 = true := mkRow (by decide)
theorem rowCheck20 : checkRow 20 20 = true := mkRow (by decide)
theorem rowCheck21 : checkRow 21 21 = true := mkRow (by decide)
theorem rowCheck22 : checkRow 22 22 = true := mkRow (by decide)
theorem rowCheck23 : checkRow 23 23 = true := mkRow (by decide)
theorem rowCheck24 : checkRow 24 24 = true := mkRow (by decide)
theorem rowCheck25 : checkRow 25 25 = true := mkRow (by decide)
theorem rowCheck26 : checkRow 26 26 = true := mkRow (by decide)
theorem rowCheck27 : checkRow 27 27 = true := mkRow (by decide)
theorem rowCheck28 : checkRow 28 28 = true := mkRow (by decide)
theorem rowCheck29 : checkRow 29 29 = true := mkRow (by decide)
theorem rowCheck30 : checkRow 30 30 = true := mkRow (by decide)
theorem rowCheck31 : checkRow 31 31 = true := mkRow (by decide)
theorem rowCheck32 : checkRow 32 32 = true := mkRow (by decide)
theorem rowCheck33 : checkRow 33 33 = true := mkRow (by decide)
theorem rowCheck34 : checkRow 34 34 = true := mkRow (by decide)
theorem rowCheck35 : checkRow 35 35 = true := mkRow (by decide)
theorem rowCheck36 : checkRow 36 36 = true := mkRow (by decide)
theorem rowCheck37 : checkRow 37 37 = true := mkRow (by decide)
theorem rowCheck38 : checkRow 38 38 = true := mkRow (by decide)
theorem rowCheck39 : checkRow 39 39 = true := mkRow (by decide)
theorem rowCheck40 : checkRow 40 40 = true := mkRow (by decide)
theorem rowCheck41 : checkRow 41 41 = true := mkRow (by decide)
theorem rowCheck42 : checkRow 42 42 = true := mkRow (by decide)
theorem rowCheck43 : checkRow 43 43 = true := mkRow (by decide)
theorem rowCheck44 : checkRow 44 44 = true := mkRow (by decide)
theorem rowCheck45 : checkRow 45 45 = true := mkRow (by decide)
theorem rowCheck46 : checkRow 46 46 = true := mkRow (by decide)
theorem rowCheck47 : checkRow 47 47 = true := mkRow (by decide)
theorem rowCheck48 : checkRow 48 48 = true := mkRow (by decide)
theorem rowCheck49 : checkRow 49 49 = true := mkRow (by decide)
theorem rowCheck50 : checkRow 50 50 = true := mkRow (by decide)
theorem rowCheck51 : checkRow 51 51 = true := mkRow (by decide)
theorem rowCheck52 : checkRow 52 52 = true := mkRow (by decide)
theorem rowCheck53 : checkRow 53 53 = true := mkRow (by decide)
theorem rowCheck54 : checkRow 54 54 = true := mkRow (by decide)
theorem rowCheck55 : checkRow 55 55 = true := mkRow (by decide)
theorem rowCheck56 : checkRow 56 56 = true := mkRow (by decide)
theorem rowCheck57 : checkRow 57 57 = true := mkRow (by decide)
theorem rowCheck58 : checkRow 58 58 = true := mkRow (by decide)
theorem rowCheck59 : checkRow 59 59 = true := mkRow (by decide)
theorem rowCheck60 : checkRow 60 60 = true := mkRow (by decide)
theorem rowCheck61 : checkRow 61 61 = true := mkRow (by decide)
theorem rowCheck62 : checkRow 62 62 = true := mkRow (by decide)
theorem rowCheck63 : checkRow 63 63 = true := mkRow (by decide)
theorem rowCheck64 : checkRow 64 64 = true := mkRow (by decide)

theorem allRows (j : ℕ) (hj : 0 < j) (hu : j ≤ 64) : checkRow j j = true := by
  interval_cases j
  · exact rowCheck1
  · exact rowCheck2
  · exact rowCheck3
  · exact rowCheck4
  · exact rowCheck5
  · exact rowCheck6
  · exact rowCheck7
  · exact rowCheck8
  · exact rowCheck9
  · exact rowCheck10
  · exact rowCheck11
  · exact rowCheck12
  · exact rowCheck13
  · exact rowCheck14
  · exact rowCheck15
  · exact rowCheck16
  · exact rowCheck17
  · exact rowCheck18
  · exact rowCheck19
  · exact rowCheck20
  · exact rowCheck21
  · exact rowCheck22
  · exact rowCheck23
  · exact rowCheck24
  · exact rowCheck25
  · exact rowCheck26
  · exact rowCheck27
  · exact rowCheck28
  · exact rowCheck29
  · exact rowCheck30
  · exact rowCheck31
  · exact rowCheck32
  · exact rowCheck33
  · exact rowCheck34
  · exact rowCheck35
  · exact rowCheck36
  · exact rowCheck37
  · exact rowCheck38
  · exact rowCheck39
  · exact rowCheck40
  · exact rowCheck41
  · exact rowCheck42
  · exact rowCheck43
  · exact rowCheck44
  · exact rowCheck45
  · exact rowCheck46
  · exact rowCheck47
  · exact rowCheck48
  · exact rowCheck49
  · exact rowCheck50
  · exact rowCheck51
  · exact rowCheck52
  · exact rowCheck53
  · exact rowCheck54
  · exact rowCheck55
  · exact rowCheck56
  · exact rowCheck57
  · exact rowCheck58
  · exact rowCheck59
  · exact rowCheck60
  · exact rowCheck61
  · exact rowCheck62
  · exact rowCheck63
  · exact rowCheck64

end Qutrit
