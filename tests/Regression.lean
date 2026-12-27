import P73

/- Execution tests only. The general correctness proofs use no computed-output oracle. -/

-- n = 13, t = 2, s = 6
#guard P73.run (t:=2) (by decide) 6 (true :: List.replicate 64 false) == (List.replicate 14 0, none, 0)
#guard P73.run (t:=2) (by decide) 6 [false, false, false] ==
  ([0, 0, 0, 0, 0, 39, 273, 663, 819, 598, 273, 78, 13, 1], some 5, 39)
#guard P73.run (t:=2) (by decide) 6 [false, false, true] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 65, 52, 13, 1], some 9, 13)
#guard P73.run (t:=2) (by decide) 6 [false, false, true, false] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], some 13, 1)
#guard P73.run (t:=2) (by decide) 6 [false, false, true, true] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], none, 0)

-- n = 10, t = 3, s = 3
#guard P73.run (t:=3) (by decide) 3 (true :: List.replicate 64 false) == (List.replicate 11 0, none, 0)
#guard P73.run (t:=3) (by decide) 3 [false, false, false] ==
  ([0, 0, 0, 20, 110, 202, 200, 120, 45, 10, 1], some 3, 20)
#guard P73.run (t:=3) (by decide) 3 [false, false, true] ==
  ([0, 0, 0, 0, 0, 2, 70, 90, 45, 10, 1], some 5, 2)
#guard P73.run (t:=3) (by decide) 3 [false, false, true, false] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 15, 10, 1], some 8, 15)
#guard P73.run (t:=3) (by decide) 3 [false, false, true, true] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], some 10, 1)
#guard P73.run (t:=3) (by decide) 3 [false, false, true, false, false] ==
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], none, 0)

-- n = 3, t = 2, s = 1
#guard P73.run (t:=2) (by decide) 1 (true :: List.replicate 64 false) == (List.replicate 4 0, none, 0)
#guard P73.run (t:=2) (by decide) 1 [false, false, false] ==
  ([0, 3, 3, 1], some 1, 3)
#guard P73.run (t:=2) (by decide) 1 [false, false, true] ==
  ([0, 0, 3, 1], some 2, 3)
#guard P73.run (t:=2) (by decide) 1 [false, false, true, false] ==
  ([0, 0, 0, 1], some 3, 1)
#guard P73.run (t:=2) (by decide) 1 [false, false, true, true] ==
  ([0, 0, 0, 0], none, 0)
