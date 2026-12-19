import ECE404.Complement

namespace ECE404.Complement
/-- The 18 edge representatives in the course example. -/
def seeds38 : List Edge :=
  ([1,6,7,8,9,11,13,15,17,18,19,21,27,33] : List Nat).map (fun j => (0, j)) ++
  ([9,11,15,19] : List Nat).map (fun j => (1, j))

/-- Shift each edge by every even offset, modulo 38. -/
def edges38 : List Edge :=
  (List.range 19).flatMap fun k =>
    seeds38.map fun e => ((e.1 + 2*k) % 38, (e.2 + 2*k) % 38)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sign_complement38 (x : Bits) :
    sign edges38 (fun v => !(x v)) =
    (if ((List.range 38).countP x) % 2 = 1 then -1 else 1) * sign edges38 x := by
  apply sign_complement _ _ _ List.nodup_range
  · have h : edges38.all (fun e => e.1 < 38 && e.2 < 38) = true := by decide +kernel
    simpa [List.mem_range] using List.all_eq_true.mp h
  · decide +kernel
  · have h : (List.range 38).all (fun v => degree edges38 v % 2 == 1) = true := by
      decide +kernel
    simpa using List.all_eq_true.mp h

end ECE404.Complement
