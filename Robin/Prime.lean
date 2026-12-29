import Mathlib.Tactic.Primality
namespace Robin
set_option maxHeartbeats 2000000 in
theorem base_prime : Nat.Prime 29996208012611 := by
  primality (cert := .witnesses [
    .lucas {root := 6, primeFactors := [2,5,7,23,31,601005971]},
    .lucas {root := 2, primeFactors := [2,5,1867,32191]},
    .lucas {root := 2, primeFactors := [2,3,311]},
    .lucas {root := 6, primeFactors := [2,3,5,29,37]}])
end Robin
