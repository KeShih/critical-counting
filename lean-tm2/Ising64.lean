import Ising64.Serialize

/-!
# Explicit bit complexity at arbitrary maximum degree

`FPTASBoth.Ising.Explicit.exponent_64` gives a single binary evaluator a
bound of 36 L + C (n / ε)^64 in the bit-cost model. L is the length of
the binary list including framing and unrounded rational data. The
independent finite-alphabet machine theorem is in `DegreeFree`.
-/
