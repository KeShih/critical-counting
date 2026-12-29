# Why the exponent is 64

The [binary evaluator](Ising64/Serialize.lean) takes a list of bits and returns a list of bits. Its input comprises the vertex count, a positive rational tolerance and the edge records of a simple graph. Each record contains two endpoints and a positive rational weight. The maximum degree bound $\Delta$ occurs only in the correctness theorem.

Write $L$ for the length of the entire input, including delimiters, and $x=\frac n\varepsilon$. The bound proved by `exponent_64` is

$$
T \le 36L + Cx^{64}.
$$

The same $C$ works for all $n\ge1$, all $0<\varepsilon\le1$ and every admissible $\Delta$. The output is a canonical rational code and the decoded number has relative error at most $\varepsilon$.

## Cost model

The program uses the [cost monad](CriticalCounting/Ising/Cost/TimeM.lean). A computation carries its value and a natural number of charged operations. Sequential composition adds the charges. The cost is defined by the program's primitives. It does not measure evaluation inside Lean.

* [Reading](Ising64/Tape.lean) processes the binary fields sequentially. A digit has a continuation bit, and each integer ends with a stop bit. A rational carries a sign, an absolute numerator and a denominator. The parser drops the same number of low digits from each weight numerator and denominator before converting the short strings to numbers. The tolerance enters through its two field lengths.
* [Arithmetic](Ising64/Memory.lean) uses binary lengths. The rational operations are charged quadratically in their operand lengths. Integer products can use the rectangular schoolbook bound. The proof bounds the sizes of the actual intermediate values, including subset sums, normalizations and the final product.
* [Tables](Ising64/Memory.lean) materialize immutable arrays. A product of finite index types is flattened to an integer. A lookup returns a reference. Building a table charges for every cell and its body. List and finite-set scans have separate length-dependent charges.
* [Addresses](Ising64/Evaluate.lean) incur a further factor of $(1+\ell(H))^2$ on the array computation, where $\ell$ is binary length. The capacity $H$ includes the charged work, key range, recursion depth, candidate and tree bounds, and the size parameter. This surcharge covers arithmetic on indices in the cost model. The output writer charges the length of the rational code.

The [finite-alphabet TM2 result](DegreeFree/Ising/Uniform.lean) independently supplies one uniform machine and a time polynomial. Its proof does not specify the degree of that polynomial.

## Counting the powers

Write $q=8\cdot2^{\ell(\mathrm{den}(\varepsilon))-\ell(\mathrm{num}(\varepsilon))}$. Let $s=\ell((n+3)(q+1))$ and $X=2^s$. [Precision bounds](Ising64/Tolerance.lean) give $4\le q\varepsilon\le16$ and $X\le34(n+3)/\varepsilon$. Thus $X\le136x$. For each edge, [rounding](Ising64/Prefix.lean) projects one onto an interval containing the original weight. The result lies between the original weight and one, so both critical endpoints remain admissible.

An entry $j$ in the table means an upper bound of the form $(s+1)^k X^j$, with a fixed $k$. The batch width is $M=2^{84}X^{14}s^2$. The proof uses a scan depth bounded by $82X^2$ and a table with at most $2X^4$ keys. The bounds differ at intermediate steps from the counting argument in the [paper](../paper/ising.pdf).

| Operation | Power | Reason |
| --- | ---: | --- |
| [History count](Ising64/Counts.lean) | 8 | Cache the sum over rotations for each arrival. Use at most $82X^2$ layers of $2X^4$ cells with counters of length $O(X^2(s+1))$. |
| [One Gram entry](Ising64/KernelWork.lean) | 12 | Two scans over lists of length at most $X^2$ surround the count. |
| [One compression](Ising64/MergeWork.lean) | 40 | Compute the Gram table for at most $2M$ candidates. Maintain scores by adding a column at each greedy choice. This gives $12+2\cdot14$. |
| [One merge](Ising64/Budget.lean) | 55 | A balanced tree has at most $64XM$ nodes. Each charges at most the compression bound. |
| [One insertion](Ising64/StageWork.lean) | 61 | Fill the table over all layers and keys. Each entry uses $80s$ rounds, contributing $55+2+4$. |
| [Complete computation](Ising64/TotalWork.lean) | 63 | Insert at most $X^2$ edges. The remaining arithmetic and the address surcharge fit the same bound. |

The key denominator invariant is [restoration after each batch](Ising64/MergeGrid.lean). Each normalized subproblem finishes by multiplying by its original mass. This keeps its successors on a common rational grid. The [error calculation](Ising64/BatchNorm.lean) also weights each compression error by that mass, so errors add over a tree level even for empty batches.

Finally [the growth bound](Ising64/Work.lean) uses the exponential series to show $(s+1)^k\le C_k 2^s$ for $s\ge1$. One extra factor of $X$ absorbs every polynomial in $s$ in the bound for the complete computation. This gives $63+1=64$. The [binary scan](Ising64/RunBits.lean) accounts for the separate term $36L$.
