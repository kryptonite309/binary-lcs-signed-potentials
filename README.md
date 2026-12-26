# A signed-potential upper bound for the binary Chvátal–Sankoff constant

Jiarui Xu · 26 December 2026 · Preprint

For two independent, uniformly random binary words of equal length, let $\gamma_2$ denote the limiting expected length of a longest common subsequence divided by the length of either word. A width-eight certificate gives

$$
\gamma_2 < \frac{81674708517119}{10^{14}} = 0.81674708517119.
$$

[Read the paper](paper.pdf) · [LaTeX source](paper/main.tex) · [Formal statement](records/lean/R8/R8Final.lean) · [Rectangle corollary](formal/R8Rect.lean)

Theorem 1 states the simpler bound $3267/4000$. Section 4 refines the two scalar parameters of the same table. The refinement also bounds the expectation for any two lengths with positive sum, after multiplying the coefficient by half that sum. Neither calculation identifies the exact constant. The unequal-length argument in Section 5 is separate.

## Reproducing the result

Get the source tree at tag **v1.0** and the separate release asset **c81675.i32**. Put the asset inside **evidence/**. Its 1,062,312,928 bytes encode four signed little-endian 32-bit integers for each of 66,394,558 states. The source ZIP alone omits this file.

    f7dcdd058d05567103877775874323b407bc53628e79f2d6c57f0f44681a2dd0  c81675.i32

From the repository root in a fresh working copy on x86-64 Linux, run the following checks. The first uses Python 3.11 or newer. The second needs Bash and a C++20 compiler with OpenMP and the GMP development headers and library. Tested with Python 3.12 and GCC 13.

    python3 -IB verify.py
    bash reproduce.sh integer

The first command validates file digests, the two support lines, both directed power comparisons and the recorded row partition. The integer run regenerates the ordered keys, checks the first certificate, exercises the width-five controls and reconstructs the refined certificate from the two supporting rows. Its final step checks all 531,221,232 local inequalities on the swap orbits with integer arithmetic. No GPU or numerical optimizer is needed.

### Lean 4

Use [Lean 4.36.0](formal/lean-toolchain) with the [locked Mathlib dependencies](formal/lake-manifest.json), a C toolchain and NumPy (tested with 2.2.6). With a standard elan installation and the dependencies available, prepare the package cache once and run the requested profiles from the repository root.

    (cd formal && lake exe cache get)
    bash reproduce.sh r8
    bash reproduce.sh j8
    bash reproduce.sh controls

R8 proves the refined result. J8 proves Theorem 1 with the original parameters. The controls use a smaller width-five table. Each profile writes generated files to a new scratch directory. Run profiles separately to limit memory use. Set JOBS to adjust parallelism and TMPDIR to choose a filesystem with space for several gigabytes of generated code and compiled modules.

Both main Lean theorems start from the finite word model. Each uses 65 native decisions (the seed and 64 disjoint row intervals). These require the compiler and runtime in addition to the kernel. Replaying the declarations in the kernel retains those native axioms. The separate C++ implementation checks the table without relying on Lean. The Python closure test checks the original parameters only. Existing records in **records/** document internal runs. No independent third-party replication is claimed.

## Sources and scope

The source files **Draws.lean**, **Subsequence.lean** and **Saturation.lean** are unchanged from Jiarui Xu, [The quadratic deficit for longest common subsequences of unequal random words](https://doi.org/10.5281/zenodo.25617200), supplementary archive, 25 December 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They also occur in the [31b block-bounds archive](https://github.com/kryptonite309/lcs-block-bounds/releases/tag/v1.0). The unequal-length asymptotic and the 31b numerical bounds are not needed for the present numerical certificate.

## Contributions and assistance

**Author contributions.** The author set the research priorities and directed the project.

**AI assistance.** OpenAI Codex assisted with proof exploration, formal and computational verification, literature review, and manuscript preparation.
