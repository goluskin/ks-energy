# Energy bounds for the Kuramoto–Sivashinsky equation

For a mean-zero solution of the one-dimensional periodic KS equation, write
$P$ for the spatial period and $e(t)=P^{-1}\int_0^P u(t,x)^2\,dx$ for the energy per unit length.

The long-time average of $e$ has a bound independent of $P$. After a transient of length $P$, the instantaneous upper bound grows like $\log P$. The complementary lower-bound problem is to realize recurring peaks of this order on time-periodic solutions for every sufficiently large $P$.

| Project | Status | Palomar project path |
| --- | --- | --- |
| [Upper bound](upper-bound/) | Lean proof of all three estimates in Theorem 1 of the [companion manuscript](upper-bound/manuscript/KS-Lean-companion.pdf) | `upper-bound` |
| [Lower bound](lower-bound/) | Reserved for the separate certification of sharpness. No proof is included yet. | `lower-bound` when ready |

## Checking the proofs

Run Lake from the relevant project directory. For the upper bound, start with
`cd upper-bound` and follow the [build and Comparator instructions](upper-bound/README.md#reproducing-the-checks).
The [standalone upper-bound snapshot](https://github.com/goluskin/ks-energy/tree/42c3f64eae9fed4ca9933eea8b17f1d9dd1f984b) preserves the previous root layout.

Each project has a separate verification workflow. Changes confined to one project do not trigger a build of the other. A lightweight [source check](.github/scripts/check_sources.py) runs across both directories. Run it locally from the repository root with `python3 .github/scripts/check_sources.py`. It checks tracked Lean files for module headers, symlinks and size limits. It does not run Lean or replace Palomar verification.

For [Palomar submissions](https://palomar-registry.org/how-to-submit), select a fixed commit and the project path above. Each project supplies its own Lake configuration, toolchain, Comparator configuration and metadata when submitted. Both use the [repository license](LICENSE).
