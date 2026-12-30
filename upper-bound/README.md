# Period-independent bounds on time-averaged energy in the Kuramoto–Sivashinsky equation

This project formalizes the three energy bounds in Theorem 1 of the [companion manuscript](manuscript/KS-Lean-companion.pdf) by David Darrow and David Goluskin, dated 27 December 2026. All section and equation references in the proof map and Lean files refer to this manuscript.

The companion is an intermediate draft of [Hexagon 2612.06782](https://hexagonmath.org/2612.06782). It was never submitted as a separate Hexagon revision. Later drafts use a different proof. This copy preserves the mathematics and numbering of the draft used for the formalization, with an updated title-page note and a link to the Lean code.

[PDF](manuscript/KS-Lean-companion.pdf) · [TeX source](manuscript/KS-Lean-companion.tex)

The SHA-256 digest of the linked TeX source is `7ff659a6ecdf66c077eefa72d9cc10832ab525e4272a141898a8649e1512c92c`.

For Palomar, select `upper-bound` as the project path. The project has its own [configuration](comparator.json) and [metadata](formalization.yaml). The [license](../LICENSE) is shared at repository root.

## Reading the statement

[Challenge.lean](Challenge.lean) states the result independently using only Mathlib. [KSParabola.lean](KSParabola.lean) proves it as `KS.theorem_one`. Both start with the real mean-zero solution u of equation (2),

$$
u_t + u u_x + u_{xx} + u_{xxxx} = 0,
\qquad u(t,x+P)=u(t,x), \qquad P\ge 2\pi.
$$

The energy per unit length is $e(t)=P^{-1}\int_0^P u(t,x)^2\,dx$. The three estimates hold with the constants proved in Appendix A of the draft.

| Estimate | Upper bound | Time condition | Lean proof |
| --- | ---: | --- | --- |
| (3) Limsup of the average over [0,T] as T → ∞ | 240,000 | None | `KS.Solution.limsup_energy` |
| (4) Average over [T,T+P] | 27,000,000,000 | T ≥ P | `Ext.window` |
| (5) Energy at T | 250,000,000,000 (1 + log P) | T ≥ P | `Ext.instantaneous` |

Taking the largest of the three constants gives a single $C$ as in Theorem 1. The logarithm is natural. The estimates are independent of the initial data. The tentative computer-assisted refinements mentioned after the theorem are outside this formalization.

### Hypotheses

The paper assumes smooth solutions. `KS.Solution` records the regularity used in the proof. It packages u and its first four spatial derivatives as jointly continuous fields. In Lean the fields `b`, `c`, `d` and `e` denote these derivatives in order. The paper's energy e(t) is `s.energy t`.

For t ≥ 0 the hypotheses specify the spatial derivatives, periodicity of u and its zero mean. Lean derives periodicity of the derivatives as needed. The equation specifies the time derivative for t > 0. The fields are defined on the full plane to use ordinary derivatives and integrals. A solution given for t ≥ 0 can be extended constantly in time to t < 0. The theorem is conditional on the supplied solution and does not prove existence or regularity.

### Height formulation

The proof constructs a periodic primitive from u and fixes its additive function of time by equation (1). No primitive is assumed in `KS.theorem_one`. In the reverse direction, `KS.Height.slope` constructs a mean-zero solution from a periodic height satisfying (1). The resulting height statement is available as `KS.theorem_one_height`. [Check.lean](Check.lean) imports and applies both theorems. Comparator targets only the slope statement.

## Reproducing the checks

Use elan, Git, Lean 4.37.1 and Mathlib v4.37.1. The toolchain and dependency revisions are pinned. From the repository root, run `cd upper-bound` before **all** commands in this guide. For a fresh checkout, run

```sh
lake exe cache get
lake --wfail build KSParabola
lake env lean -DwarningAsError=true Check.lean
```

The archived build log is from a clean project build using local copies of the pinned dependencies via Lake package overrides. No proof module requires increased heartbeat limits. The proof and import test report only `propext`, `Classical.choice` and `Quot.sound`. The separate Challenge is excluded from the default build.

## Proof map for the companion manuscript

Sections 2 and 3 suffice for (3). Sections 4 and 5 give a local comparison and a half-period energy bound. Adding two such bounds proves (4). Section 6 uses the half-period estimate and local comparison to prove (5). The import chain for `InfiniteTime` is independent of `LocalComparison`, `Window` and `Instantaneous`.

| Manuscript | Module | Main steps |
| --- | --- | --- |
| §1, Theorem 1 | [KSParabola](KSParabola.lean) | Combine the three bounds. For the height corollary, `Height.slopePDE` differentiates the time integral in space. |
| §§1–2 | [Equation](KSParabola/Equation.lean) | `Solution.height` constructs the primitive. `Solution.drift` relates its mean descent to the energy integral. |
| §§2–3, Proposition 2 | [Barrier](KSParabola/Barrier.lean) | `Z` and `completions` organize the fourth-order term. `sixth`, `negativeAtThreshold` and `pay` give the sign used by `Film.barrier`. |
| §§2, 4, 6 | [Frame](KSParabola/Frame.lean) | `frame` and `frameTilt` construct the moving frame, including speed zero for a fixed center. |
| §2 | [InfiniteTime](KSParabola/InfiniteTime.lean) | `Solution.records` excludes a low record. An eventual estimate for every positive ε gives the limsup bound. |
| §4, Lemma 3 | [LocalComparison](KSParabola/LocalComparison.lean) | `Film.paths` bounds the gap. `Film.contact` applies the barrier on the rise and fall. |
| §5 | [Window](KSParabola/Window.lean) | `iterateComparison` gives `halfWindow` after spatial averaging. `window` joins two adjacent half-periods. |
| §6 | [Instantaneous](KSParabola/Instantaneous.lean) | `frameAction` gives the identity used twice in `oneHop`. `lossInt`, `shortWindow` and `scaleBound` shorten the averaging window. `endpointExact` bounds terminal energy from a unit average. |

## How the proof relates to the manuscript

### Finite intervals and small gaps

In §§2–3, `Film.r` is the logarithmic derivative $r$ of the gap and `Film.R` integrates $r^2$ over a finite interval. In §3 the factors $r_{xx}-rr_x$ and $r_{xx}+3rr_x$ have midpoint $Z=r_{xx}+rr_x$. In the estimate of the last term of (16), naming that midpoint in `Ext.Z` lets `flux` and `completions` use the same square. The identities for $rZ$ and $r^3 Z$ are written as exact spatial derivatives, so the boundary terms are explicit. The lemma `sixth` bounds the sixth-power term in the proof of (11). Lean specializes Proposition 2 to the sign needed at the threshold $R=1/5$.

The proof measures variation on a large box [−L,L] with endpoints at multiples of P. The flux and squared logarithmic slope at each endpoint are bounded in absolute value by 1/100000. The small numerical slack at the threshold absorbs both endpoint errors. `rationalIntegral` integrates a single arctangent weight for both the initial variation and the first crossing estimate.

To keep the logarithm defined, Lean shifts the minimum gap to δ = exp(−100000). The waiting estimate and the maximum vertex height give x²/12 ≤ (8/5)A(x) + 300300000 for the shifted gap A at the time in question. This forces a point where A = δ to lie inside [−100000,100000], while A(100000) ≥ 1. The change in log A must then be at least 100000. The variation estimate gives at most 1/5 + 50000, a contradiction. This same radius handles the tails of the averaging argument. The cutoff in `Film.safe` is inactive throughout the comparison.

### Descending line and local comparison

In §2 Lean minimizes $h(t,x)+\kappa t$ over a compact time strip and one period. A record below the initial floor would give a point of contact with a descending line while the height stays above it at all earlier times. This supplies the gap bound needed by `Solution.records`. In the manuscript the line is fixed below the initial profile and the same comparison excludes a first contact.

The speed is $\kappa=120000$. In (14) the splitting scale is $\lambda=\kappa/2=60000$, so doubling the split cancels the small-gap contribution against $-\kappa B$. The lemma `splitCost` performs the estimate pointwise before integration. The factor of two in (6) then gives the bound $2\kappa=240000$ in (3).

For the remaining bounds the version of Lemma 3 formalized here applies to moving frames arising from classical solutions. It uses the height and slope equations on the nonnegative half-line and periodicity after adding back the tilt. The code proves these conditions when it constructs a frame. It does not assert the more general standalone strip lemma for arbitrary data given only on a two-unit strip.

Section 4.2 and Figure 2 compare two heights at $t_*=-3/2$. The ascent in (23) supplies an admissible height. The descent in (25) ends at zero at the contact point, so its starting height must exceed every admissible one.

Lean proves the same bound by joining the two phases. Assume $H>K=6\times10^9$ and replace $H$ by $K$ in the ascent. After translating the strip to $[0,2]$, the ascent reaches 155,700,000 at time $1/2$. The exponential descent starts at that height and still ends at or above zero, which suffices for a contradiction. One continuous `Film.path` lets `Film.chooseMin` shift the whole path by a single constant to make the minimum gap $\delta$. The strict bound at the switch starts the second phase. No derivative at the corner is needed.

### Window and instantaneous estimates

Both estimates start from the bound on the average over [T−P/2,T] for T ≥ P. The proof iterates backward to find one low local average, then travels forward to reach every point of the period by time T−P/2. In `halfWindow`, the argument of `iterateComparison` counts steps after the first one. Setting that argument to floor(P−2) therefore gives floor(P)−1 comparisons, as in Section 5. This leaves at least P/6 time for travel. Lean uses representatives in [0,P] and bounds the speed by 6. The paper uses the nearest representative. Both estimates suffice for the same constant.

For (4), take the two half-periods ending at T+P/2 and T+P. For (5), keep the endpoint T fixed and shorten the backward interval from P/2 to 1. Every earlier endpoint is at least P/2 ≥ π, so the comparison has the two units of history it requires even at T = P.

In §6.3, `Ext.frameAction` fixes the destination $x$ and arrival time $T+d$. Starting $\sigma$ earlier increases the travel time to $d+\sigma$. In the frame moving at $p=(x-y)/d$, the change in action is the frame height plus $z^2/(2(d+\sigma))$. Lean writes $\tau$ for this single step. The identity holds before taking any minimum. In `oneHop`, lag zero gives the supporting parabola at a minimizer $y$. At positive lag, a point with height at most the local average supplies the earlier competitor $y-p\sigma+z$.

To see how the three terms of §6.2 combine, read `shortWindow`. Starting with the competitor $x$ at time $T$ drops the nonpositive terminal term. Iterating `oneHop` controls the change in regularized height. The estimate `lossInt` bounds the earlier deficit with coefficient $(d_0+\tau)/2$ before the factor of two in (6). This gives exactly the coefficient of $\tau I'(\tau)$ in (29) without a measurable choice of minimizers. The proof integrates over scales and retains the exact endpoint factor until bounding it by 13/10.

## Independent verification

The only `sorry` is the intended target in [Challenge.lean](Challenge.lean). The proof modules contain no placeholders. The Challenge and the implementation each declare `KS.Solution`, `KS.Solution.energy` and `KS.theorem_one`. Build them separately. Neither imports the other.

To run the full sandboxed check, use a fresh checkout with no existing `.lake` directory. On Linux, run as an ordinary user with bubblewrap and user namespaces available.

```sh
lake comparator
```

### Verification on GitHub

[GitHub Actions run 52449429734](https://github.com/goluskin/ks-energy/actions/runs/52449429734) passed both jobs on [commit 0369c23](https://github.com/goluskin/ks-energy/commit/0369c2357569dec8d342dab24e9c14c167418e4c). Starting from a clean checkout, Comparator matched the statement of `KS.theorem_one` to the independent challenge, checked its axioms and verified the proof with the Lean kernel inside the sandbox. The [JSON report](verification/comparator-github.json) records the verdict `accepted` with `sandboxed` set to `true`.

### Earlier local checks

* The [proof build](verification/build.log) and [import test](verification/import.log) passed with warnings treated as errors. The [independent statement](verification/challenge.log) built with the expected placeholder warning.
* Comparator matched the statements and accepted the axiom list on the exports. Its sandbox could not launch the kernel. The [export comparison](verification/comparator-export.json) records overall failure. A [fresh sandbox run](verification/comparator-clean.json) stopped earlier while setting up dependency resolution.
* [Direct kernel checks](verification/kernel-replay.txt) on the same exports passed. Lean's kernel accepted the proof, and con-ron in verified comparison mode confirmed that the proof justifies the Challenge. After the comment corrections, a clean rebuild reproduced both verified exports byte for byte. These direct checks ran outside Comparator's sandbox.

To reproduce the direct checks after the ordinary project build, use Bash in `upper-bound/`. The exports require about 450 MiB of additional disk space. They are omitted from the archive.

```bash
lake build Challenge
targets=(Quot Quot.mk Quot.lift Quot.ind KS.theorem_one propext Classical.choice Quot.sound Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
lake env leanexport Challenge -- "${targets[@]}" > challenge.ndjson
lake env leanexport KSParabola -- "${targets[@]}" > solution.ndjson
lake env leanchecker --silent --from-export solution.ndjson
lake env con-ron --verified --compare challenge.ndjson solution.ndjson
lake comparator --challenge-from-export="$PWD/challenge.ndjson" --solution-from-export="$PWD/solution.ndjson" --json
```

## Attribution and scope of review

David Darrow and David Goluskin are the authors of the mathematical source. David Goluskin directed the formalization. OpenAI agents generated and revised the Lean code, reviewed the correspondence with the manuscript and performed the local checks. The informal argument also involved AI-assisted research and revision, including feedback from Claude. The earlier private height-based formalization was part of this same project. This release presents the slope theorem directly. It makes no separate claim of mathematical priority or independent human verification of the Lean source.

See [the project metadata](formalization.yaml) for provenance and limitations. The repository is distributed under [Apache-2.0](../LICENSE). This designation applies to the repository contents and does not set the terms for the cited paper or external dependencies.
