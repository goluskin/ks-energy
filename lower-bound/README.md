# Lower bound on instantaneous KS energy

This directory is reserved for the Lean certification of recurring energy peaks of order $\log P$. No lower-bound proof or certificate is published here yet.

The [lower-bound workflow](../.github/workflows/lower-bound.yml) skips verification until a Lake project is present. It expects a project-local Lean toolchain, a Lake configuration with the proof as a default build target, a pinned manifest, and a Comparator configuration identifying the challenge and solution. Include `formalization.yaml` here for Palomar and use the shared [license](../LICENSE).

Keep generated Lean certificates in modules of at most 10,000 lines. Run `python3 .github/scripts/check_sources.py` from the repository root after staging files to check both projects.
