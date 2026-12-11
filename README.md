# PC-5395 · Five nonentropic extreme rays

Rays 333, 419, 612, 874, and 1313 in the registered five-variable Shannon-cone task have no finite-law entropy realization in their relative interiors. The result covers real as well as rational probabilities. The proof concerns the five registered rays. The classification of higher-dimensional faces and almost-entropic realizability are separate questions. [Physics Commons problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5395)

## Reproduce the arithmetic and Lean checks

```sh
python3 -I submission/verify.py
```

The script uses the Python 3.10+ standard library. It checks the five rank-30 zero-slack systems, the rational certificates for rays 333, 419, 612 and 874, and the entropy identities used in the proof for ray 1313. [Proof](submission/Proof.md) · [Rational certificates](submission/nonexistence-certificates.json)

With Lean and Mathlib 4.35.0 configured in a Lake project, run `lake env lean /path/to/PC-005395/submission/EntropyBounds.lean`. That file formalizes four linear contradictions and two conditional-law lemmas. The written proof supplies the measure-theoretic reasoning and the full argument for ray 1313. [Lean file](submission/EntropyBounds.lean)

## Original checker

The official V2 checker expects constructive ray witnesses in `witnesses.json`. This package submits a nonexistence proof for expert review. A local invocation of the original V2 checker recorded the missing constructive input. The same log records the separate successful arithmetic and Lean checks. [Verification log](check_output.txt)

Development evidence is available in the [work log](log.md) and [redacted Codex tool transcript](trace/codex-pc5395.jsonl). The catalogue and earlier classification appear in [Boege, Bolt, and Studený, §8](https://arxiv.org/html/2402.14053v3#S8).
