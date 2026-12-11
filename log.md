# Development and verification

1. Read the registered ray generators and the prior analysis of conditional-independence models. The five vectors used in the standalone replay match all 155 nonempty-subset coordinates in the official task.
2. Use the support-component common-information construction to impose linear Shannon constraints. Search for a contradiction and check the recovered coefficients over the rationals. This excludes rays 333, 419, 612, and 874.
3. For ray 1313, derive a common component shared by three variables after conditioning on a fourth. Apply equality of conditional laws and full pair support to force the forbidden marginal independence.
4. Replay the exact certificates and the numerical premises for ray 1313 independently. Recheck the linear contradictions and conditional-law lemmas with Lean 4.35.0.
5. Run the unchanged official checker on the proof directory in Ubuntu 22.04. The log records its constructive-input requirement. The independent replay and Lean audit also ran in Ubuntu 22.04.

[Redacted Codex tool calls and outputs](trace/codex-pc5395.jsonl)
