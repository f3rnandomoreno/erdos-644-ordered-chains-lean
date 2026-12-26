# Amplification along ordered chains — Erdős Problem 644

**Candidate prepared for review; not submitted.** Fernando Moreno Ruiz is the named author. The original [manuscript](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/tree/8fe246f3ae9f563ec87a366e42da72de3b3115da/amplification) received an external AI manuscript assessment ([6oagei](https://erdosproblemaday.com/submission/6oagei)); the new Lean formalization has been checked locally, not by Palomar or Google.

This candidate proves the five advertised statements in `Solution.lean`: Theorem 1 (amplification, with \(M=\binom r{\lfloor r/2\rfloor}\) and reserve \((M-1)w\)), Lemma 2 (rank padding), both parts of Theorem 3 (positive convergence at a fixed budget and common convergence for divergent sublinear budgets), and Corollary 4 conditional on a sequence of near-extremal shifted families. All families in the model are finite. Neither general Q1 nor Q2 is claimed, and Proposition 5 is outside the scope of the comparison. The Challenge separately declares the definitions and five statement placeholders; the Solution uses the checked development and proves the same statements.

## Verification

- Lean 4.36.0, immutable Mathlib commit pinned in `lakefile.toml` and `lake-manifest.json`.
- 154 audited declarations in the 12 development modules; five public theorem wrappers and definitions checked in Solution. All use only the standard axioms `propext`, `Classical.choice`, `Quot.sound` (or a subset). The five Challenge `sorry` placeholders are intentional.
- The independent local interface script checks 20 definitions/structures and eight theorem signatures in separate environments. With the existing dependency cache, `sh check-local.sh` builds all modules and runs this check. On a fresh machine, standard Lake dependencies are required (`lake build`); local audit script is specifically for the existing Mac cache and is not the registry's verifier.
- The Palomar Comparator requires Linux namespaces and bubblewrap, including when using local exports; do not disable its sandbox. The workflow `.github/workflows/palomar-preflight.yml` is prepared for the official Linux CI but has not been run on this candidate. No registry or Google submission has been made.

## Licensing and provenance

`formalization.yaml` records the source, scope, AI assistance, and review status. The code in this repository, including `Prefixes.lean`, is released under the MIT license by Fernando Moreno Ruiz. The original paper is linked as a source but is not included or relicensed. No claim is made of independent human peer review or mathematical novelty.
