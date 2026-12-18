# The sharp maximum-degree bound for rainbow diamond edge coloring

[![Verification](https://github.com/nero-oss/rainbow-diamond/actions/workflows/verify.yml/badge.svg)](https://github.com/nero-oss/rainbow-diamond/actions/workflows/verify.yml)

[Read the paper (PDF)](rainbow-diamond.pdf) · [中文导读](导读.md) · [LaTeX source](rainbow-diamond.tex) · [Lean theorem](lean/Conjectures/ArxivProblems/RainbowDiamond.lean) · [Download ZIP](https://github.com/nero-oss/rainbow-diamond/archive/refs/heads/main.zip)

Every finite simple graph of maximum degree $d$ has a proper edge coloring with at most $d(d+1)/2$ colors in which every copy of the diamond $K_4-e$ has five distinct colors. The copies need not be induced. Complete graphs attain this bound.

The [research manuscript](rainbow-diamond.pdf) presents a computer-assisted proof of [Runze Wang's Conjecture 1.4](https://arxiv.org/pdf/2606.06831#page=3). It is a working draft without a byline. AI tools contributed to the mathematics, formalization, code, and exposition. The formal check covers the Lean statement. The manuscript has not been peer reviewed. We welcome independent checks and corrections via [issues](https://github.com/nero-oss/rainbow-diamond/issues).

## Reproduce the checks

Download and unzip the archive, or run

```sh
git clone https://github.com/nero-oss/rainbow-diamond.git
cd rainbow-diamond
```

Run the following commands from the directory containing this README. On systems where the Python 3 executable is named `python3`, substitute that name for `python`.

### 1. Check the integer certificates offline

```sh
python -I -B check.py
```

Python 3.9+ and its standard library suffice. This checks [file hashes](SHA256SUMS), compares the 17 Lean sources against the [submission manifest](supplement/lean-manifest.json), then reproduces the [expected transcript](supplement/verification.txt). The last line should be `PASS: both exact certificates`.

To run only the finite arithmetic, use `python -I -B supplement/verify.py`. The [verifier](supplement/verify.py) enumerates marked patterns, sums over permutation orbits, and checks polynomial coefficients using integers. It reads four JSON files and requires no numerical optimizer.

| Paper | Data | What the computation checks |
| --- | --- | --- |
| Proposition 3, §7 | [A](supplement/diaf.json) | The bound on the average conflict boundary, with distinct vertices on up to five positions |
| Proposition 4, §8 | [B0](supplement/diat0.json), [B1](supplement/diat1.json), [B2](supplement/diat2.json) | Exclusion of the dense configuration in three parameter regions, allowing repeated vertices on up to four positions |

The counting identities and their role in the proof are explained in §§6–9. The arithmetic check alone does not prove the graph theorem.

### 2. Build the Lean proof and inspect its axioms

Install [elan](https://github.com/leanprover/elan), Git and Python 3.9+. The first run requires network access and disk space for Lean and the Mathlib dependencies. Run

```sh
python -I -B check.py --lean --fetch-cache
```

The project pins Lean 4.36.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script retrieves cached builds for the required Mathlib imports, runs Lake, then checks the output of [Check.lean](lean/Check.lean). With dependencies already available, omit `--fetch-cache`. The final line should be `PASS: Lean theorem and standard axioms`.

To inspect the Lean proof independently of the Python checks, run the following from the repository root. The general cache command may download more files than the targeted command above.

```sh
cd lean
lake exe cache get
lake build Conjectures.ArxivProblems.RainbowDiamond
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Check.lean
```

The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. The Lean proof contains its own integer tables and does not load the JSON data.

## Proof map

- [Matching.lean](lean/Conjectures/ArxivProblems/RainbowDiamond/Matching.lean) extracts a matching obstruction from failure to extend a coloring.
- [Neighborhoods.lean](lean/Conjectures/ArxivProblems/RainbowDiamond/Neighborhoods.lean) proves local bounds and expansion on the endpoint set.
- [Reduction.lean](lean/Conjectures/ArxivProblems/RainbowDiamond/Reduction.lean) combines the graph arguments with the two finite counts.
- [Obstruction.lean](lean/Conjectures/ArxivProblems/RainbowDiamond/Obstruction.lean) and the [remaining modules](lean/Conjectures/ArxivProblems/RainbowDiamond/) implement the certificates. The [entry theorem](lean/Conjectures/ArxivProblems/RainbowDiamond.lean) applies `RD.main RD.fvalid RD.tvalid`.

To rebuild the manuscript, use `tectonic rainbow-diamond.tex` or run XeLaTeX twice. Both figures are drawn in TikZ. Rebuilding may change the PDF digest, so use a separate copy for typesetting.

## Provenance

The 17 sources under `lean/Conjectures/` match [the public Goldbach Research commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/133941895d64da8e261004f8dc24e0ae92984ce7) attributed to [@nero-oss](https://github.com/nero-oss) and [merged on 17 December 2026](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/12076). The task identifier is `L-arxiv-problems-rainbow-diamond`. See the [upstream Apache 2.0 license](lean/LICENSE) and [source notice](lean/NOTICE) for the reproduced Lean files. This notice does not grant a separate license for the manuscript.
