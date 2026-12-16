# Sharp density thresholds for consecutive triples in stable sets

Repository name: `stable-sets-consecutive-triples`.
It holds the paper by Saar Shai, its TeX source and three supplementary Lean 4 files.

**Status:** preprint; arXiv identifier to be added.

## Summary

The paper asks when a set of positive integers must contain three consecutive integers for many starting points.
It studies stable sets, where membership of `dn` and `n` almost always agree for each fixed multiplier `d`.
It also assumes the set has the same local density in every fixed residue class.
If that density exceeds 1/6, the set contains `n+1`, `n+2` and `n+3` for a positive lower density of `n`.
An explicit stable set of density exactly 1/6 has no three consecutive members, so 1/6 is sharp.
For the weaker notion of weak stability, the sharp threshold is 1/4, again with an explicit example.
Both sufficient conditions extend to any three distinct fixed shifts.
As an application, the largest prime factors of three consecutive integers can all be large at once.
For a positive lower proportion of `n`, each of `n+1`, `n+2`, `n+3` has a prime factor above its 233/250 power.
The same holds for any three distinct fixed shifts.
The weaker exponent 9/10 follows from a single integral that can be checked by hand.

## Contents

| Path | Contents |
|---|---|
| `paper/paperA.tex` | TeX source, with the bibliography inline (no `.bib` or `.bbl` file is needed) |
| `paper/paperA.pdf` | The compiled paper, 30 pages |
| `lean/` | Three Lean 4 files with axiom printouts, toolchain pins and their own README |

## How to reproduce

The paper builds with Tectonic, which fetches the needed LaTeX packages by itself.

```sh
mkdir -p build && tectonic --outdir build paper/paperA.tex && diff <(pdftotext -layout build/paperA.pdf -) <(pdftotext -layout paper/paperA.pdf -)
```

Run it from the repository root. The text of the new PDF matches `paper/paperA.pdf`. The arXiv source copy adds one guarded `\pdfoutput=1` line for pdfLaTeX and changes nothing else.
No verification scripts ship with this package, because no step of the paper uses a numerical certificate.

The Lean files check selected finite and arithmetic steps, and the proofs in the paper do not depend on them.
They use Lean 4.28.0 and Mathlib `v4.28.0`, and `lean/README.md` explains what each file covers and how to build it.

## Use of AI tools

The following text is the "Use of AI tools" section of the paper, reproduced verbatim.

> This work was developed with AI models (OpenAI GPT-6.3 Astra and Codex, Anthropic Fable and Claude, and Google Gemini 4 Neon). They helped find proofs, draft the text, write the verification scripts and Lean checks, and review the manuscript. The author takes full responsibility for the content.

## How to cite

Please cite the paper as follows until an arXiv identifier is available.

> Saar Shai, *Sharp density thresholds for consecutive triples in stable sets*, preprint, 2026.

```bibtex
@unpublished{Shai2026StableTriples,
  author = {Saar Shai},
  title  = {Sharp density thresholds for consecutive triples in stable sets},
  note   = {Preprint; arXiv identifier to be added},
  year   = {2026}
}
```

Machine-readable citation data is in `CITATION.cff`.

## Licence

The Lean files in `lean/` are under the MIT License (see `LICENSE`). The paper is under CC BY 4.0 (see `LICENSE-CC-BY-4.0.md`).
