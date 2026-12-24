# How Much Code Still Fits?

**Clockwing Contracts for Periodic Control Under Clock Uncertainty**

Timur Tasci · Independent research preprint · 24 December 2026 · Version 0.1.0

[Read the paper](../output/pdf/clockwing.pdf) · [BibTeX](citation.bib) · [Experiment record](../research/README.md) · [Scope of the proofs](../docs/verification.md)

## Checking the evidence

Start in the repository root with the tools in the [build guide](../README.md#build-and-reproduce).

1. Run `python tools/build.py --verify` to replay all five controllers, compare native and both WebAssembly backends and check all three generated Lean files and both SMT queries per example. The direct Wasm result uses the [control-tree model](../docs/wasm.md). Run `python tools/adversarial.py` to test corrupted instructions, contracts and timing claims.
2. Run `python research/study.py` to regenerate the timing grid and its independent enumeration. Run `python research/audit.py` to recompute the claims about the released grid and the three archived desktop traces.
3. Check `git diff --exit-code -- research/results`. The historical Windows traces are inputs. `python research/probe.py` takes new measurements in a separate directory. Variation is expected.
4. To refresh the figures, use Python 3.10+ and ReportLab 4.4.9. Run `python paper/figures.py`. The generated plots are vector PDFs. The manuscript also imports `scans.tex` and `desktop.tex`. All generated inputs are included for readers who only need to typeset the paper.

## Typesetting

With an IEEEtran installation, newtx fonts and the packages listed at the top of [clockwing.tex](clockwing.tex), run these commands from a disposable copy of the paper directory.

```sh
pdflatex -no-shell-escape -halt-on-error clockwing.tex
bibtex clockwing
pdflatex -no-shell-escape -halt-on-error clockwing.tex
pdflatex -no-shell-escape -halt-on-error clockwing.tex
```

This builds `clockwing.pdf`. The release copy lives in `output/pdf` at the repository root. Font, TeX and PDF metadata differences can change the bytes across systems.

## How to read the result

- The phase window is exact under the stated event bounds and designated generation model. The instruction ceiling assumes a uniform per-instruction upper cost. There is no calibration of this cost from the desktop observations.
- The grid is a factorial design. Its counts depend on the chosen parameter levels. The experiment makes no estimate of success rates across real factories.
- The Windows observation is a falsification test of a particular timing profile. The study has no real-time kernel, physical network, field device or closed-loop plant.
- Lean checks the emitted obligations and several general lemmas. Source lowering, code generation, the runtime and physical timing assumptions remain part of the trust boundary.
- The paper uses the IEEE conference layout for readability. It has not been peer reviewed or accepted by a venue. It includes a disclosure of OpenAI Codex assistance. No safety certification is claimed.
