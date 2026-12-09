# v0.2 manuscript sources (9 December 2026)

- [English manuscript](paper-en.tex): *Limits of LTI spectral-gap certification and completeness for injective matrix product state chains*.
- [中文论文](paper-zh.tex): 《LTI 谱隙认证的局限性与单射矩阵乘积态量子链的完备性》。
- [Revision and review notes](REVISION.md).
- [SHA-256 checksums of reviewed source files](SHA256SUMS).

The two LaTeX sources are exactly the locally reviewed final versions (Git blob IDs `e8be513b8f09c6ea1858a1be33a48907a125069f` and `2529e0744fcbbf3ddc7d96ec762df5daadf1e6e3`, respectively). The local PDFs are not stored in this tree; the publication workflow rebuilds them from the reviewed source files and attaches them to the GitHub release. Both were successfully compiled with XeLaTeX twice, contain ten A4 pages and three vector schematic figures, and were checked for overfull boxes and unresolved references. The figures are embedded TikZ source; no separate figure files are needed.

## Compile

From the repository root, with a TeX Live installation containing XeLaTeX, ctex/Fandol, newtx, amsmath, booktabs, hyperref, xurl, microtype and TikZ:

```bash
cd paper
sha256sum -c SHA256SUMS
xelatex -interaction=nonstopmode -halt-on-error paper-en.tex
xelatex -interaction=nonstopmode -halt-on-error paper-en.tex
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
```

The PDF outputs are paper-en.pdf and paper-zh.pdf. No Lean rebuild is required to typeset either manuscript.

## Scientific and verification scope

The positive theorem is the only main research theorem in the machine-checked proof. The exact two classical counterexamples have short standalone analytical proofs in Section 4; they are not included in the 893-declaration audit. The completed no-project-cache audit is [run 48261002709](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709). See [the theorem and its precise hypotheses](../LTI/MainConvergence.lean), [verification record](../VERIFICATION_893.md) and [scope review](../SCOPE_REVIEW.md).

This research release makes no claim of peer review or established priority. The manuscripts contain no author byline and retain the Codex assistance acknowledgement.
