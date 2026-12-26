# A4 paper

The [PDF](main.pdf) and [main file](main.tex) use a Unicode LaTeX engine. The text and mathematical fonts are TeX Gyre Pagella. Fandol Song supplies the credit line. All three fonts are available with TeX Live.

From this directory, create an empty directory named `build`. Use Tectonic with the standard bundle and Python with PyMuPDF.

```sh
tectonic --keep-logs --outdir build main.tex
python ../audit/pdf_check.py --log build/main.log --finish build/main.pdf main.pdf
```

A populated Tectonic cache also permits `--only-cached`. The checked build has A4 media boxes and no overfull or underfull boxes, missing glyphs, undefined references or TeX warnings in the final log.

The finishing step embeds an explicit Unicode map for the six Chinese characters if the engine uses only the predefined Adobe-GB1 collection. It removes date fields, derives the trailer ID from a normalized copy with a zero ID and verifies that every rendered page is unchanged. The eight fonts are embedded and have explicit Unicode maps. Run `python ../audit/pdf_check.py` to check the distributed PDF without rebuilding it.

[claims.tex](claims.tex) defines the fifteen common English sentences used in the abstract and at the start of Theorems A–O. The exact hypotheses appear in the statements and proofs. [Verification guide](../docs/inputs.md) lists the external inputs behind the Lean deductions.
