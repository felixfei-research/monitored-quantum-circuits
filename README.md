# Spectral Volume Laws and Exponentially Long Quantum Memory in Monitored Random Circuits

- Felix Dongting Fei · [ORCID 0009-0000-8891-7101](https://orcid.org/0009-0000-8891-7101)

[Preprint (PDF)](preprint.pdf) · Version 1.0.0

## Author contributions

Felix Dongting Fei: Conceptualization, methodology, validation, supervision, project administration, and writing–review and editing. The author selected the research problems, formulated the scientific objectives and strategy, set the verification criteria, directed the investigation and its extension from entanglement to quantum memory and purification, reviewed the results, and integrated and revised the manuscript.

## AI disclosure

I used OpenAI ChatGPT (GPT-6 Astra Pro) for literature analysis, proof development and checking, Lean formalization, computational code, and manuscript preparation. I directed the research and reviewed and revised the manuscript. Lean 4 verified the Haar principal theorems.

## Reproduction

Install Lean via elan. The toolchain is pinned in `lean/lean-toolchain` and dependency commits in `lean/lake-manifest.json`. Run in a fresh checkout:

```sh
cd lean
python3 verify.py
```

Finite graph checks and archived results are in `finite_checks/`. From that directory, install `requirements.txt`, then run `python3 replay_checks.py` and `python3 figures/make_unified_boundaries.py`.

## Licenses

Original code and Lean sources: [Apache-2.0](LICENSE). Preprint and accompanying paper PDFs: [CC BY-NC-ND 4.0](LICENSE-paper.txt). Upstream dependencies retain their own licenses.
