# Spectral Volume Laws and Exponentially Long Quantum Memory in Monitored Random Circuits

- Felix Dongting Fei · [ORCID 0009-0000-8891-7101](https://orcid.org/0009-0000-8891-7101)

[Preprint (PDF)](preprint.pdf) · [Zenodo record](https://doi.org/10.5281/zenodo.24681519) · Repository release 1.0.0

This repository contains the proof and reproducibility materials for the spectral, quantum-memory, and slow-purification results in monitored Haar circuits.

## Materials

- [Lean proof, certified statements, and verification](lean/README.md)
- [Finite checks and figure reproduction](finite_checks/README.md)

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3. From a fresh checkout:

```sh
cd lean
lake exe cache get
python3 verify.py
```

The [Lean guide](lean/README.md) identifies the certified endpoints and historical verification records. The [finite-check guide](finite_checks/README.md) gives Python setup and commands for the five verification programs and the publication figure.

## Citation

Please cite the preprint DOI [10.5281/zenodo.24681519](https://doi.org/10.5281/zenodo.24681519). [CITATION.cff](CITATION.cff) supplies the author and citation metadata.

## Author contributions

Felix Dongting Fei: Conceptualization, methodology, validation, supervision, project administration, and writing–review and editing. The author selected the research problems, formulated the scientific objectives and strategy, set the verification criteria, directed the investigation and its extension from entanglement to quantum memory and purification, reviewed the results, and integrated and revised the manuscript.

## Licenses

Original code and Lean sources: [Apache-2.0](LICENSE). Preprint and accompanying paper PDFs: [CC BY-NC-ND 4.0](LICENSE-paper.txt). Upstream dependencies retain their own licenses.
