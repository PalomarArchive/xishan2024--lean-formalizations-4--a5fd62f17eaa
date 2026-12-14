# Vienna Open Quantum Problems 15 and 27.B

Yu-Xuan Zhang

- **15.** [A Finite Polynomial Criterion for Absolute Separability from Spectrum](https://doi.org/10.5281/zenodo.25183734). An explicit finite polynomial spectral criterion, and the Schur-moment, robustness, and finite stopping results of Theorems 1 and 2.
- **27.B.** [Optimal CGLMP measurements among general POVMs](https://doi.org/10.5281/zenodo.25184997). For maximally entangled inputs, Theorem 1 shows that the Fourier-phase value minus the Bell value is at least a positive multiple of the nonprojectivity of the four POVMs. The coefficient is `d / (16 n (d² − 1))`, where `d` is the number of outcomes and `n` is the local dimension. The upper bound is attained exactly when the four measurements admit a common Fourier-phase realization, which requires `d` to divide `n`.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparator](comparator.json)

Lean 4.35.0. Run `lake build` and `lake env lean Check.lean`.

[MIT License](LICENSE)
