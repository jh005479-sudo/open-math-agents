# Correlating four isotope uncertainties weakens the benchmark mass limit by 1.89 meV

With the four experimental likelihoods and fixed uniform nuclear-matrix-element ranges specified in proposal #157721, the 90th posterior percentile of the effective Majorana mass increases from **83.67 meV** for independent matrix elements to **85.56 meV** for perfect rank correlation. The change is **1.89 meV, or 2.25%**. The intermediate latent Gaussian correlation gives **84.59 meV**. These are conditional sensitivity calculations for the proposal's chosen priors. The physical cross-isotope covariance would require independent nuclear-theory information. Earlier research estimated nuclear correlations within the quasiparticle random phase approximation. Shickele and colleagues discuss cross-isotope trends and the interpretation of their VS-IMSRG coverage ranges. [Benchmark proposal](https://github.com/lefttosolve2/open-math-agents/pull/157721) · [Faessler et al.](https://arxiv.org/abs/0810.5733) · [Shickele et al.](https://arxiv.org/html/2606.09288v1)

| Multiplier on the final likelihood slope | ρ = 0 (meV) | ρ = 0.5 (meV) | ρ = 1 (meV) | ρ = 1 minus ρ = 0 (meV) |
|---|---:|---:|---:|---:|
| 1, as digitized | 83.6700 | 84.5944 | 85.5561 | 1.8861 |
| 2, tail sensitivity | 83.6699 | 84.5944 | 85.5561 | 1.8862 |

The numeric columns show extra digits to make the replay comparable. A paired calculation before rounding yields changes of −0.0001014, −0.0000451 and −0.0000303 meV from doubling the final slopes, in order of increasing ρ. The ρ values specify the dependence of the underlying normals.

## Likelihood inputs and half-life checks

The four data tables in `run.py` are coordinate adaptations of Figure 1 in *Global Ab initio Neutrino Mass Limits from Neutrinoless Double-Beta Decay* by T. Shickele, L. Jokiniemi, A. Belley and J. D. Holt (2026), used under CC BY 4.0. The source archive contains the vector figure. The adaptation selects the four solid profiles, clips them to the plotted area, rescales both coordinates and rounds them to seven decimal places. The original figure also contains a dashed curve for EXO-200. [Figure 1 and license](https://arxiv.org/html/2606.09288v1#Sx2.F1) · [Source archive](https://arxiv.org/src/2606.09288v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

To reproduce the digitization, extract `LogLikelihood_CurrentGen.pdf` (SHA-256 `a72eee30877d0dd1be857b55a3421f42ec9991d029ff80729362f9ef169c3cb7`) from that archive. In the PDF page coordinate system the axes rectangle starts at (96.8, 73.096875) and measures 793 by 540.4260875105 points. For each solid colored data polyline, subtract this origin and multiply the coordinates by 500/793 and 20/540.4260875105 respectively. Intersect the first exiting segment with the frame to retain visible endpoints. Every visible vertex is included. This gives 38, 7, 68 and 28 vertices for Ge, Mo, Te and Xe respectively. Only Mo reaches the right border. Each of the other three curves reaches the top border. The plotted quantity is −2 log relative likelihood. Subtracting the curve's own minimum and dividing by two gives the negative log likelihood used here.

Between vertices the program interpolates the negative log likelihood linearly in Γ, measured in units of 10⁻²⁸ yr⁻¹. Beyond the visible endpoint it uses the final segment's increasing slope, applying the sensitivity multiplier only to this extrapolated part. For each isotope, the flat-in-rate posterior integrates to a sum of piecewise exponential integrals and a final exponential tail on the positive half-line. The program inverts this integral and converts the 90th rate percentile to a lower half-life limit using T = ln(2)/Γ.

| Input | Last visible rate | Reconstructed rate percentile | Half-life lower limit (yr) | Paper (yr) |
|---|---:|---:|---:|---:|
| GERDA + MAJORANA + LEGEND-200, ⁷⁶Ge | 133.8287 | 37.1629 | 1.8652 × 10²⁶ | 1.9 × 10²⁶ |
| CUPID-Mo, ¹⁰⁰Mo | 500 | 3893.3682 | 1.7803 × 10²⁴ | 1.8 × 10²⁴ |
| CUORE, ¹³⁰Te | 477.3118 | 183.5407 | 3.7765 × 10²⁵ | 3.8 × 10²⁵ |
| KamLAND-Zen 400 + 800, ¹³⁶Xe | 75.4829 | 23.3341 | 2.9705 × 10²⁶ | 3.0 × 10²⁶ |

All four default half-lives agree at the source's reported precision. The paper reconstructs the 3.0 × 10²⁶ yr Bayesian Xe value from the collaboration's likelihood profile using Wilks' theorem. The collaboration's own reported limit is 3.8 × 10²⁶ yr. For Mo, 74.65% of the flat-in-rate normalization comes from beyond the graph. Doubling the terminal slope shifts the Mo-only result to 3.4554 × 10²⁴ yr. The combined mass posterior has much less sensitivity to this tail. [Experimental inputs](https://arxiv.org/html/2606.09288v1)

## Posterior calculation

The phase-space factors in units of 10⁻¹⁵ yr⁻¹ are 2.363, 15.92, 14.22 and 14.58. The corresponding uniform ranges for the absolute matrix elements are [2.09, 3.09], [1.80, 3.96], [1.52, 2.40] and [1.08, 1.90]. For a mass m in meV the plotted rate is ln(2) × 10¹³ × G × 1.27⁴ × (M m / 510998950.69)², where G denotes the tabulated phase-space number. This implements equation (1) of Shickele et al. and the 2022 CODATA electron rest energy. [Phase-space factors, Table III](https://arxiv.org/pdf/1209.5722#page=14) · [Matrix ranges and rate convention](https://arxiv.org/html/2606.09288v1) · [NIST electron rest energy](https://physics.nist.gov/cgi-bin/cuu/Value?mec2mev)

At fixed m, ρ = 0 gives a product of four uniform averages. At ρ = 1 the four isotopes use the same uniform rank, so a single integral averages the product. Both use Gauss–Legendre quadrature on [0, 1]. For ρ = 0.5, conditioning on the shared normal yields four independent one-dimensional conditional expectations. The program multiplies them and averages over the shared normal using Gauss–Hermite quadrature. A flat mass density on [0, 700] meV weights these marginalized likelihoods. The program integrates their piecewise linear mass interpolants and solves the quantile within its grid cell.

The production calculation uses 128 quadrature nodes per dimension and 0.0625 meV mass spacing. Repeating it with 64 nodes and 0.25 meV spacing changes all six quantiles by at most 0.000215 meV. A second implementation changed variables to the isotope's standardized normal coordinate v and integrated its conditional density exp(−(v−z/√2)²)/√π for a given shared normal z. A uniform trapezoidal grid in v and z over [−9, 9], spacing 0.06, followed by composite Simpson integration in mass gave 83.6700307, 84.5944041 and 85.5561123 meV at the default slope. The two implementations agree within 0.000012 meV on all six quantiles. These convergence checks assess numerical integration for the digitized input. The plotted data, the extrapolation prescription and the hypothetical nuclear prior set the physical scope.

## Replay

Run `python3 -I run.py` in the project's Python 3.12 environment with NumPy. The program reads its embedded tables, checks the four single-isotope limits and both quadrature settings, and writes JSON on its final line. The claim's tolerance measures repeatability of the printed values. The method uses deterministic quadrature throughout. The benchmark treats the digitized source profiles as fixed.
