# Null cone gravity

The [shared Theory Bench project](https://openphysicsforum.com/bench/#project=8848c126357c9b20d7af1bf9535957f4&view=claims) uses the same claim numbers as the reading here. The paper PDFs, TeX and source archives retain their original authorship and terms. [Paper versions](papers.json) · [Licenses for all 69 PDFs](licenses.json) · [Checksums](manifest.json)

## Sources in the repository

All 67 arXiv PDFs are tracked here. They include all five editions of Chandrasekaran’s paper, eight citing papers and 54 earlier works. The links below open the PDFs in this repository. References 17 and 128 link to the copies hosted by the authors’ institutions.

The [original claims by edition](primary/history.json), [follow-up claims](reading/claims.json) and [citation links](reading/citations.json) identify the passages behind the claims. The [source record](reading/evidence.json) gives the line counts, passage checksums and bibliography keys for each TeX file. The line numbers below refer to the corresponding entry in [papers.json](papers.json).

Run `python3.11 -B scripts/reader.py check` at the repository root to check the tracked files offline. The [source verification script](../../scripts/restore_references.py) can retrieve the additional TeX archives and the two other manuscripts for a full comparison against the original texts.

## Where a claim comes from

C030 bounds the corner area. C034 concerns the dimension of the allowed space and requires a convergence assumption. Mogni asks whether a finite closed norm already implies finite dimension. See [his argument](follow-ups/mogni-2611.40520v1/main.tex#L250-L257) and compare [C034](primary/chandrasekaran-2611.34924v5/Chandrasekaran-2611.34924v5.pdf#page=53).

The [73 original claims](reading/anchors.json) have stable C numbers across [the paper revisions](primary/history.json). The [follow-up claims](reading/claims.json) give the path, first and last TeX line, passage checksum and Bench number for each occurrence. Mogni restates C030, which keeps its original number. The other 879 statements have P numbers. Each paper retains its byline.

Only five of the [133 links between papers](reading/links.json) supply a premise in the dependency graph. The others record comparisons, modifications, objections or restatements. The [links between sections](reading/bridges.json) include the reason for each step. The source reading leaves a premise unidentified at 49 statements. This affects 204 statements including those 49. These counts describe the reading and leave the project’s proof statuses unchanged.

## Chandrasekaran

* 2611.34924v1 · [PDF](primary/chandrasekaran-2611.34924v1/Chandrasekaran-2611.34924v1.pdf) · [TeX archive](https://arxiv.org/src/2611.34924v1)
* 2611.34924v2 · [PDF](primary/chandrasekaran-2611.34924v2/Chandrasekaran-2611.34924v2.pdf) · [TeX archive](https://arxiv.org/src/2611.34924v2)
* 2611.34924v3 · [PDF](primary/chandrasekaran-2611.34924v3/Chandrasekaran-2611.34924v3.pdf) · [TeX archive](https://arxiv.org/src/2611.34924v3)
* 2611.34924v4 · [PDF](primary/chandrasekaran-2611.34924v4/Chandrasekaran-2611.34924v4.pdf) · [TeX archive](https://arxiv.org/src/2611.34924v4)
* 2611.34924v5 · [PDF](primary/chandrasekaran-2611.34924v5/Chandrasekaran-2611.34924v5.pdf) · [TeX archive](https://arxiv.org/src/2611.34924v5)

## Five papers with mapped claims

* Renormalizing the gravitational clock of a causal diamond in linearized gravity · 2611.36695v1 · [PDF](follow-ups/silva-2611.36695v1/Silva-2611.36695v1.pdf) · [TeX](follow-ups/silva-2611.36695v1/main.tex) · [Source](follow-ups/silva-2611.36695v1/source.tar.gz)
* Comment on "An algebraic quantization of gravity from the null cone" · 2611.40520v1 · [PDF](follow-ups/mogni-2611.40520v1/Mogni-2611.40520v1.pdf) · [TeX](follow-ups/mogni-2611.40520v1/main.tex) · [Source](follow-ups/mogni-2611.40520v1/source.tar.gz)
* On the Null-Cone Description of Gravity with Matter in Higher Dimensions · 2612.15375v1 · [PDF](follow-ups/ageev-matter-2612.15375v1/Ageev-Matter-2612.15375v1.pdf) · [TeX archive](https://arxiv.org/src/2612.15375v1)
* Probing Black Hole Area Quantization with Horizon Shear Correlations and Krylov Dynamics · 2612.07567v2 · [PDF](follow-ups/zhang-liu-2612.07567v2/Zhang-Liu-2612.07567v2.pdf) · [TeX](follow-ups/zhang-liu-2612.07567v2/main.tex) · [Source](follow-ups/zhang-liu-2612.07567v2/source.tar.gz)
* Null Cone Quantization and the Counting of States in Three-Dimensional Gravity · 2612.37643v1 · [PDF](follow-ups/ageev-3d-2612.37643v1/Ageev-3D-2612.37643v1.pdf) · [TeX archive](https://arxiv.org/src/2612.37643v1)

## Three other citing papers

* Information leakage and boundary entropy in a perturbed quantum code · 2607.10663v2 · [PDF](follow-ups/lozano-2607.10663v2/Lozano-2607.10663v2.pdf) · [TeX archive](https://arxiv.org/src/2607.10663v2)
* Infrared-Finite Positivity Bounds in 4D Gravity · 2610.19149v2 · [PDF](follow-ups/dong-2610.19149v2/Dong-2610.19149v2.pdf) · [TeX archive](https://arxiv.org/src/2610.19149v2)
* Cosmological spectroscopy: from KdV invariants to universal bounds on graviton production · 2612.00124v3 · [PDF](follow-ups/ageeva-stepanov-2612.00124v3/Ageeva-Stepanov-2612.00124v3.pdf) · [TeX archive](https://arxiv.org/src/2612.00124v3)

## Earlier work

The [bibliography](cited/index.json) identifies all 173 sources by the numbering in v5. The [103 links to claims](reading/citations.json) identify 75 distinct works. Of those, 54 have PDFs in this repository and two have full texts at the linked institutions. For the other 19, the table gives the line numbers in Chandrasekaran and the bibliography gives the complete citation. A citation describes how Chandrasekaran uses a source. Independent verification of the cited result is a separate question.

The file name of each retrieved preprint records its version. It may be later than the version Chandrasekaran read. The source field in the catalogue preserves the citation as printed.

| Ref. | Work | Full text | Cited in v5 | Claims |
| --- | --- | --- | --- | --- |
| 4 | Alexandrov & Speziale (2015) · momenta conjugate to the conformal metric at fixed area element | [PDF](cited/R004-1412.6057v2.pdf) | `L3809` | C010 |
| 12 | Bak et al. (2023) · JT with a scalar: null constraint and its solutions | [PDF](cited/R012-2303.05057v2.pdf) | `L257`, `L287` | C003, C004 |
| 16 | Bastianelli et al. (2022) · heat-kernel coefficient on Schwarzschild | [PDF](cited/R016-2206.13287v1.pdf) | `L2919`, `L5109`, `L5157` | C042 |
| 17 | Behrndt et al. (2010) · monotone convergence theorem for the clock's truncation limit | [PDF](https://www.numerik.math.tugraz.at/~behrndt/BehrndtHassiSnooWietsma09.pdf) | `L4301` | C064 |
| 26 | Buchholz & Fredenhagen (2020) · dynamical C*-algebra relations for deformations of the action (his eq. 4.2) | [PDF](cited/R026-1902.06062v3.pdf) | `L1028`, `L1056`, `L1081`, `L4227` | C018, C019 |
| 27 | Buchholz & Fredenhagen (2021) · dynamical algebra relations for kinetic perturbations | [PDF](cited/R027-2008.02034v4.pdf) | `L1056` | C018 |
| 28 | Calzetta & Hu (1987) · closed-time-path (Schwinger-Keldysh) effective action | Citation only | `L3439`, `L4643` | C053, C055 |
| 31 | Canepa et al. (2021) · first/second class split of constraints on a null boundary isolates radiative modes | [PDF](cited/R031-2010.14871v2.pdf) | `L483` | C007 |
| 33 | Carlip & Teitelboim (1995) · corner area is conjugate to the boost angle | [PDF](cited/R033-gr-qc-9312002v3.pdf) | `L791`, `L3677`, `L5050` | C008, C040 |
| 34 | Carrozza et al. (2024) · edge modes as dynamical frames specifying event and frame of a measurement | [PDF](cited/R034-2205.00913v2.pdf) | `L939` | C014 |
| 37 | Cattaneo et al. (2014) · gluing solution spaces of subregions (BV-BFV) | [PDF](cited/R037-1201.0290v3.pdf) | `L682` | C017 |
| 40 | Cattaneo et al. (2022) · Hamilton-Jacobi action for constrained systems | [PDF](cited/R040-2012.13270v3.pdf) | `L4547` | C053 |
| 41 | Cattaneo & Mnev (2023) · gluing as a fibre product | [PDF](cited/R041-2208.11211v1.pdf) | `L682` | C017 |
| 45 | Chandrasekaran & Flanagan (2023) · null symplectic potential, edge modes, boost conjugate to corner area (cited in 7 places) | [PDF](cited/R045-2309.03871v2.pdf) | `L99`, `L418`, `L648`, `L691`, `L769`, `L1005`, `L3632` | C006, C007, C015 |
| 46 | Chandrasekaran & Flanagan (2026) · algebra of dressed fields and surface charges on a horizon; boost weight in the trace | [PDF](cited/R046-2601.07915v1.pdf) | `L97`, `L1019`, `L2674`, `L3373` | C015, C031, C049 |
| 47 | Chandrasekaran et al. (2023) · observer Hamiltonian inside a subregion algebra; boost weight gives the Bekenstein-Hawking term | [PDF](cited/R047-2206.10780v5.pdf) | `L97`, `L2674` | C031 |
| 48 | Chandrasekaran et al. (2023) · boundary Hamiltonian and boost weighting for black hole exteriors | [PDF](cited/R048-2209.10454v1.pdf) | `L97`, `L2674` | C031 |
| 52 | Choquet-Bruhat et al. (2011) · free data on a null cone determines the solution once the null constraints are solved | [PDF](cited/R052-1006.4467v1.pdf) | `L99`, `L133`, `L416`, `L602`, `L680`, `L693`, `L937` | C005, C016 |
| 53 | Choquet-Bruhat & Geroch (1969) · agreement of data fixes the metric in the domain of dependence | Citation only | `L693` | C016 |
| 54 | Christensen & Duff (1980) · heat-kernel coefficient on Schwarzschild | Citation only | `L2919` | C042 |
| 55 | Christodoulou (1970) · Christodoulou mass formula for area versus spin | Citation only | `L3118` | C043 |
| 56 | Chruściel (2012) · existence of the solution from light-cone data | [PDF](cited/R056-1209.1971v1.pdf) | `L99`, `L680`, `L937` | C005 |
| 57 | Ciambelli et al. (2026) · shear is conjugate to the conformal metric | [PDF](cited/R057-2608.14449v2.pdf) | `L777` | C007 |
| 58 | Ciambelli et al. (2024) · dressing-time parameter along generators (matches his affine clock) | [PDF](cited/R058-2309.03932v3.pdf) | `L666`, `L2383`, `L3778` | C010 |
| 59 | Ciambelli et al. (2024) · quantizing Raychaudhuri first gives a Virasoro central charge; gravitons perturbative | [PDF](cited/R059-2407.11132v2.pdf) | `L1141`, `L2383`, `L3778`, `L4695` | C010, C032 |
| 62 | Ciambelli & Klinger (2026) · entangling product for null hypersurfaces; but quantizes about a classical background | [PDF](cited/R062-2607.07785v1.pdf) | `L1927`, `L2383` | C015 |
| 67 | Colin-Ellerin et al. (2021) · real-time replicas: continue only the relative boost | [PDF](cited/R067-2012.00828v4.pdf) | `L2900` | C042 |
| 69 | De Paoli & Speziale (2018) · gauge-invariant symplectic potential for tetrad gravity | [PDF](cited/R069-1804.09685v2.pdf) | `L746`, `L860`, `L3594`, `L3601` | C007, C013 |
| 71 | DeWitt (1967) · one-loop functional of constrained general relativity, matched | Citation only | `L3439`, `L4597` | C053, C055 |
| 76 | Donnelly & Freidel (2016) · edge modes and the entangling product used to glue subregions (cited in 6 places) | [PDF](cited/R076-1601.04744v2.pdf) | `L95`, `L156`, `L691`, `L791`, `L1019`, `L1927` | C007, C015 |
| 79 | Donnelly & Giddings (2016) · dressed, diffeomorphism-invariant observables | [PDF](cited/R079-1507.07921v3.pdf) | `L156`, `L939` | C014 |
| 81 | Dougan & Mason (1991) · spinor method for positivity of quasilocal energy | Citation only | `L4834` | C037 |
| 82 | Dütsch & Fredenhagen (2001) · relative S-matrix and interaction picture | [PDF](cited/R082-hep-th-0001129v1.pdf) | `L1077`, `L4227`, `L4252` | C019, C020 |
| 88 | Freidel et al. (2020) · corner potentials in tetrad variables | [PDF](cited/R088-2006.12527v3.pdf) | `L746` | C007 |
| 89 | Freidel et al. (2020) · corner metric and Lorentz charges | [PDF](cited/R089-2007.03563v1.pdf) | `L95`, `L746` | C007 |
| 90 | Freidel et al. (2021) · simplicity constraint restricts corner fields | [PDF](cited/R090-2007.12635v2.pdf) | `L103` | C002 |
| 93 | Freidel & Jai-akson (2024) · transverse equations from the null limit of a stretched horizon | [PDF](cited/R093-2211.06415v1.pdf) | `L937` | C012 |
| 94 | Freidel & Jai-akson (2025) · transverse equations from the null limit of a stretched horizon | [PDF](cited/R094-2406.06709v2.pdf) | `L937` | C012 |
| 97 | Freidel et al. (2021) · field-dependent displacement in the Hamiltonian variation | [PDF](cited/R097-2104.12881v3.pdf) | `L860` | C013 |
| 100 | Freidel (2021) · bracket of surface charges when radiation crosses the boundary | [PDF](cited/R100-2111.14747v1.pdf) | `L734` | C007 |
| 101 | Fuchs & Reisenberger (2017) · truncated null cones for covers; change of variables simplifying brackets; conformal metrics as the hyperbolic plane | [PDF](cited/R101-1704.06992v1.pdf) | `L709`, `L1223`, `L3871` | C011, C028 |
| 102 | Fursaev et al. (2013) · curvature of squashed cones in the replica calculation | [PDF](cited/R102-1306.4000v2.pdf) | `L2921`, `L5171` | C042 |
| 106 | Haag & Kastler (1964) · specify observables and relations before choosing a state | Citation only | `L105`, `L1028` | C018 |
| 107 | Haag (1996) · algebraic observables and the GNS inner product | Citation only | `L105`, `L1028`, `L1569`, `L4238` | C018, C019, C024 |
| 109 | Harlow & Jafferis (2020) · JT Hilbert space and Hamiltonian; factorization problem | [PDF](cited/R109-1804.01081v2.pdf) | `L101`, `L367`, `L3159` | C015, C044 |
| 110 | Harlow & Wu (2020) · covariant phase space with boundaries; surface charges make frame variables edge modes | [PDF](cited/R110-1906.08616v4.pdf) | `L418`, `L825`, `L847` | C007, C013 |
| 111 | Hartle & Hawking (1976) · Hartle-Hawking amplitude | Citation only | `L3190` | C044 |
| 113 | Hawking (1968) · Hawking mass bounds the energy carried by radiation | Citation only | `L2313` | C037 |
| 115 | Hayward (1994) · cross-focusing equation; trapping depends on the exterior | [PDF](cited/R115-gr-qc-9303006v3.pdf) | `L919`, `L2665`, `L4013`, `L4826` | C012, C037 |
| 116 | Hollands & Wald (2001) · local subtraction of the vacuum singularity; contact terms | [PDF](cited/R116-gr-qc-0103074v2.pdf) | `L4272`, `L4710` | C020, C032 |
| 117 | Hollands & Wald (2005) · Schwinger-Dyson equations and contact terms for time-ordered products | [PDF](cited/R117-gr-qc-0404074v2.pdf) | `L1046`, `L1066`, `L4252`, `L4272` | C020 |
| 118 | Hopfmüller & Freidel (2017) · shear is conjugate to the conformal metric | [PDF](cited/R118-1611.03096v2.pdf) | `L777` | C007 |
| 119 | Hopfmüller & Freidel (2018) · Damour-Navier-Stokes and Raychaudhuri constraints; charge of reparametrizations | [PDF](cited/R119-1802.06135v1.pdf) | `L919`, `L3767`, `L3776`, `L4826` | C012, C037 |
| 120 | Iliesiu et al. (2019) · first-order JT action | [PDF](cited/R120-1905.02726v1.pdf) | `L158` | C003 |
| 123 | Iyer & Wald (1994) · Noether charge; Hamiltonian as surface charge | [PDF](cited/R123-gr-qc-9403028v1.pdf) | `L97`, `L860` | C013 |
| 127 | Jubb et al. (2016) · boundary and corner terms cancelling the connection variation | [PDF](cited/R127-1612.00149v2.pdf) | `L568`, `L3584` | C007 |
| 128 | Kadison & Singer (1959) · extending a pure state from a subalgebra | [PDF](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-kadison/1950s/1959_Extensions%20of%20Pure%20States.pdf) | `L1569` | C023 |
| 129 | Kato (1995) · defining the clock operator by a closed quadratic form | Citation only | `L2103` | C028 |
| 134 | Lehner et al. (2016) · null boundary action; only the inaffinity enters | [PDF](cited/R134-1609.00207v1.pdf) | `L568`, `L3584` | C007 |
| 135 | Louko & Whiting (1995) · Hamiltonian thermodynamics with a wall | [PDF](cited/R135-gr-qc-9411017v2.pdf) | `L3190` | C044 |
| 140 | McNamara & Wang (2026) · algebraic criterion for ER=EPR, realized in section 5.7 | [PDF](cited/R140-2607.01322v1.pdf) | `L124` | C044 |
| 141 | Moncrief (1974) · odd-parity quadrupole perturbation of Schwarzschild | Citation only | `L3190` | C044 |
| 142 | Moyal (1949) · Weyl ordering, Moyal product and Wigner function | Citation only | `L1221`, `L2174`, `L3356`, `L4272` | C020, C029, C046 |
| 143 | Parattu et al. (2016) · inaffinity and expansion on a null boundary from the inverse tetrad | [PDF](cited/R143-1501.01053v2.pdf) | `L538` | C007 |
| 146 | Penrose (1972) · causal-structure argument for ending generators on caps before they focus | Citation only | `L416`, `L680` | C016 |
| 148 | Plebański (1977) · Plebanski action: constrained BF theory, the starting action | Citation only | `L103`, `L449` | C002 |
| 149 | Reall (2024) · Theorem 2.6 applied to bound the mass increase | [PDF](cited/R149-2410.11956v2.pdf) | `L4834`, `L4839` | C037 |
| 150 | Regge & Teitelboim (1974) · on shell the Hamiltonian is a surface charge | Citation only | `L97`, `L825`, `L847` | C013 |
| 151 | Reisenberger (2008) · Poisson brackets of freely specifiable null data; nonzero bracket along one generator | [PDF](cited/R151-0712.2541v4.pdf) | `L99`, `L769`, `L3658`, `L3809`, `L3828` | C007, C010 |
| 152 | Reisenberger (2013) · symplectic form in free null data; shear reduces expansion via Raychaudhuri | [PDF](cited/R152-1211.3880v1.pdf) | `L99`, `L414`, `L577`, `L648`, `L680`, `L3658`, `L4695` | C006, C007, C032 |
| 154 | Rendall (1990) · characteristic data on two intersecting null surfaces fixes a unique local solution | Citation only | `L602`, `L680`, `L937` | C005 |
| 159 | Senjanović (1976) · path-integral measure with second-class constraints | Citation only | `L4615` | C054 |
| 160 | Speranza (2018) · how pulled-back fields change when the boundary embedding varies | [PDF](cited/R160-1706.05061v2.pdf) | `L95`, `L779`, `L791`, `L3373`, `L4167` | C007, C049 |
| 162 | Wald (1994) · no preferred vacuum in curved spacetime | Citation only | `L105`, `L4710` | C032 |
| 166 | Wieland (2021) · conformal metrics of unit determinant form the hyperbolic plane | [PDF](cited/R166-2104.05803v1.pdf) | `L1223` | C028 |

## Reading the records

The [reader settings](reading/reader.json) specify the source versions, authors and group positions. The Bench compiler checks the source hashes and each claim’s TeX passage before constructing the project view. The paper sources stay separate from the project’s contribution ledger.

## Third-party editions

Each paper retains its original terms, separate from the repository’s Apache license. The list below identifies the Creative Commons editions. The [source inventory](licenses.json) records the original terms for all editions. Reference 166 is provided for noncommercial research under CC BY-NC-SA 4.0. The TeX files are byte-for-byte copies of the entries identified in [papers.json](papers.json). The links give the authors’ original arXiv editions and the terms for each one.

* A. M. Silva · Renormalizing the gravitational clock of a causal diamond in linearized gravity · [2611.36695v1](https://arxiv.org/abs/2611.36695v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* Christopher J. Mogni · Comment on "An algebraic quantization of gravity from the null cone" · [2611.40520v1](https://arxiv.org/abs/2611.40520v1) · [CC Zero](https://creativecommons.org/publicdomain/zero/1.0/)
* Hang-Ming Zhang, Lei-Hua Liu · Probing Black Hole Area Quantization with Horizon Shear Correlations and Krylov Dynamics · [2612.07567v2](https://arxiv.org/abs/2612.07567v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [12] D. Bak, C. Kim, and S. Yi (2023) Quantization of Jackiw-Teitelboim gravity with a massless scalar. JHEP 05, pp. 045. · [2303.05057v2](https://arxiv.org/abs/2303.05057v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [16] F. Bastianelli, R. Bonezzi, and M. Melis (2022) Gauge-invariant coefficients in perturbative quantum gravity. Eur. Phys. J. C 82, pp. 1139. · [2206.13287v1](https://arxiv.org/abs/2206.13287v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [34] S. Carrozza, S. Eccles, and P. A. Höhn (2024) Edge modes as dynamical frames: charges from post-selection in generally covariant theories. SciPost Phys. 17, pp. 048. · [2205.00913v2](https://arxiv.org/abs/2205.00913v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [40] A. S. Cattaneo, P. Mnev, and K. Wernli (2022) Constrained systems, generalized Hamilton-Jacobi actions, and quantization. J. Geom. Mech. 14 (2), pp. 179–272. · [2012.13270v3](https://arxiv.org/abs/2012.13270v3) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [57] L. Ciambelli, L. Freidel, and R. G. Leigh (2026) The Phase Space of Gravity on Null Hypersurfaces. · [2608.14449v2](https://arxiv.org/abs/2608.14449v2) · [CC Zero](https://creativecommons.org/publicdomain/zero/1.0/)
* [58] L. Ciambelli, L. Freidel, and R. G. Leigh (2024) Null Raychaudhuri: canonical structure and the dressing time. JHEP 01, pp. 166. · [2309.03932v3](https://arxiv.org/abs/2309.03932v3) · [CC Zero](https://creativecommons.org/publicdomain/zero/1.0/)
* [100] L. Freidel (2021) A canonical bracket for open gravitational system. · [2111.14747v1](https://arxiv.org/abs/2111.14747v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [149] H. S. Reall (2024) Third law of black hole mechanics for supersymmetric black holes and a quasilocal mass-charge inequality. Phys. Rev. D 110, pp. 124059. · [2410.11956v2](https://arxiv.org/abs/2410.11956v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* [166] W. Wieland (2021) Gravitational SL(2, $\mathbb{R}$ ) algebra on the light cone. JHEP 07, pp. 057. · [2104.05803v1](https://arxiv.org/abs/2104.05803v1) · [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/)
