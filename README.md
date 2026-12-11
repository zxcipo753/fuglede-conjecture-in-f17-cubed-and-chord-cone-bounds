# Fuglede's conjecture in $\mathbb F_{17}^3$ and polar bounds for chord cones over prime fields

Qian Peng and Peiwei Wu. Correspondence to Qian Peng at qianpeng@student.unimelb.edu.au.

A nonempty subset of $\mathbb F_{17}^3$ is spectral exactly when it tiles by translations. Its cardinality is then 1, 17, 289 or 4913. The proof accounts for all fifteen intermediate multipliers. At size 68 a four-term progression forces at least 95 balanced normals, while the incidence inequalities allow at most 92. At size 34 two integer inequalities exclude the remaining range.

For a spectral pair of size $kp$ in prime three-space, a homogeneous chord equation of degree $1\le b<p$ and an affine equation of least degree $s$ satisfy $b\ge k+2$, $2s-1\le b$ and $kp\le bs(b-s+1)$. The paper also bounds curve intersections, plane sections at multiplier two, and spectral subsets of ruled surfaces. The finite classification over $\mathbb F_{19}$ covers every affine quadric. The unrestricted conjecture over that field and the all-prime multiplier-two problem remain open.

[Read the manuscript (PDF)](fuglede_f17_and_chord_cone_bounds.pdf) or [open the LaTeX source](paper/main.tex). The [bibliography](paper/references.bib) includes the preceding results of de Launey, Pullagurla, Wu and Peng, and Peng and Wu used in the cardinality accounting.

## Reproducing the finite calculations

Run the commands below from the repository root with Python 3.8 or later and a C11-capable Clang on the executable search path. The suite uses the Python standard library. It builds the eight C programs in a temporary directory and removes the binaries and intermediate catalogues when the run finishes.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py
OMP_NUM_THREADS=1 python3 -W error -I -B -O verification/verify_all.py
```

The [verification program](verification/verify_all.py) prints the finite profile, orbit, pencil and clique counts, the interval maxima, and the exceptional small-prime center records. A failed arithmetic test or a clique reaching an excluded target terminates the run with a nonzero status. All arithmetic decisions use integers, finite-field elements or exact rational numbers. The two runs produce the same transcript. Its SHA-256 digest is `5806011688d66e63f1b2470b94aee5bd849855bef9ed716981c792989bf08623`.

| Calculation | Implementation |
| --- | --- |
| Polynomial occupancy profiles, minimum residue masses and the degree-eight energy inventory | [Profile scan](verification/profile_scan.c) and [residue bounds](verification/residue_bounds.c) |
| Character inversion at size 34 | [Character profiles](verification/character_profiles.c) |
| Projective orbits and planar arcs | [Planar orbits](verification/planar_orbits.c) |
| Compatibility of profiles on a common pencil | [Pencil equations](verification/pencil_syzygies.c) |
| Split-discriminant clique bounds | [Prime-field clique search](verification/split_cliques.c) and [raw quadric searches at 17 and 19](verification/exact_quadrics_f17_f19.c) |
| Elliptic quadric at multiplier two, including root labels | [Constrained clique search](verification/exact_qdelta_k2.c) |

The global Fourier, polar, intersection and incidence arguments are given in the paper. The finite examples exercise selected identities in those proofs. The finite exclusions use complete enumerations under the normalizations described in the corresponding sections.

## Building and citing the paper

```sh
tectonic -X compile --keep-logs paper/main.tex
```

The build writes `paper/main.pdf`. The distributed PDF is at the repository root. Citation metadata are provided in [CITATION.cff](CITATION.cff). The manuscript and its companion programs are distributed under the [Creative Commons Attribution 4.0 International license](LICENSE).

