# Fuglede's conjecture in $\mathbb F_{17}^3$ and polar bounds for chord cones over prime fields

Qian Peng and Peiwei Wu (2026). *Fuglede's conjecture in $\mathbb F_{17}^3$ and polar bounds for chord cones over prime fields*. Zenodo. [https://doi.org/10.5281/zenodo.25095494](https://doi.org/10.5281/zenodo.25095494)

[Read the paper](fuglede_f17_and_chord_cone_bounds.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib) · [Verification programs](verification/)

Correspondence to Qian Peng at qianpeng@student.unimelb.edu.au.

A nonempty subset of $\mathbb F_{17}^3$ is spectral if and only if it tiles by translations. Its cardinality is then 1, 17, 289 or 4913. At size 68 a four-term arithmetic progression forces at least 95 balanced normals, whereas weighted incidences allow at most 92. At size 34 the geometry of parallel matchings and the third moment of the plane counts rule out the remaining profiles.

Let $S\subset\mathbb F_p^3$ be spectral of size $kp$, with $p$ an odd prime and $2\le k<p$. If a nonzero homogeneous form of degree $b<p$ vanishes on its chord directions and $s$ is the least degree of a nonzero polynomial vanishing on $S$, then $b\ge k+2$, $2s-1\le b$ and $kp\le bs(b-s+1)$.

## Bounds on surfaces

- On the elliptic quadric $z^2-xy=\delta$ with $\delta$ a nonsquare, both $|S|$ and the number of chord directions of its spectrum are $O(\gamma p^{4/3})$, where $\gamma=\gcd(k,p-1)$. Section 13 applies Lewko's point-line incidence theorem to the root graph.
- On $z=xy+g(x)$, Section 14.2 applies the Weil bound to a divided difference. For a polynomial of fixed degree $4\le d<p$ it gives $k=O_d(p^{3/4})$ and $|S|=O_d(p^{7/4})$. A cubic gives $k=O(\sqrt p)$.
- At $p=19$ the exclusion covers all affine quadrics. The unrestricted problem at 19 and the multiplier-two problem over arbitrary odd prime fields remain open.

## Reproducing the finite calculations

Run the commands below from the repository root with Python 3.8 or later and a C11-capable Clang on the executable search path. The suite uses the Python standard library. It builds the eight C programs in a temporary directory and removes the binaries and intermediate catalogues when the run finishes.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py
OMP_NUM_THREADS=1 python3 -W error -I -B -O verification/verify_all.py
```

The [verification program](verification/verify_all.py) prints the finite profile, orbit, pencil and clique counts, the interval maxima, and the exceptional small-prime center records. A failed arithmetic test or a clique reaching an excluded target terminates the run with a nonzero status. All arithmetic decisions use integers, finite-field elements or exact rational numbers. The reference transcript for the finite computations has SHA-256 digest `5806011688d66e63f1b2470b94aee5bd849855bef9ed716981c792989bf08623`.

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

