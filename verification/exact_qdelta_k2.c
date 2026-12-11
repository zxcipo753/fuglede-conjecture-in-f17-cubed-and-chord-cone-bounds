#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Exhaustive search for admissible cliques on the elliptic quadric at multiplier two. */

typedef struct {
    int p, nV, nW, L, plane_cap;
    int *a, *b, *c;
    uint64_t *adj;
    int is_sq[64], sqt[64], inv[64];
    int brk2[64][64]; /* [u, v]^2 mod p */
    /* Precomputed roots of (v - 0) and (v - UV) */
    unsigned char r1_0[2048], r2_0[2048], r1_1[2048], r2_1[2048];
    /* Precomputed roots of (vi - vj) for adjacent pairs */
    unsigned char *pair_r1, *pair_r2; /* nV * nV */
} Graph;

static inline int modp(int x, int p) {
    int r = x % p;
    return r < 0 ? r + p : r;
}
static int powmod(int a, int e, int p) {
    int r = 1;
    a = modp(a, p);
    while (e > 0) {
        if (e & 1)
            r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static inline void roots_of(const Graph *G, int da, int db, int dc, int *r1, int *r2) {
    int p = G->p;
    da = modp(da, p);
    db = modp(db, p);
    dc = modp(dc, p);
    if (da == 0) {
        *r1 = p;
        *r2 = modp(-dc * G->inv[db], p);
    } else {
        int disc = modp(db * db - 4 * da * dc, p);
        int s = G->sqt[disc];
        int i2a = G->inv[(2 * da) % p];
        *r1 = modp((-db + s) * i2a, p);
        *r2 = modp((-db - s) * i2a, p);
    }
}

static void build_graph(Graph *G, int p) {
    memset(G, 0, sizeof(*G));
    G->p = p;
    G->L = p + 1;
    G->plane_cap = p - 1 - (p / 3);
    for (int i = 0; i < p; i++)
        G->sqt[i] = -1;
    for (int i = 0; i < p; i++)
        G->sqt[(i * i) % p] = i;
    for (int i = 1; i < p; i++) {
        G->is_sq[(i * i) % p] = 1;
        G->inv[i] = powmod(i, p - 2, p);
    }

    for (int u = 0; u < G->L; u++) {
        int u0 = (u == p) ? 1 : u, u1 = (u == p) ? 0 : 1;
        for (int v = 0; v < G->L; v++) {
            int v0 = (v == p) ? 1 : v, v1 = (v == p) ? 0 : 1;
            int b = modp(u0 * v1 - u1 * v0, p);
            G->brk2[u][v] = (b * b) % p;
        }
    }

    int cap = p * p * p / 2 + 100;
    G->a = (int *)malloc(sizeof(int) * (size_t)cap);
    G->b = (int *)malloc(sizeof(int) * (size_t)cap);
    G->c = (int *)malloc(sizeof(int) * (size_t)cap);

    int nV = 0;
    for (int a = 0; a < p; a++)
        for (int b = 0; b < p; b++)
            for (int c = 0; c < p; c++) {
                if (a == 0 && c == 0)
                    continue; /* collinear with 0, UV */
                if (!G->is_sq[modp(b * b - 4 * a * c, p)])
                    continue;
                if (!G->is_sq[modp((b - 1) * (b - 1) - 4 * a * c, p)])
                    continue;
                G->a[nV] = a;
                G->b[nV] = b;
                G->c[nV] = c;
                int r1, r2;
                roots_of(G, a, b, c, &r1, &r2);
                G->r1_0[nV] = (unsigned char)r1;
                G->r2_0[nV] = (unsigned char)r2;
                roots_of(G, a, b - 1, c, &r1, &r2);
                G->r1_1[nV] = (unsigned char)r1;
                G->r2_1[nV] = (unsigned char)r2;
                nV++;
            }
    G->nV = nV;
    G->nW = (nV + 63) / 64;
    G->adj = (uint64_t *)calloc((size_t)nV * (size_t)G->nW, sizeof(uint64_t));
    G->pair_r1 = (unsigned char *)calloc((size_t)nV * (size_t)nV, 1);
    G->pair_r2 = (unsigned char *)calloc((size_t)nV * (size_t)nV, 1);

    for (int i = 0; i < nV; i++) {
        int ai = G->a[i], bi = G->b[i], ci = G->c[i];
        uint64_t *row = G->adj + (size_t)i * (size_t)G->nW;
        for (int j = i + 1; j < nV; j++) {
            int da = ai - G->a[j], db = bi - G->b[j], dc = ci - G->c[j];
            if (G->is_sq[modp(db * db - 4 * da * dc, p)]) {
                row[j >> 6] |= (1ULL << (j & 63));
                G->adj[(size_t)j * (size_t)G->nW + (size_t)(i >> 6)] |= (1ULL << (i & 63));
                int r1, r2;
                roots_of(G, da, db, dc, &r1, &r2);
                G->pair_r1[i * nV + j] = G->pair_r1[j * nV + i] = (unsigned char)r1;
                G->pair_r2[i * nV + j] = G->pair_r2[j * nV + i] = (unsigned char)r2;
            }
        }
    }
}

/* Exact spanning-tree all-cycle product test on root adjacency radj[0..L-1] */
static int tree_label_test(const Graph *G, const uint64_t *radj) {
    int p = G->p, L = G->L;
    int vis[64], par[64], bval[64], queue[64];
    memset(vis, 0, sizeof(int) * (size_t)L);

    for (int start = 0; start < L; start++) {
        if (vis[start] || radj[start] == 0)
            continue;
        int head = 0, tail = 0;
        vis[start] = 1;
        par[start] = 0; /* even depth */
        bval[start] = 1;
        queue[tail++] = start;
        int sigma = -1; /* unset */

        while (head < tail) {
            int u = queue[head++];
            uint64_t m = radj[u];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= m - 1;
                int w = G->brk2[u][v];
                if (!vis[v]) {
                    vis[v] = 1;
                    par[v] = par[u] ^ 1;
                    bval[v] = (w * G->inv[bval[u]]) % p;
                    queue[tail++] = v;
                } else {
                    if (par[u] != par[v]) {
                        if ((bval[u] * bval[v]) % p != w)
                            return 0;
                    } else if (par[u] == 0) {
                        int s = (w * G->inv[(bval[u] * bval[v]) % p]) % p;
                        if (sigma == -1)
                            sigma = s;
                        else if (sigma != s)
                            return 0;
                    } else {
                        int s = ((bval[u] * bval[v]) % p * G->inv[w]) % p;
                        if (sigma == -1)
                            sigma = s;
                        else if (sigma != s)
                            return 0;
                    }
                }
            }
        }
    }
    return 1;
}

/* Test adding vertex v to chosen[0..nc-1] (indices in G, in addition to 0 and UV) */
static int try_add_vertex(const Graph *G, int v, const int *chosen, int nc, const uint64_t *radj,
                          uint64_t *new_radj) {
    int p = G->p, L = G->L, nV = G->nV;
    int va = G->a[v], vb = G->b[v], vc = G->c[v];

    /* Check no 3 collinear with {0, UV, chosen[0..nc-1]} */
    int pts[40][3];
    pts[0][0] = 0;
    pts[0][1] = 0;
    pts[0][2] = 0;
    pts[1][0] = 0;
    pts[1][1] = 1;
    pts[1][2] = 0;
    for (int i = 0; i < nc; i++) {
        pts[i + 2][0] = G->a[chosen[i]];
        pts[i + 2][1] = G->b[chosen[i]];
        pts[i + 2][2] = G->c[chosen[i]];
    }
    int np = nc + 2;
    for (int i = 0; i < np; i++) {
        int da = modp(va - pts[i][0], p);
        int db = modp(vb - pts[i][1], p);
        int dc = modp(vc - pts[i][2], p);
        for (int j = i + 1; j < np; j++) {
            int ea = modp(pts[j][0] - pts[i][0], p);
            int eb = modp(pts[j][1] - pts[i][1], p);
            int ec = modp(pts[j][2] - pts[i][2], p);
            if ((da * eb - db * ea) % p == 0 && (da * ec - dc * ea) % p == 0 &&
                (db * ec - dc * eb) % p == 0)
                return 0;
        }
    }

    /* Update forced root graph */
    memcpy(new_radj, radj, sizeof(uint64_t) * (size_t)L);
    int r1 = G->r1_0[v], r2 = G->r2_0[v];
    new_radj[r1] |= (1ULL << r2);
    new_radj[r2] |= (1ULL << r1);
    r1 = G->r1_1[v];
    r2 = G->r2_1[v];
    new_radj[r1] |= (1ULL << r2);
    new_radj[r2] |= (1ULL << r1);
    for (int i = 0; i < nc; i++) {
        int u = chosen[i];
        r1 = G->pair_r1[v * nV + u];
        r2 = G->pair_r2[v * nV + u];
        new_radj[r1] |= (1ULL << r2);
        new_radj[r2] |= (1ULL << r1);
    }

    /* The neighbors of a root index distinct directions in one projective pencil. */
    for (int u = 0; u < L; u++) {
        if (__builtin_popcountll(new_radj[u]) > G->plane_cap)
            return 0;
    }

    /* Exact spanning-tree all-cycle test. */
    return tree_label_test(G, new_radj);
}

/* At each anchor the other 2p-1 vertices must supply two roots apiece. */
static int check_fiber_upper(const Graph *G, const int *chosen, int nc, const int *valid, int nv) {
    int p = G->p, L = G->L, pcap = G->plane_cap;
    int c0[64], c1[64];
    memset(c0, 0, sizeof(int) * (size_t)L);
    memset(c1, 0, sizeof(int) * (size_t)L);
    /* UV agrees with 0 at 0 and p; 0 agrees with UV at 0 and p */
    c0[0]++;
    c0[p]++;
    c1[0]++;
    c1[p]++;
    for (int i = 0; i < nc; i++) {
        int v = chosen[i];
        c0[G->r1_0[v]]++;
        c0[G->r2_0[v]]++;
        c1[G->r1_1[v]]++;
        c1[G->r2_1[v]]++;
    }
    for (int i = 0; i < nv; i++) {
        int v = valid[i];
        c0[G->r1_0[v]]++;
        c0[G->r2_0[v]]++;
        c1[G->r1_1[v]]++;
        c1[G->r2_1[v]]++;
    }
    int s0 = 0, s1 = 0, cap1 = pcap - 1;
    for (int u = 0; u < L; u++) {
        s0 += (c0[u] < cap1) ? c0[u] : cap1;
        s1 += (c1[u] < cap1) ? c1[u] : cap1;
    }
    if (s0 < 4 * p - 2 || s1 < 4 * p - 2)
        return 0;
    return 1;
}

typedef struct {
    const Graph *G;
    int target;
    int start_orb, end_orb;
    const int *orb_rep;
    const uint64_t *orb_mask_from; /* bitmask of vertices in orbits >= t */
    long long calls;
    int max_found;
    int hit;
} SearchState;

static void search_clique(SearchState *W, const uint64_t *cand, int *chosen, int nc,
                          const uint64_t *radj) {
    const Graph *G = W->G;
    int np = nc + 2;
    if (np > W->max_found)
        W->max_found = np;
    if (np >= W->target) {
        W->hit = 1;
        return;
    }
    W->calls++;

    int nW = G->nW;
    int need = W->target - np;

    /* Filter candidates by exact try_add_vertex (line cap + deg cap + spanning-tree all-cycle test)
     */
    int valid[2048], nv = 0;
    uint64_t fcand[32];
    memset(fcand, 0, sizeof(uint64_t) * (size_t)nW);
    uint64_t tmp_r[64];
    for (int w = 0; w < nW; w++) {
        uint64_t m = cand[w];
        while (m) {
            int b = __builtin_ctzll(m);
            int v = (w << 6) + b;
            m &= m - 1;
            if (try_add_vertex(G, v, chosen, nc, radj, tmp_r)) {
                valid[nv++] = v;
                fcand[w] |= (1ULL << b);
            }
        }
    }
    if (nv < need)
        return;
    if (!check_fiber_upper(G, chosen, nc, valid, nv))
        return;

    /* Greedy coloring bound on fcand */
    int ord_v[2048], ord_c[2048], n_ord = 0;
    uint64_t uncol[32], avail[32];
    memcpy(uncol, fcand, sizeof(uint64_t) * (size_t)nW);
    int col = 0;
    while (1) {
        int any = 0;
        for (int w = 0; w < nW; w++) {
            avail[w] = uncol[w];
            if (avail[w])
                any = 1;
        }
        if (!any)
            break;
        col++;
        for (int w = 0; w < nW; w++) {
            while (avail[w]) {
                int b = __builtin_ctzll(avail[w]);
                int v = (w << 6) + b;
                ord_v[n_ord] = v;
                ord_c[n_ord] = col;
                n_ord++;
                uint64_t bit = 1ULL << b;
                uncol[w] ^= bit;
                avail[w] ^= bit;
                const uint64_t *row = G->adj + (size_t)v * (size_t)nW;
                for (int ww = w; ww < nW; ww++)
                    avail[ww] &= ~row[ww];
            }
        }
    }

    uint64_t cur[32], nxt[32];
    memcpy(cur, fcand, sizeof(uint64_t) * (size_t)nW);
    for (int i = n_ord - 1; i >= 0; i--) {
        if (ord_c[i] < need)
            break;
        int v = ord_v[i];
        uint64_t next_r[64];
        if (!try_add_vertex(G, v, chosen, nc, radj, next_r)) {
            cur[v >> 6] &= ~(1ULL << (v & 63));
            continue;
        }
        chosen[nc] = v;
        const uint64_t *row = G->adj + (size_t)v * (size_t)nW;
        for (int w = 0; w < nW; w++)
            nxt[w] = cur[w] & row[w];
        search_clique(W, nxt, chosen, nc + 1, next_r);
        if (W->hit)
            return;
        cur[v >> 6] &= ~(1ULL << (v & 63));
    }
}

static void search_orbits(SearchState *W) {
    const Graph *G = W->G;
    int nW = G->nW, p = G->p;

    for (int t = W->start_orb; t < W->end_orb && !W->hit; t++) {
        int r = W->orb_rep[t];
        int chosen[64];
        chosen[0] = r;
        uint64_t radj[64];
        memset(radj, 0, sizeof(radj));
        radj[0] |= (1ULL << p);
        radj[p] |= (1ULL << 0);
        uint64_t next_r[64];
        if (!try_add_vertex(G, r, chosen, 0, radj, next_r))
            continue;

        /* Allowed remaining vertices: adjacent to r AND in orbits >= t (and != r) */
        uint64_t cand[32];
        const uint64_t *row = G->adj + (size_t)r * (size_t)nW;
        const uint64_t *omask = W->orb_mask_from + (size_t)t * (size_t)nW;
        for (int w = 0; w < nW; w++)
            cand[w] = row[w] & omask[w];
        cand[r >> 6] &= ~(1ULL << (r & 63));
        search_clique(W, cand, chosen, 1, next_r);
    }
}

static void run_prime(int p) {
    Graph G;
    build_graph(&G, p);

    /* Compute orbits of Aut({0, UV}) on V:
     * (a,b,c) -> (lam*a, b, lam^{-1}*c), swap (c,b,a), flip (-a, 1-b, -c)
     */
    int *vid_map = (int *)malloc(sizeof(int) * (size_t)(p * p * p));
    for (int i = 0; i < p * p * p; i++)
        vid_map[i] = -1;
    for (int i = 0; i < G.nV; i++)
        vid_map[(G.a[i] * p + G.b[i]) * p + G.c[i]] = i;

    int *orb_id = (int *)malloc(sizeof(int) * (size_t)G.nV);
    for (int i = 0; i < G.nV; i++)
        orb_id[i] = -1;
    int orb_rep[256], nOrb = 0;

    for (int i = 0; i < G.nV; i++) {
        if (orb_id[i] != -1)
            continue;
        orb_rep[nOrb] = i;
        int a0 = G.a[i], b0 = G.b[i], c0 = G.c[i];
        for (int lam = 1; lam < p; lam++) {
            int ilam = G.inv[lam];
            for (int sw = 0; sw < 2; sw++) {
                for (int fl = 0; fl < 2; fl++) {
                    int a = sw ? c0 : a0;
                    int b = b0;
                    int c = sw ? a0 : c0;
                    a = (lam * a) % p;
                    c = (ilam * c) % p;
                    if (fl) {
                        a = modp(-a, p);
                        b = modp(1 - b, p);
                        c = modp(-c, p);
                    }
                    int id = vid_map[(a * p + b) * p + c];
                    if (id >= 0)
                        orb_id[id] = nOrb;
                }
            }
        }
        nOrb++;
    }

    /* Precompute orb_mask_from[t]: vertices with orb_id >= t */
    uint64_t *orb_mask_from = (uint64_t *)calloc((size_t)nOrb * (size_t)G.nW, sizeof(uint64_t));
    for (int t = 0; t < nOrb; t++) {
        uint64_t *m = orb_mask_from + (size_t)t * (size_t)G.nW;
        for (int i = 0; i < G.nV; i++)
            if (orb_id[i] >= t)
                m[i >> 6] |= (1ULL << (i & 63));
    }

    SearchState search = {.G = &G,
                          .target = 2 * p,
                          .start_orb = 0,
                          .end_orb = nOrb,
                          .orb_rep = orb_rep,
                          .orb_mask_from = orb_mask_from,
                          .calls = 0,
                          .max_found = 2,
                          .hit = 0};
    search_orbits(&search);
    if (search.hit) {
        fprintf(stderr, "Admissible target reached at p=%d\n", p);
        exit(EXIT_FAILURE);
    }
    printf("%d %d %d %d %d %lld %d\n", p, 2 * p, G.nV, nOrb, G.plane_cap, search.calls,
           search.max_found);

    free(vid_map);
    free(orb_id);
    free(orb_mask_from);
    free(G.a);
    free(G.b);
    free(G.c);
    free(G.adj);
    free(G.pair_r1);
    free(G.pair_r2);
}

int main(void) {
    run_prime(11);
    run_prime(13);
    run_prime(17);
    run_prime(19);
    return 0;
}
