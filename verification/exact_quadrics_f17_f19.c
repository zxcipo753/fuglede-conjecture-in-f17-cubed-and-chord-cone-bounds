#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Raw split-discriminant clique bounds. A target clique makes the certificate fail. */

typedef struct {
    int p, nV, nW, L, plane_cap;
    int *a, *b, *c;
    uint64_t *adj;
    int is_sq[64], sqt[64], inv[64];
    int brk2[64][64];
    unsigned char *r1_0, *r2_0, *r1_1, *r2_1;
    unsigned char *pair_r1, *pair_r2;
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

static void build_graph(Graph *G, int p, int exclude_uv_line) {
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
    G->r1_0 = (unsigned char *)malloc((size_t)cap);
    G->r2_0 = (unsigned char *)malloc((size_t)cap);
    G->r1_1 = (unsigned char *)malloc((size_t)cap);
    G->r2_1 = (unsigned char *)malloc((size_t)cap);

    int nV = 0;
    for (int a = 0; a < p; a++)
        for (int b = 0; b < p; b++)
            for (int c = 0; c < p; c++) {
                if (exclude_uv_line && a == 0 && c == 0)
                    continue;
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

static void free_graph(Graph *G) {
    free(G->a);
    free(G->b);
    free(G->c);
    free(G->r1_0);
    free(G->r2_0);
    free(G->r1_1);
    free(G->r2_1);
    free(G->adj);
    free(G->pair_r1);
    free(G->pair_r2);
}

/* Raw clique check (no spectral pruning) with Aut({0,UV}) symmetry breaking */
static long long raw_calls = 0;
static int raw_hit = 0;
static int raw_max = 0;

static void raw_dfs(const Graph *G, const uint64_t *cand, int depth, int target) {
    if (depth > raw_max)
        raw_max = depth;
    if (depth >= target) {
        raw_hit = 1;
        return;
    }
    raw_calls++;
    int nW = G->nW, need = target - depth;
    int cnt = 0;
    for (int w = 0; w < nW; w++)
        cnt += __builtin_popcountll(cand[w]);
    if (cnt < need)
        return;

    int ord_v[2000], ord_c[2000], n_ord = 0;
    uint64_t uncol[40], avail[40];
    memcpy(uncol, cand, sizeof(uint64_t) * (size_t)nW);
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
    uint64_t cur[40], nxt[40];
    memcpy(cur, cand, sizeof(uint64_t) * (size_t)nW);
    for (int i = n_ord - 1; i >= 0; i--) {
        if (ord_c[i] < need)
            break;
        int v = ord_v[i];
        const uint64_t *row = G->adj + (size_t)v * (size_t)nW;
        for (int w = 0; w < nW; w++)
            nxt[w] = cur[w] & row[w];
        raw_dfs(G, nxt, depth + 1, target);
        if (raw_hit)
            return;
        cur[v >> 6] &= ~(1ULL << (v & 63));
    }
}

static void check_raw_upper(int p, int target) {
    Graph G;
    build_graph(&G, p, 0);
    int *vid = (int *)malloc(sizeof(int) * (size_t)(p * p * p));
    for (int i = 0; i < p * p * p; i++)
        vid[i] = -1;
    for (int i = 0; i < G.nV; i++)
        vid[(G.a[i] * p + G.b[i]) * p + G.c[i]] = i;

    int *oid = (int *)malloc(sizeof(int) * (size_t)G.nV);
    for (int i = 0; i < G.nV; i++)
        oid[i] = -1;
    int orep[256], nOrb = 0;
    for (int i = 0; i < G.nV; i++) {
        if (oid[i] != -1)
            continue;
        orep[nOrb] = i;
        int a0 = G.a[i], b0 = G.b[i], c0 = G.c[i];
        for (int lam = 1; lam < p; lam++) {
            int ilam = G.inv[lam];
            for (int sw = 0; sw < 2; sw++)
                for (int fl = 0; fl < 2; fl++) {
                    int a = sw ? c0 : a0, b = b0, c = sw ? a0 : c0;
                    a = (lam * a) % p;
                    c = (ilam * c) % p;
                    if (fl) {
                        a = modp(-a, p);
                        b = modp(1 - b, p);
                        c = modp(-c, p);
                    }
                    int id = vid[(a * p + b) * p + c];
                    if (id >= 0)
                        oid[id] = nOrb;
                }
        }
        nOrb++;
    }
    raw_calls = 0;
    raw_hit = 0;
    raw_max = 2;
    for (int t = 0; t < nOrb && !raw_hit; t++) {
        int r = orep[t];
        uint64_t cand[40];
        memset(cand, 0, sizeof(uint64_t) * (size_t)G.nW);
        const uint64_t *row = G.adj + (size_t)r * (size_t)G.nW;
        for (int i = 0; i < G.nV; i++)
            if (oid[i] >= t && i != r && (row[i >> 6] & (1ULL << (i & 63))))
                cand[i >> 6] |= (1ULL << (i & 63));
        raw_dfs(&G, cand, 3, target);
    }
    if (raw_hit) {
        fprintf(stderr, "Raw target reached at p=%d, target=%d\n", p, target);
        exit(EXIT_FAILURE);
    }
    printf("%d %d %d %d %lld %d\n", p, target, G.nV, nOrb, raw_calls, raw_max);
    free(vid);
    free(oid);
    free_graph(&G);
}

int main(void) {
    check_raw_upper(17, 68);
    check_raw_upper(17, 51);
    check_raw_upper(19, 57);
    check_raw_upper(19, 76);
    return 0;
}
