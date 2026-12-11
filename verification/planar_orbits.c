/* Projective direction-set orbits and exact planar maxima, extending the local cap-four search. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define P 17
#define DIRS 18
#define MAXV 289
#define WORDS 5 // 5 * 64 = 320 >= 289

typedef struct {
    uint64_t w[WORDS];
} Bitset;

static int inv[P];
static uint8_t pgl[4896][DIRS];
static int npgl = 0;

static inline int dir_of(int dx, int dy) {
    dx %= P;
    if (dx < 0)
        dx += P;
    dy %= P;
    if (dy < 0)
        dy += P;
    if (dx == 0)
        return 17;
    return (dy * inv[dx]) % P;
}

static inline int line_idx(int x, int y, int u) {
    if (u == 17)
        return 17 * 17 + x;
    int t = (y - u * x) % P;
    if (t < 0)
        t += P;
    return 17 * u + t;
}

static void build_pgl(void) {
    for (int i = 1; i < P; i++)
        for (int j = 1; j < P; j++)
            if ((i * j) % P == 1)
                inv[i] = j;
    for (int a = 0; a <= 1; a++) {
        for (int b = 0; b < P; b++) {
            if (a == 0 && b != 1)
                continue;
            for (int c = 0; c < P; c++) {
                for (int d = 0; d < P; d++) {
                    if ((a * d - b * c) % P == 0)
                        continue;
                    for (int u = 0; u < DIRS; u++) {
                        int x = (u < 17) ? 1 : 0;
                        int y = (u < 17) ? u : 1;
                        int nx = (a * x + b * y) % P;
                        int ny = (c * x + d * y) % P;
                        pgl[npgl][u] = (nx == 0) ? 17 : (uint8_t)((ny * inv[nx]) % P);
                    }
                    npgl++;
                }
            }
        }
    }
}

static int nv;
static int vx[MAXV], vy[MAXV];
static Bitset adj[MAXV];
static int v_lines[MAXV][DIRS];
static Bitset l_vbits[DIRS * P];
static int l_cnt[DIRS * P];
static int best_sz;
static int LINE_CAP = 4;

static inline int bs_pop(const Bitset *b) {
    int s = 0;
    for (int i = 0; i < WORDS; i++)
        s += __builtin_popcountll(b->w[i]);
    return s;
}
static inline int bs_first(const Bitset *b) {
    for (int i = 0; i < WORDS; i++)
        if (b->w[i])
            return i * 64 + __builtin_ctzll(b->w[i]);
    return -1;
}

static void dfs(Bitset cand, int depth) {
    if (depth > best_sz)
        best_sz = depth;
    if (depth + bs_pop(&cand) <= best_sz)
        return;

    int order[MAXV], col[MAXV], n_ord = 0;
    Bitset rem = cand;
    int c = 0;
    while (1) {
        int f = bs_first(&rem);
        if (f < 0)
            break;
        c++;
        Bitset avail = rem;
        while (1) {
            int v = bs_first(&avail);
            if (v < 0)
                break;
            order[n_ord] = v;
            col[n_ord] = c;
            n_ord++;
            rem.w[v >> 6] &= ~(1ULL << (v & 63));
            avail.w[v >> 6] &= ~(1ULL << (v & 63));
            for (int i = 0; i < WORDS; i++)
                avail.w[i] &= ~adj[v].w[i];
        }
    }
    for (int idx = n_ord - 1; idx >= 0; idx--) {
        if (depth + col[idx] <= best_sz)
            break;
        int v = order[idx];
        Bitset nc;
        for (int i = 0; i < WORDS; i++)
            nc.w[i] = cand.w[i] & adj[v].w[i];
        int ok = 1;
        for (int u = 0; u < DIRS; u++) {
            int l = v_lines[v][u];
            if (l_cnt[l] >= LINE_CAP) {
                ok = 0;
                break;
            }
        }
        if (ok) {
            for (int u = 0; u < DIRS; u++) {
                int l = v_lines[v][u];
                l_cnt[l]++;
                if (l_cnt[l] == LINE_CAP) {
                    for (int i = 0; i < WORDS; i++)
                        nc.w[i] &= ~l_vbits[l].w[i];
                }
            }
            dfs(nc, depth + 1);
            for (int u = 0; u < DIRS; u++)
                l_cnt[v_lines[v][u]]--;
        }
        cand.w[v >> 6] &= ~(1ULL << (v & 63));
    }
}

static int solve_orbit(uint32_t mask, int cap) {
    LINE_CAP = cap;
    best_sz = cap; // a collinear cap-point line always exists if mask != 0
    // To break translation & dilation symmetry:
    // Every set of size > cap is noncollinear; pick the minimum allowed direction u0 occurring on a
    // chord, translate one endpoint to (0,0) and dilate the other to p1 = (1, u0) or (0, 1).
    int dirs[DIRS], nd = 0;
    for (int u = 0; u < DIRS; u++)
        if (mask & (1U << u))
            dirs[nd++] = u;

    // The stabilizer partitions the possible anchor directions.
    int used_u[DIRS] = {0};
    for (int idx_u = 0; idx_u < nd; idx_u++) {
        int u0 = dirs[idx_u];
        if (used_u[u0])
            continue;
        // mark Stab(mask) orbit of u0
        for (int g = 0; g < npgl; g++) {
            uint32_t m2 = 0;
            for (int k = 0; k < nd; k++)
                m2 |= (1U << pgl[g][dirs[k]]);
            if (m2 == mask)
                used_u[pgl[g][u0]] = 1;
        }
        int p1x = (u0 == 17) ? 0 : 1;
        int p1y = (u0 == 17) ? 1 : u0;
        // Keep the full mask when reducing by its stabilizer.
        nv = 0;
        for (int x = 0; x < P; x++) {
            for (int y = 0; y < P; y++) {
                if ((x == 0 && y == 0) || (x == p1x && y == p1y))
                    continue;
                int d0 = dir_of(x, y);
                if (!(mask & (1U << d0)))
                    continue;
                int d1 = dir_of(x - p1x, y - p1y);
                if (!(mask & (1U << d1)))
                    continue;
                vx[nv] = x;
                vy[nv] = y;
                nv++;
            }
        }
        if (2 + nv <= best_sz)
            continue;
        memset(adj, 0, sizeof(Bitset) * nv);
        for (int i = 0; i < nv; i++) {
            for (int j = i + 1; j < nv; j++) {
                if (mask & (1U << dir_of(vx[j] - vx[i], vy[j] - vy[i]))) {
                    adj[i].w[j >> 6] |= (1ULL << (j & 63));
                    adj[j].w[i >> 6] |= (1ULL << (i & 63));
                }
            }
        }
        memset(l_vbits, 0, sizeof(l_vbits));
        memset(l_cnt, 0, sizeof(l_cnt));
        for (int u = 0; u < DIRS; u++) {
            l_cnt[line_idx(0, 0, u)]++;
            l_cnt[line_idx(p1x, p1y, u)]++;
        }
        for (int i = 0; i < nv; i++) {
            for (int u = 0; u < DIRS; u++) {
                int l = line_idx(vx[i], vy[i], u);
                v_lines[i][u] = l;
                l_vbits[l].w[i >> 6] |= (1ULL << (i & 63));
            }
        }
        Bitset cand;
        memset(&cand, 0, sizeof(cand));
        for (int i = 0; i < nv; i++)
            cand.w[i >> 6] |= (1ULL << (i & 63));
        dfs(cand, 2);
    }
    return best_sz;
}

int main(void) {
    static uint8_t covered[1 << DIRS];
    build_pgl();
    if (npgl != 4896)
        return 1;
    for (uint32_t mask = 1; mask < (1U << DIRS); ++mask) {
        int q = __builtin_popcount(mask);
        if (q < 4 || q > 11 || covered[mask])
            continue;
        int orbit = 0;
        for (int g = 0; g < npgl; ++g) {
            uint32_t image = 0;
            for (int u = 0; u < DIRS; ++u)
                if (mask & (1U << u))
                    image |= 1U << pgl[g][u];
            if (!covered[image]) {
                covered[image] = 1;
                ++orbit;
            }
        }
        int arc = solve_orbit(mask, 2);
        int four = solve_orbit(mask, 4);
        printf("%d %u %d %d %d\n", q, mask, orbit, arc, four);
    }
    return ferror(stdout) ? 1 : 0;
}
