/* Exact clique certificate for quadratics with split, squarefree differences. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_VERTICES = 1600, WORDS = (MAX_VERTICES + 63) / 64 };
typedef struct {
    uint64_t w[WORDS];
} Bits;
typedef struct {
    int a, b, c;
} Quad;
static Bits adjacent[MAX_VERTICES];
static Quad vertices[MAX_VERTICES];
static int address[17][17][17], square[17], p, words;
static uint64_t calls;

static int residue(int a) { return (a % p + p) % p; }
static int split(int a, int b, int c) { return square[residue(b * b - 4 * a * c)]; }
static void insert(Bits *b, int v) { b->w[v / 64] |= UINT64_C(1) << (v % 64); }
static void erase(Bits *b, int v) { b->w[v / 64] &= ~(UINT64_C(1) << (v % 64)); }
static int first(const Bits *b) {
    for (int i = 0; i < words; ++i)
        if (b->w[i])
            return 64 * i + __builtin_ctzll(b->w[i]);
    return -1;
}

static int has_clique(Bits pool, int need) {
    ++calls;
    if (need == 0)
        return 1;
    Bits remaining = pool;
    int order[MAX_VERTICES], length = 0;
    for (int color = 1; first(&remaining) >= 0; ++color) {
        Bits available = remaining;
        int v;
        while ((v = first(&available)) >= 0) {
            erase(&remaining, v);
            erase(&available, v);
            for (int i = 0; i < words; ++i)
                available.w[i] &= ~adjacent[v].w[i];
            if (color >= need)
                order[length++] = v;
        }
    }
    while (length) {
        int v = order[--length];
        Bits next = {{0}};
        for (int i = 0; i < words; ++i)
            next.w[i] = pool.w[i] & adjacent[v].w[i];
        if (has_clique(next, need - 1))
            return 1;
        erase(&pool, v);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    p = atoi(argv[1]);
    if (!(p == 5 || p == 7 || p == 11 || p == 13 || p == 17))
        return 2;
    for (int i = 1; i < p; ++i)
        square[i * i % p] = 1;
    int n = 0;
    Bits live = {{0}};
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b)
            for (int c = 0; c < p; ++c) {
                address[a][b][c] = -1;
                if (!split(a, b, c) || !split(a, b - 1, c))
                    continue;
                if (n == MAX_VERTICES)
                    return 2;
                insert(&live, n);
                address[a][b][c] = n;
                vertices[n++] = (Quad){a, b, c};
            }
    words = (n + 63) / 64;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j) {
            Quad x = vertices[i], y = vertices[j];
            if (split(x.a - y.a, x.b - y.b, x.c - y.c)) {
                insert(&adjacent[i], j);
                insert(&adjacent[j], i);
            }
        }
    int v, orbits = 0;
    while ((v = first(&live)) >= 0) {
        ++orbits;
        Bits next = {{0}};
        for (int i = 0; i < words; ++i)
            next.w[i] = live.w[i] & adjacent[v].w[i];
        if (has_clique(next, 2 * p - 3)) {
            fprintf(stderr, "Found a clique of size %d at p=%d\n", 2 * p, p);
            return 1;
        }
        Quad x = vertices[v];
        for (int s = 1; s < p; ++s) {
            int inv = 1;
            while (s * inv % p != 1)
                ++inv;
            int a = x.a * s % p, c = x.c * inv % p;
            for (int j = 0; j < 2; ++j) {
                int b = j ? residue(1 - x.b) : x.b;
                int u = address[a][b][c], w = address[c][b][a];
                if (u < 0 || w < 0)
                    return 2;
                erase(&live, u);
                erase(&live, w);
            }
        }
    }
    printf("%d %d %d %" PRIu64 "\n", p, n, orbits, calls);
    return 0;
}
