/* Enumerate univariate plane-count profiles up to affine input changes.
   Output columns are prime, multiplier, degree, energy, and maximum
   entry. Each row witnesses existence, and does not count an orbit. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMIT = 17, MAX_ENERGY = LIMIT * LIMIT * LIMIT };
static unsigned int present[LIMIT][MAX_ENERGY + 1][LIMIT + 1];
static int p, degree, powers[LIMIT][LIMIT], coefficients[LIMIT];

static void record_shifts(void) {
    int histogram[LIMIT] = {0};
    for (int x = 0; x < p; ++x) {
        int value = 0;
        for (int i = 1; i <= degree; ++i)
            value += coefficients[i] * powers[i][x];
        ++histogram[value % p];
    }
    int mass = 0, squares = 0;
    for (int v = 0; v < p; ++v) {
        mass += v * histogram[v];
        squares += v * v * histogram[v];
    }
    for (int shift = 0; shift < p; ++shift) {
        int zero = (p - shift) % p;
        int top = (zero + p - 1) % p;
        if (mass % p == 0) {
            int max_entry = p - 1;
            while (max_entry > 0 && !histogram[(zero + max_entry) % p])
                --max_entry;
            for (int lifts = 0; lifts <= histogram[zero]; ++lifts) {
                int k = mass / p + lifts;
                if (k < 2 || k >= p)
                    continue;
                int energy = squares + lifts * p * p - k * k * p;
                unsigned int *mask = &present[k][energy][lifts ? p : max_entry];
                if (shift || lifts < histogram[zero])
                    *mask |= 1U << shift;
                if (!shift && lifts)
                    *mask |= 1U << p;
            }
        }
        squares += 2 * mass + p - p * p * histogram[top];
        mass += p - p * histogram[top];
    }
}

static void enumerate_lower(int i) {
    if (i >= degree - 1) {
        record_shifts();
        return;
    }
    for (int a = 0; a < p; ++a) {
        coefficients[i] = a;
        enumerate_lower(i + 1);
    }
}

int main(int argc, char **argv) {
    if (argc != 3 && !(argc == 4 && strcmp(argv[3], "centers") == 0))
        return 2;
    p = atoi(argv[1]);
    int max_degree = atoi(argv[2]);
    if (!(p == 5 || p == 7 || p == 11 || p == 13 || p == 17) || max_degree < 1 ||
        max_degree >= p - 1)
        return 2;
    for (int x = 0; x < p; ++x) {
        powers[0][x] = 1;
        for (int i = 1; i < p; ++i)
            powers[i][x] = powers[i - 1][x] * x % p;
    }
    for (degree = 1; degree <= max_degree; ++degree) {
        memset(present, 0, sizeof present);
        memset(coefficients, 0, sizeof coefficients);
        int used[LIMIT] = {0};
        for (int a = 1; a < p; ++a) {
            if (used[a])
                continue;
            for (int x = 1; x < p; ++x)
                used[a * powers[degree][x] % p] = 1;
            coefficients[degree] = a;
            enumerate_lower(1);
        }
        for (int k = 2; k < p; ++k)
            for (int e = 1; e <= k * p * (p - k); ++e)
                for (int cap = 1; cap <= p; ++cap)
                    if (present[k][e][cap]) {
                        printf("%d %d %d %d %d", p, k, degree, e, cap);
                        if (argc == 4)
                            printf(" %u", present[k][e][cap]);
                        putchar('\n');
                    }
    }
    return ferror(stdout) ? 1 : 0;
}
