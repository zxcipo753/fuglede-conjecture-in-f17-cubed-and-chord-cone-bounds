/* Affine-normalized residue profiles. Output exact minima and maxima for all caps at degree 8. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int p, degree, multiplier, minimum, lo[32], hi[32];
static uint8_t step[10][32], attained[32640];
static int peak_limit;
static void scan(uint8_t values[32], int j) {
    if (j > 0) {
        for (int a = 0; a < p; ++a) {
            scan(values, j - 1);
            for (int x = 0; x < p; ++x) {
                int u = values[x] + step[j][x];
                values[x] = (uint8_t)(u >= p ? u - p : u);
            }
        }
        return;
    }
    int hist[32] = {0}, mass = 0, squares = 0;
    for (int i = 0; i < p; i++) {
        int v = values[i];
        hist[v]++;
        mass += v;
        squares += v * v;
    }
    for (int shift = 0; shift < p; shift++) {
        if (mass < minimum)
            minimum = mass;
        int top = p - 1 - shift;
        if (multiplier && mass <= multiplier * p) {
            int lift = multiplier - mass / p, zero = (top + 1) % p;
            if (lift <= hist[zero]) {
                int peak = p;
                if (!lift) {
                    int t = top;
                    peak = p - 1;
                    while (!hist[t]) {
                        if (--t < 0)
                            t += p;
                        peak--;
                    }
                }
                int e = squares + lift * p * p - multiplier * multiplier * p;
                if (peak <= peak_limit)
                    attained[e] = 1;
                if (e < lo[peak])
                    lo[peak] = e;
                if (e > hi[peak])
                    hi[peak] = e;
            }
        }
        squares += 2 * mass + p - p * p * hist[top];
        mass += p * (1 - hist[top]);
    }
}
int main(int argc, char **argv) {
    if (argc != 4 && argc != 5)
        return 2;
    if (argc == 5)
        peak_limit = atoi(argv[4]);
    p = atoi(argv[1]);
    degree = atoi(argv[2]);
    multiplier = atoi(argv[3]);
    if ((p != 17 && p != 19 && p != 23 && p != 29 && p != 31) || degree < 1 || degree > 8 ||
        multiplier < 0 || multiplier >= p)
        return 2;
    for (int i = 0; i < p; i++) {
        step[0][i] = 1;
        for (int j = 1; j <= degree; j++)
            step[j][i] = (uint8_t)(step[j - 1][i] * i % p);
    }
    minimum = p * p;
    for (int i = 0; i <= p; i++)
        lo[i] = p * p * p;
    int covered[32] = {0};
    for (int a = 1; a < p; a++)
        if (!covered[a]) {
            uint8_t values[32] = {0};
            for (int x = 0; x < p; x++) {
                values[x] = (uint8_t)(a * step[degree][x] % p);
                if (x)
                    covered[values[x]] = 1;
            }
            scan(values, degree - 2);
        }
    printf("%d %d %d %d", p, degree, multiplier, minimum);
    for (int i = 1; i <= p; i++)
        if (hi[i])
            printf(" %d,%d,%d", i, lo[i], hi[i]);
    puts("");
    if (peak_limit) {
        for (int e = 1; e < p * p * p; ++e)
            if (attained[e])
                printf(" %d", e);
        puts("");
    }
    return ferror(stdout) ? 1 : 0;
}
