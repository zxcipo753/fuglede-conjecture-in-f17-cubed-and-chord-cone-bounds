/* Enumerate integer count profiles at mass 34, cap six and moment index >= 6.
   The entries of the quadratic-character convolution lie in prescribed
   residue classes and an exact Euclidean ball. The last field is n(16). */
#include <stdio.h>
#include <stdlib.h>

enum { P = 17, CAP = 6, MAX_ENERGY = 5 * 36 + 16 - 68 };
static int chi[P], component[P], residue[P], suffix[P + 1], index_floor;

static int mod(int a) {
    int r = a % P;
    return r < 0 ? r + P : r;
}

static void record(int norm) {
    int n[P], energy = 0, third = 0, peak = 0;
    for (int t = 0; t < P; ++t) {
        int sum = 0;
        for (int x = 0; x < P; ++x)
            sum += component[x] * chi[mod(t - x)];
        if (sum % P)
            exit(3);
        int a = sum / P;
        n[t] = 2 + a;
        if (n[t] < 0 || n[t] > CAP)
            return;
        if (n[t] > peak)
            peak = n[t];
        energy += a * a;
        third += a * a * a - a;
    }
    if (P * energy != norm || third % 6)
        exit(3);
    printf("%d %d %d %d", index_floor, energy, third / 6, peak);
    for (int t = 0; t < P; ++t)
        printf(" %d", n[t]);
    putchar('\n');
}

static void lifts(int pos, int sum, int norm) {
    if (pos == P) {
        if (sum == 0 && norm > 0)
            record(norm);
        return;
    }
    int budget = P * MAX_ENERGY - norm - suffix[pos + 1];
    for (int step = -1; step <= 1; step += 2) {
        int v = residue[pos] - (step < 0 ? P : 0);
        for (; v * v <= budget; v += step * P) {
            component[pos] = v;
            lifts(pos + 1, sum + v, norm + v * v);
        }
    }
}

static void polynomial(int a, int b, int c) {
    for (int t = P - 1; t >= 0; --t) {
        int r = mod(a * t * t + b * t + c);
        residue[t] = r;
        int minimum = r <= P / 2 ? r : r - P;
        suffix[t] = suffix[t + 1] + minimum * minimum;
    }
    lifts(0, 0, 0);
}

int main(void) {
    for (int t = 1; t < P; ++t)
        chi[t] = -1;
    for (int t = 1; t < P; ++t)
        chi[t * t % P] = 1;
    index_floor = 6;
    for (int a = 1; a <= 3; a += 2)
        for (int c = 0; c < P; ++c)
            polynomial(a, 0, c);
    index_floor = 7;
    polynomial(0, 1, 0);
    index_floor = 8;
    for (int c = 1; c <= 8; ++c)
        polynomial(0, 0, c);
    index_floor = 9;
    polynomial(0, 0, 0);
    return ferror(stdout) ? 1 : 0;
}
