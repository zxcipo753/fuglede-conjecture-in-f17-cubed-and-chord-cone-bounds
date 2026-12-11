/* Necessary finite-field coefficient equations for an injective pencil.
   Arguments: multiplier, number of nonconstant profiles, catalogue, exact
   maximum degree on the pencil, then one or more finite-slope bit masks.
   Catalogue rows: energy, coefficients from the common degree ceiling to 0. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { P = 17, MAX_SLOPES = 13 };
struct node {
    int child[P], minimum, maximum;
    unsigned mask;
};
static struct node *tree;
static int capacity, used, count, degree, multiplier, budget;
static int inverse[P], slope[MAX_SLOPES], weight[MAX_SLOPES], center_at[2];
static int witness;

static int mod(int x) {
    int r = x % P;
    return r < 0 ? r + P : r;
}

static int allocate_node(void) {
    if (used + 1 >= capacity) {
        int previous = capacity;
        capacity = capacity ? 2 * capacity : 1024;
        struct node *larger = realloc(tree, (size_t)capacity * sizeof(*tree));
        if (!larger)
            exit(3);
        tree = larger;
        memset(tree + previous, 0, (size_t)(capacity - previous) * sizeof(*tree));
    }
    return ++used;
}

static void add_profile(const int *coeff, int energy) {
    int id = 1;
    for (int i = 0; i <= degree + 1; ++i) {
        if (!tree[id].minimum || energy < tree[id].minimum)
            tree[id].minimum = energy;
        if (energy > tree[id].maximum)
            tree[id].maximum = energy;
        if (i <= degree) {
            int a = coeff[i];
            if (a < 0 || a >= P)
                exit(2);
            tree[id].mask |= 1U << a;
            if (!tree[id].child[a]) {
                int child = allocate_node();
                tree[id].child[a] = child;
            }
            id = tree[id].child[a];
        }
    }
}

struct grade {
    int index, free_count, order[MAX_SLOPES], old[MAX_SLOPES], next[MAX_SLOPES];
    unsigned choices[MAX_SLOPES];
    int interpolation[MAX_SLOPES][MAX_SLOPES][P], value[MAX_SLOPES];
};
static void descend(int index, const int *old);

static void constants(int i, int sum, int energy, const int *old) {
    if (witness || energy > budget)
        return;
    if (i == count) {
        if (energy == budget && mod(sum - multiplier * (count - 1)) == 0)
            witness = 1;
        return;
    }
    unsigned choices = tree[old[i]].mask;
    while (choices && !witness) {
        int a = __builtin_ctz(choices);
        choices &= choices - 1;
        int child = tree[old[i]].child[a];
        if (tree[child].minimum != tree[child].maximum)
            exit(3);
        constants(i + 1, sum + a, energy + tree[child].minimum, old);
    }
}

static void interpolate(struct grade *g, int n) {
    if (witness)
        return;
    if (n < g->free_count) {
        int i = g->order[n];
        unsigned choices = g->choices[i];
        while (choices && !witness) {
            int a = __builtin_ctz(choices);
            choices &= choices - 1;
            g->value[n] = a;
            g->next[i] = tree[g->old[i]].child[a];
            interpolate(g, n + 1);
        }
        return;
    }
    for (int j = g->free_count; j < count; ++j) {
        int i = g->order[j], sum = 0;
        for (int h = 0; h < g->free_count; ++h)
            sum += g->interpolation[j][h][g->value[h]];
        int a = sum % P;
        if (!(g->choices[i] & (1U << a)))
            return;
        g->next[i] = tree[g->old[i]].child[a];
    }
    int low = 0, high = 0;
    for (int i = 0; i < count; ++i) {
        low += tree[g->next[i]].minimum;
        high += tree[g->next[i]].maximum;
    }
    if (low > budget || high < budget)
        return;
    if (g->index == 0) {
        int n_top = 0, first = 0;
        for (int i = 0; i < count; ++i)
            if (g->next[i] != tree[1].child[0]) {
                if (n_top < 2)
                    center_at[n_top] = i;
                if (!n_top)
                    for (int a = 1; a < P; ++a)
                        if (tree[1].child[a] == g->next[i])
                            first = a;
                ++n_top;
            }
        if (n_top < 2)
            return;
        for (int u = 1; u < P; ++u) {
            int a = first;
            for (int j = 0; j < degree; ++j)
                a = a * u % P;
            if (a < first)
                return;
        }
    }
    descend(g->index + 1, g->next);
}

static void descend(int index, const int *old) {
    if (index == degree) {
        constants(0, 0, 0, old);
        return;
    }
    struct grade g;
    g.index = index;
    g.free_count = count - 1 - (degree - index);
    memcpy(g.old, old, (size_t)count * sizeof(int));
    for (int i = 0; i < count; ++i) {
        g.choices[i] = tree[old[i]].mask;
        if (index == 1 && (i == center_at[0] || i == center_at[1]))
            g.choices[i] &= 1U;
        if (!g.choices[i])
            return;
        int j = i;
        while (j > 0 &&
               __builtin_popcount(g.choices[g.order[j - 1]]) > __builtin_popcount(g.choices[i])) {
            g.order[j] = g.order[j - 1];
            --j;
        }
        g.order[j] = i;
    }
    for (int j = g.free_count; j < count; ++j)
        for (int h = 0; h < g.free_count; ++h) {
            int i = g.order[j], v = g.order[h], factor = weight[i] * inverse[weight[v]] % P;
            for (int k = 0; k < g.free_count; ++k)
                if (k != h) {
                    int t = g.order[k];
                    factor =
                        mod(factor * (slope[i] - slope[t]) * inverse[mod(slope[v] - slope[t])]);
                }
            for (int a = 0; a < P; ++a)
                g.interpolation[j][h][a] = factor * a % P;
        }
    interpolate(&g, 0);
}

int main(int argc, char **argv) {
    if (argc < 6)
        return 2;
    multiplier = atoi(argv[1]);
    count = atoi(argv[2]);
    degree = atoi(argv[4]);
    if (count > MAX_SLOPES || degree > count - 2 || degree < 2 ||
        (multiplier != 2 && multiplier != 4))
        return 2;
    budget = P * multiplier * (P - multiplier);
    for (int i = 1; i < P; ++i)
        for (int j = 1; j < P; ++j)
            if (i * j % P == 1)
                inverse[i] = j;
    FILE *f = fopen(argv[3], "r");
    if (!f)
        return 2;
    allocate_node();
    int energy, coeff[MAX_SLOPES];
    while (fscanf(f, "%d", &energy) == 1) {
        for (int j = 0; j <= degree; ++j)
            if (fscanf(f, "%d", coeff + j) != 1)
                return 2;
        add_profile(coeff, energy);
    }
    if (ferror(f) || !feof(f) || fclose(f))
        return 2;
    for (int arg = 5; arg < argc; ++arg) {
        int mask = atoi(argv[arg]);
        if (mask <= 0 || mask >= (1 << P) || __builtin_popcount((unsigned)mask) != count)
            return 2;
        int n = 0, root[MAX_SLOPES];
        for (int i = 0; i < P; ++i)
            if (mask & (1 << i))
                slope[n++] = i;
        for (int i = 0; i < count; ++i) {
            int v = 1;
            for (int j = 0; j < count; ++j)
                if (j != i)
                    v = mod(v * (slope[i] - slope[j]));
            weight[i] = inverse[v];
            root[i] = 1;
        }
        witness = 0;
        descend(0, root);
        printf("%d %d %d %d %d\n", multiplier, count, degree, mask, witness);
    }
    free(tree);
    return ferror(stdout) ? 1 : 0;
}
