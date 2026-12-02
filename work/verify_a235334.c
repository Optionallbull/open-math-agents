#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef __uint128_t Wide;

static const uint64_t limit = UINT64_C(100000000);
static const uint64_t previous_limit = UINT64_C(10000000);
static const uint64_t previous_count = UINT64_C(54755);

enum Status { UNCLASSIFIED, COMPOSITE, REJECTED };

static uint64_t root_floor(Wide value) {
    uint64_t root = (uint64_t)sqrtl((long double)value);
    while ((Wide)root * root > value)
        --root;
    while ((Wide)(root + 1) * (root + 1) <= value)
        ++root;
    return root;
}

static uint64_t mod_pow(uint64_t base, uint64_t exponent, uint64_t p) {
    uint64_t result = 1;
    while (exponent != 0) {
        if (exponent & 1)
            result = result * base % p;
        base = base * base % p;
        exponent >>= 1;
    }
    return result;
}

/* Tonelli–Shanks for nonzero residues modulo an odd prime. */
static uint64_t modular_root(uint64_t residue, uint64_t p) {
    if (mod_pow(residue, (p - 1) / 2, p) != 1)
        return 0;
    if (p % 4 == 3)
        return mod_pow(residue, (p + 1) / 4, p);

    uint64_t odd = p - 1;
    unsigned exponent_of_two = 0;
    while ((odd & 1) == 0) {
        odd >>= 1;
        ++exponent_of_two;
    }

    uint64_t nonresidue = 2;
    while (mod_pow(nonresidue, (p - 1) / 2, p) == 1)
        ++nonresidue;

    uint64_t x = mod_pow(residue, (odd + 1) / 2, p);
    uint64_t t = mod_pow(residue, odd, p);
    uint64_t c = mod_pow(nonresidue, odd, p);
    while (t != 1) {
        unsigned i = 0;
        uint64_t power = t;
        do {
            power = power * power % p;
            ++i;
        } while (power != 1 && i < exponent_of_two);
        if (i == exponent_of_two) {
            fprintf(stderr, "Invalid Tonelli–Shanks state at p=%" PRIu64 "\n", p);
            exit(EXIT_FAILURE);
        }
        const uint64_t adjustment =
            mod_pow(c, UINT64_C(1) << (exponent_of_two - i - 1), p);
        x = x * adjustment % p;
        c = adjustment * adjustment % p;
        t = t * c % p;
        exponent_of_two = i;
    }
    return x;
}

static void check_progression(unsigned char *status, uint64_t root, uint64_t p,
                              int upper_side) {
    const uint64_t p_squared = p * p;
    if (root < 2)
        root += p;
    for (uint64_t u = root; u <= limit; u += p) {
        if (status[u] == REJECTED)
            continue;
        const uint64_t center = 2 * u * u;
        const uint64_t side = upper_side ? center + 1 : center - 1;
        if (p_squared > side)
            continue;
        const Wide n = (Wide)center * center - 1;
        const Wide sum = p + n / p;
        const uint64_t square_root = root_floor(sum);
        status[u] = (Wide)square_root * square_root == sum ? COMPOSITE : REJECTED;
    }
}

int main(void) {
    const uint64_t prime_limit = root_floor((Wide)2 * limit * limit + 1);
    unsigned char *sieve = calloc(prime_limit / 2 + 1, 1);
    unsigned char *status = calloc(limit + 1, 1);
    if (!sieve || !status) {
        fputs("Cannot allocate the sieves.\n", stderr);
        free(sieve);
        free(status);
        return EXIT_FAILURE;
    }

    for (uint64_t p = 3; p * p <= prime_limit; p += 2)
        if (!sieve[p / 2])
            for (uint64_t multiple = p * p; multiple <= prime_limit; multiple += 2 * p)
                sieve[multiple / 2] = 1;

    for (uint64_t p = 3; p <= prime_limit; p += 2) {
        if (sieve[p / 2])
            continue;
        const uint64_t inverse_two = (p + 1) / 2;
        for (int upper = 0; upper < 2; ++upper) {
            const uint64_t residue = upper ? p - inverse_two : inverse_two;
            const uint64_t root = modular_root(residue, p);
            if (root == 0)
                continue;
            if (root * root % p != residue) {
                fprintf(stderr, "Wrong modular root at p=%" PRIu64 "\n", p);
                return EXIT_FAILURE;
            }
            check_progression(status, root, p, upper);
            check_progression(status, p - root, p, upper);
        }
    }

    uint64_t count = 0;
    uint64_t baseline_count = 0;
    for (uint64_t u = 2; u <= limit; ++u) {
        if (status[u] == COMPOSITE) {
            fprintf(stderr, "A composite case needs full divisor enumeration at u=%" PRIu64 "\n", u);
            return EXIT_FAILURE;
        }
        if (status[u] == UNCLASSIFIED) {
            ++count;
            if (u <= previous_limit)
                ++baseline_count;
        }
    }
    if (baseline_count != previous_count) {
        fprintf(stderr, "Baseline mismatch: got %" PRIu64 ", expected %" PRIu64 "\n",
                baseline_count, previous_count);
        return EXIT_FAILURE;
    }
    printf("Compared through u=%" PRIu64 ": %" PRIu64 " twin-prime cases.\n",
           previous_limit, baseline_count);
    printf("Checked through u=%" PRIu64 ": %" PRIu64 " twin-prime cases, zero unresolved composite cases.\n",
           limit, count);
    free(sieve);
    free(status);
    return EXIT_SUCCESS;
}
