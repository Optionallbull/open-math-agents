#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WORKERS = 8, BASE_LIMIT = 100000, SEGMENT_ODDS = 1 << 20 };
static const uint64_t first_odd = UINT64_C(1000000001);
static const uint64_t limit = UINT64_C(10000000000);
static const uint64_t exponent = UINT64_C(7641037251);
static const uint64_t constant = UINT64_C(263169);
static unsigned base_primes[BASE_LIMIT / 2];
static size_t base_count;

struct Worker {
    unsigned lane;
    uint64_t prime_count;
    uint64_t modular_count;
    uint64_t factor_count;
};

static uint64_t powmod2(uint64_t e, uint64_t p) {
    uint64_t base = 2;
    uint64_t value = 1;
    while (e != 0) {
        if (e & 1)
            value = (uint64_t)((__uint128_t)value * base % p);
        base = (uint64_t)((__uint128_t)base * base % p);
        e >>= 1;
    }
    return value;
}

static void *scan(void *input) {
    struct Worker *worker = input;
    unsigned char *composite = malloc(SEGMENT_ODDS);
    if (!composite)
        return worker;

    const uint64_t odds = (limit - first_odd) / 2 + 1;
    for (uint64_t offset = (uint64_t)worker->lane * SEGMENT_ODDS;
         offset < odds; offset += (uint64_t)WORKERS * SEGMENT_ODDS) {
        const uint64_t first = first_odd + 2 * offset;
        const uint64_t length = odds - offset < SEGMENT_ODDS ? odds - offset : SEGMENT_ODDS;
        const uint64_t last = first + 2 * (length - 1);
        memset(composite, 0, (size_t)length);
        for (size_t j = 0; j < base_count; ++j) {
            const uint64_t p = base_primes[j];
            if (p * p > last)
                break;
            uint64_t multiple = ((first + p - 1) / p) * p;
            if ((multiple & 1) == 0)
                multiple += p;
            for (uint64_t i = (multiple - first) / 2; i < length; i += p)
                composite[i] = 1;
        }
        for (uint64_t i = 0; i < length; ++i) {
            if (composite[i])
                continue;
            const uint64_t p = first + 2 * i;
            ++worker->prime_count;
            const uint64_t mod8 = p & 7;
            if (mod8 != 1 && mod8 != 3)
                continue;
            ++worker->modular_count;
            if (powmod2(exponent, p) == p - constant) {
                ++worker->factor_count;
                printf("Prime divisor %" PRIu64 "\n", p);
                fflush(stdout);
            }
        }
    }
    free(composite);
    return NULL;
}

int main(void) {
    unsigned char composite[BASE_LIMIT + 1] = {0};
    for (unsigned p = 3; p <= BASE_LIMIT; p += 2) {
        if (composite[p])
            continue;
        base_primes[base_count++] = p;
        if ((uint64_t)p * p <= BASE_LIMIT)
            for (unsigned i = p * p; i <= BASE_LIMIT; i += 2 * p)
                composite[i] = 1;
    }

    pthread_t threads[WORKERS];
    struct Worker workers[WORKERS] = {0};
    for (unsigned lane = 0; lane < WORKERS; ++lane) {
        workers[lane].lane = lane;
        if (pthread_create(&threads[lane], NULL, scan, &workers[lane]) != 0) {
            fputs("Could not start a worker.\n", stderr);
            return EXIT_FAILURE;
        }
    }

    uint64_t primes = 0, tested = 0, factors = 0;
    for (unsigned lane = 0; lane < WORKERS; ++lane) {
        void *error = NULL;
        if (pthread_join(threads[lane], &error) != 0 || error) {
            fputs("A worker failed.\n", stderr);
            return EXIT_FAILURE;
        }
        primes += workers[lane].prime_count;
        tested += workers[lane].modular_count;
        factors += workers[lane].factor_count;
    }

    printf("Counted %" PRIu64 " interval primes; tested %" PRIu64
           " candidates; found %" PRIu64 " factors.\n", primes, tested, factors);
    return EXIT_SUCCESS;
}
