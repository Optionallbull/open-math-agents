// Run with: node work/verify_a001157_tail.js
"use strict";

const limit = 4096;
const scale = 10n ** 18n;
const moments = [2, 3, 4, 5, 6, 8, 10, 16, 32, 64];
const moduli = [1, 2, 6, 30, 210];

// A nonzero entry identifies the unique prime base of that prime power.
const bases = new Uint16Array(limit + 1);
for (let prime = 2; prime <= limit; prime++) {
    if (bases[prime] !== 0) continue;
    for (let multiple = 2 * prime; multiple <= limit; multiple += prime) {
        bases[multiple] ||= 1;
    }
    for (let power = prime; power <= limit; power *= prime) {
        bases[power] = prime;
    }
}

function ceilDivide(numerator, denominator) {
    return (numerator + denominator - 1n) / denominator;
}

function firstUncertified(moment, modulus) {
    const k = BigInt(moment);
    const upper = BigInt(limit);
    const next = (upper + 1n) ** k;
    const tailNumerator = scale * next;
    const tailDenominator = (next - 1n) * (k - 1n) * upper ** (k - 1n);
    const admissible = [];
    for (let value = 2; value <= limit; value++) {
        const base = bases[value];
        if (base > 1 && modulus % base !== 0) {
            admissible.push([value, base, BigInt(value) ** k]);
        }
    }

    for (let i = 0; i < admissible.length; i++) {
        const [d, prime, dPower] = admissible[i];
        const primePower = BigInt(prime) ** k;
        let bound = ceilDivide(dPower * tailNumerator, tailDenominator);
        for (let j = i + 1; j < admissible.length; j++) {
            const [, otherPrime, power] = admissible[j];
            if (otherPrime === prime) continue;
            bound += ceilDivide(scale * dPower, power - 1n);
        }
        if (bound * primePower >= scale * (primePower - 1n)) return d;
    }
    return limit + 1;
}

console.log("k | " + moduli.map(m => "M=" + m).join(" | "));
for (const k of moments) {
    console.log([k, ...moduli.map(m => firstUncertified(k, m) - 1)].join(" | "));
}
