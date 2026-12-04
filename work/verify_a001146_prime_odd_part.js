// Run with: node work/verify_a001146_prime_odd_part.js
"use strict";

const limit = 10000;
const composite = new Uint8Array(limit + 1);
for (let p = 2; p * p <= limit; p++) {
    if (composite[p]) continue;
    for (let n = p * p; n <= limit; n += p) composite[n] = 1;
}

function powerOfTwoMod(exponent, modulus) {
    let result = 1n;
    let base = 2n;
    while (exponent > 0n) {
        if (exponent & 1n) result = result * base % modulus;
        base = base * base % modulus;
        exponent >>= 1n;
    }
    return result;
}

const counts = [0, 0, 0, 0];
for (let height = 64n; height <= 127n; height++) {
    const dyadicPart = 1n << height;
    for (let p = 3; p <= limit; p += 2) {
        if (composite[p]) continue;
        const k = dyadicPart * BigInt(p);
        counts[0]++;
        if (powerOfTwoMod(k, k - 1n) !== 1n) continue;
        counts[1]++;
        if (powerOfTwoMod(k, k + 1n) !== 1n) continue;
        counts[2]++;
        if (powerOfTwoMod(k, k * k + 1n) !== 1n) continue;
        counts[3]++;
        console.log("Candidate: height " + height + ", odd prime " + p);
    }
}
console.log("Tested, predecessor, successor, quadratic successor: " + counts.join(", "));
