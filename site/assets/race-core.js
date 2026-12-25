/* The race of Zelinsky's Conjecture 56, from the definitions. Gold: the number of divisors divides the number.
   Blue: the two share no divisor except 1. The number 1 is both. Used by the page and by tests/check.js. */
(function (root) {
  'use strict';
  const LIM = 10000, tau = new Uint8Array(LIM + 1), gold = new Uint8Array(LIM + 1), blue = new Uint8Array(LIM + 1), T = new Uint16Array(LIM + 1), A = new Uint16Array(LIM + 1);
  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  for (let d = 1; d <= LIM; d++) for (let m = d; m <= LIM; m += d) tau[m]++;
  for (let n = 1; n <= LIM; n++) { gold[n] = n % tau[n] === 0 ? 1 : 0; blue[n] = gcd(n, tau[n]) === 1 ? 1 : 0; T[n] = T[n - 1] + gold[n]; A[n] = A[n - 1] + blue[n]; }
  const divisors = n => { const L = []; for (let d = 1; d <= n; d++) if (n % d === 0) L.push(d); return L; };
  const square = n => Number.isInteger(Math.sqrt(n));
  /* the two halves of the proof: where gold can be, and which numbers are certainly blue */
  const room = n => n % 4 === 0 || square(n) || (n % 2 === 0 && square(n / 2));
  const sure = n => { if (n % 2 === 0) return false; for (let d = 3; d * d <= n; d += 2) if (n % (d * d) === 0) return false; return true; };
  const roof = n => Math.floor(n / 4) + 2 * Math.floor(Math.sqrt(n)), floor = n => 3 * n / 8 - Math.floor(Math.sqrt(n)) / 2 - .5;
  const Race = { LIM, tau, gold, blue, T, A, gcd, divisors, square, room, sure, roof, floor, FROM: 441 };
  if (typeof module !== 'undefined') module.exports = Race; else root.Race = Race;
})(this);
