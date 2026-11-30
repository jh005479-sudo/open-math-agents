# The exact index of 1023456789 in OEIS A095205

Amarnath Murthy asked for the first index at which this greedy decimal sequence selects 1023456789. With the OEIS offset of zero, the answer is **3,612,424**. Every ten-digit pandigital number then appears in increasing order. There are 3,265,920 of them. The first term containing a repeated digit is at index **6,878,344**, and it has eleven digits. [Original sequence](https://oeis.org/A095205)

The sequence takes the smallest unused integer that keeps the cumulative frequency of every smaller digit at least as high as that of every larger digit, with no two frequencies differing by more than one. The digit 0 contributes one occurrence to the number zero. Earlier Lean submissions by cole-dexter and harryxo prove that 1023456789 occurs before the number of distinct-digit integers. This companion evaluates the index for the same Lean definition. [Earlier proof by cole-dexter](https://github.com/lefttosolve2/open-math-agents/pull/80745) · [Earlier proof by harryxo](https://github.com/lefttosolve2/open-math-agents/pull/125225)

## Why ten counters suffice

After writing a total of W digits, the frequency of digit i must be the integer part of (W+9−i)/10. The remainder r of W modulo ten determines the digits in the next permissible number of any fixed length. For a length d between one and nine, these digits are r, r+1, …, r+d−1 modulo ten, in any order that gives an ordinary decimal representation. The different starting remainders give disjoint sets of d-digit integers. A set has d! elements, less (d−1)! when d exceeds one and the digit zero is present. For a single digit zero itself is allowed.

From a remainder r the greedy rule exhausts the one-digit choices, then the two-digit choices, and so on. Taking a d-digit choice moves the remainder to r+d modulo ten. The choices within a given set have the same effect on every subsequent remainder. The table gives the number of departures from each remainder up to the first ten-digit choice.

| Remainder | Departures |
|---:|---:|
| 0 | 355,922 |
| 1 | 355,921 |
| 2 | 361,834 |
| 3 | 362,707 |
| 4 | 362,859 |
| 5 | 362,889 |
| 6 | 362,889 |
| 7 | 362,860 |
| 8 | 362,708 |
| 9 | 361,835 |

The counts sum to 3,612,424. They satisfy flow conservation for a walk starting at zero and ending at six. At every other remainder the last prescribed departure uses nine digits and moves to its predecessor modulo ten. Following these last departures always reaches six. These two checks certify the entire walk. If it stopped early, any unused last departure would force another unused departure at its destination, eventually forcing one at the already exhausted endpoint. The Lean proof also establishes inductively that the walk follows the choices of the registered integer sequence.

At phase six all shorter choices have run out. Every ten-digit pandigital number is legal and keeps phase six. The smallest is 1023456789, so the entire sorted pandigital list follows. After the last of these, the eleven-digit integer 10234566789 is available and every shorter choice is excluded. This forces an eleven-digit term and hence a repeated digit. Every earlier term has distinct digits.

## Verification

In the project’s Lean 4.33.1 environment, with the official catalogue module compiled, run `lake env lean ExactIndex.lean`. The file imports the registered A095205 definitions and includes axiom reports for its conclusions. The index and the decimal claims refer directly to the catalogue function `OMA.S_oeis_a095205.a`. The proof uses ordinary kernel reduction for finite calculations.

For an independent word-by-word replay run `python3 -I -S verify.py`. With a local copy of the OEIS table, `python3 -I -S verify.py b095205.txt` also checks the first 1,001 sequence entries. [Published reference table](https://oeis.org/A095205/b095205.txt)
