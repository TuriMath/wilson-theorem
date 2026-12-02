# Wilson's theorem

**Statement.** An integer p > 1 is prime exactly when (p−1)! ≡ −1 (mod p).

**Source.** Wikipedia, "Wilson's theorem"; Freek Wiedijk, *Formalizing 100 Theorems*, item 51.

**Status.** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/WilsonTheorem/A.lean`](Theorems/WilsonTheorem/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/WilsonTheorem/B.lean`](Theorems/WilsonTheorem/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/WilsonTheorem/Equiv.lean`](Theorems/WilsonTheorem/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/WilsonTheorem/Proof.lean`](Theorems/WilsonTheorem/Proof.lean) | The proof of the theorem |
| [`data/tasks/WilsonTheorem.json`](data/tasks/WilsonTheorem.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Did not cite ZMod.wilsons_lemma or Nat.prime_iff_fac_equiv_neg_one. Forward: product of nonzero elements of ZMod p equals product of units (bijection via val), which is -1. Reverse: least prime factor p of composite n divides (n-1)! and n | (n-1)!+1, so p | 1.

Mathlib lemmas used: `FiniteField.prod_univ_units_id_eq_neg_one`, `Finset.prod_Ico_id_eq_factorial`, `Finset.prod_bij`, `ZMod.intCast_eq_intCast_iff`, `Nat.minFac_prime`, `Nat.dvd_factorial`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
