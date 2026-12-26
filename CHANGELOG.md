# Exponent 19 revision

- Added a proof overview and clarified the two permutations, coprimality and fixed reduction above 1217.
- Specified the circular unit index, matrix orientation and Artin map compatibility. Expanded the references.
- Detailed the valuation calculations and replaced the iteration argument with a maximum over a finite set for one fixed field and set of primes. Retained the closed form, positive multiples and priority disclaimer.
- Reran both Python scripts and Lean 4.24.0. The determinant is 17 modulo 19. The archive includes the logs.
- Added the Lean theorem `bridge_iff_base`. The finite checks are separate from `paper19`.

## Review finding

I found no gap in the written argument under the cited theorems. The changes above clarify inferences. The remaining formalization gap is deriving from a hypothetical nonzero triple a finite list containing a valuation above 19 and closed under the successor rule for such values. Lean assumes that implication as `FieldBridge`, which is equivalent to the exponent-19 assertion.
