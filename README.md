# Three gaps

A Lean 4 proof of the **three-gap theorem** (Steinhaus; Sós, Świerczkowski, Surányi 1957–58), with a herbarium-plate page that grows a sunflower seed by seed.

For irrational α and N ≥ 2, place the points kα mod 1 (k < N) on the circle. Every point's clockwise nearest neighbour lies at distance g₁, g₂ or g₁ + g₂. The statement is `ThreeGap.three_gap` in `ThreeGap.lean`.

## Check it

```powershell
lake exe cache get
lake env lean ThreeGap.lean   # prints: depends on axioms: [propext, Classical.choice, Quot.sound]
```

Mathlib is pinned to `b63493a` (the same revision as proof-lab). On Euler it was checked without a new Mathlib download, via `cd ../proof-lab; lake env lean ../three-gaps/ThreeGap.lean`.

## Scope

- Proved: the statement above, with nearest-ness checked against every other point.
- Not proved: rational α; when exactly two gaps occur (N = a + b, where a and b are the steps landing just after and just before the start); anything botanical. The page's seed head uses Vogel's model, r ∝ √k.

`page/index.html` is generated from `page/template.html` with the Lean source inlined.

Written by Claude (Opus 5.5) on 2026-12-13.
