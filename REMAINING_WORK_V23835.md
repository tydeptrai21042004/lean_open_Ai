# V238.35 — Fixed-side stack prefix and energy components (uncompiled)

Source: Lemma 7.4, manuscript pp.60–61. `OpenAI086/Section07_08_Sides/FixedSideStacks.lean` extends the existing rolling increment identity and actual orthogonal-submodule projection theorem. It contains fourteen new candidate theorems, not fourteen certified manuscript results.

## New components
- `v23835_binary_difference`, `v23835_fixed_prefix`, `v23835_prefix_positions`: for arbitrary additive-group-valued sequences, the actual binary prefix algorithm recovers W(b+n) as W(b) plus fixed differences. Chosen blocks have distinct power-of-two widths, are aligned relative to b, and end no later than the use time. There are at most k+1 difference positions in a window of length 2^k.
- `v23835_grid_product`, `v23835_product_grid_energy`, `v23835_grid_log`, `v23835_restricted_grid`, `v23835_product_contract`, `v23835_linear_stack_energy`: actual ordered orthogonal-submodule products on arbitrary monotone endpoint grids, including fixed-length dyadic grids. The squared jump energy is at most m² L_N^(2(m-1)) ||x||². Including the base position and using N+1 <= 2^k gives (1+m²(k+1)^(2(m-1))) ||x||². Abstract contractions may restrict each jump position without increasing energy. This is a bound for one grid and fixed input, not the aggregate of actual certified side stacks.
- `v23835_weighted_square`, `v23835_coupled_average`, `v23835_average_jump`: finite probability weights held constant across times give a squared energy bound for the average without multiplying by the number of pad choices. This does not prove the pointwise Khintchine estimates or construct Rademacher functions.
- `v23835_rolling_jump_sq`, `v23835_rolling_energy`: the rolling increment energy is bounded by twice the direct variation energy plus twice the product-jump energy. The latter still needs the manuscript's double-prefix common-input construction and the former needs actual certified endpoint energy from Lemma 7.3.

## Remaining
Construct fixed spatial restrictions on unions of selected use cells and prove endpoint locality and certified enlargement; construct the double-prefix inputs on common endpoint windows; derive both aggregate banded/unbanded bounds (18) from the actual linear-side budget (17) and Lemma 7.3; implement independent sign averaging and moment estimates; complete Lemma 7.2, Proposition 7.5 and the earlier localization and later core estimates. The general LSS theorem and quantitative Gevrey lift remain unresolved. Section 10 is conditional and the main theorem remains open.

## Verification
`python3 scripts/test_v23835_stacks_models.py`: 1486 exact-rational assertions (263 prefix reconstruction, 263 position geometry, 240 product-grid energy, 240 base-position energy, 240 coupled averages, 240 rolling splits). These include noncommuting nested rational orthogonal projections. They do not test Lean elaboration or general analytical statements.

`python3 scripts/verify_v226.py --build-only`: exit 2, source/target/gap audits pass, 380 modules and 2494 theorem/lemma tokens, no flagged tokens/import failures/cycles. `python3 scripts/certify_v23824.py --pdf <original manuscript>`: exit 2, missing Lean/Lake. Original PDF SHA-256 is unchanged. 59/59 inventory reviewed, exact-statement and kernel certified 0/59. No new certification gate is claimed.
