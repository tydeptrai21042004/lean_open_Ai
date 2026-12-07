# V238.25 — Coordinate quotient topology and fundamental domain (uncompiled)

The new `OpenAI086/PaperProofs/PaperInverseQuotientTopology.lean` contains seven theorem candidates. It proves the intended uniqueness of half-open unit-box representatives by considering a right lattice translate, then defines the topology coinduced by the Euclidean coordinate projection. The closed unit box is compact and maps onto the quotient, yielding the compactness candidate. The half-open section is not claimed to be continuous. These are necessary structural ingredients for the degree-two model in Theorem 4.7 and the Malcev coordinates on manuscript pp. 22–24.

**Open:** kernel compilation; discrete lattice in the Lie-group topology; topological group and smooth atlas, Malcev metric and quantitative equivalence; actual LSS inverse witness existence; exact statements and proofs for all 59 items and the unnumbered absorption argument. No new manuscript item is certified. The independent finite model checks do not test topological theorems.

Run `python3 scripts/test_v23825_models.py`, then `python3 scripts/verify_v226.py --bootstrap --build-only`, and `python3 scripts/certify_v23824.py`. The strict certification gate remains fail-closed. Existing V238.24 and earlier code is retained.

