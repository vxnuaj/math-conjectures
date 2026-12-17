# Math Conjectures

We study mathematical conjectures by looking for proofs and counterexamples.
Along the way, we document which special cases we can settle and where
promising arguments break down.

Each project folder contains a paper and its supporting proofs or computations.

## Projects

- [`in-progress/`](in-progress/)
  - [`Burning/`](in-progress/Burning/)
  - [`Graffiti/`](in-progress/Graffiti/)
  - [`Heft/`](in-progress/Heft/)
  - [`IntervalCover/`](in-progress/IntervalCover/)
  - [`PosetAssociahedra/`](in-progress/PosetAssociahedra/)
  - [`Wow348/`](in-progress/Wow348/)
  - [`Wow394/`](in-progress/Wow394/)
  - [`Wow76/`](in-progress/Wow76/)
  - [`morell-skutella-conjecture-1/`](in-progress/readyforreview/morell-skutella-conjecture-1/)

## How we check results

We use computation to find patterns and test proposed arguments. A search
that turns up no counterexample leaves the general question open.

For each result we certify, we pair a human-readable proof with a formal
proof checked by Lean. An independent reviewer checks that both proofs
answer the same mathematical question. Our [research standards](standards/README.md)
describe what we verify and which assumptions we accept.
