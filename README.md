# Math Conjectures

We study mathematical conjectures by looking for proofs and counterexamples.
Along the way, we document which special cases we can settle and where
promising arguments break down.

Each project brings together mathematical notes, Lean proofs, and
computational experiments in its own folder.

## Projects

### Morell–Skutella Conjecture 1 · Network flows

Imagine a warehouse that ships orders to several destinations. It can split
each order across multiple routes. What happens to the load on each road
if every order has to travel along a single route?

For a directed acyclic network with one source, Morell and Skutella ask
whether we can always choose those routes so that the load on **every**
edge changes by at most the size of the largest order, in either direction.

**Planned.** Our first focus is the case of three demands. We'll add the
existing proofs and experiments here as we recheck them.

Sarah Morell and Martin Skutella posed the question as Conjecture 1 in
[*Single source unsplittable flows with arc-wise lower and upper bounds*](https://doi.org/10.1007/s10107-021-01704-4),
*Mathematical Programming* 192, 477–496 (2022).

## How we check results

We use computation to find patterns and test proposed arguments. A search
that turns up no counterexample leaves the general question open.

For each result we certify, we pair a human-readable proof with a formal
proof checked by Lean. An independent reviewer checks that both proofs
answer the same mathematical question. Our [research standards](standards/README.md)
describe what we verify and which assumptions we accept.
