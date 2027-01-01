# Verification tiers

| Command | Scope |
|---|---|
| `make check-fast` | Offline registry, public audit inventory, Make entry points and planning controls. Requires Python 3.11+ and GNU Make. |
| `make -s plan-impact BASE=<sha> CANDIDATE=<sha>` | JSON plan for two local commits. Requires Git history and the pinned Lean header parser. |
| `make check-impact BASE=<sha> CANDIDATE=<sha>` | Execute the selected Lean module builds, axiom audits and component checks. |
| `make check-project PROJECT=hyperliquid` | Check one registered project, including its public claims and property declarations. |
| `make check-all` | Run the repository regression suite. |

## Selection and trust

Use a clean checkout at the candidate commit. For a pull request, compare the base commit with the checked-out merge result. Without explicit revisions the planner compares HEAD with its first parent. Keep the output outside the tracked tree or under `.work/`.

The planner calls the same analysis as `zf impact`. It adds project paths, shared component consumers and import closures from Lean's header parser at **both** endpoints. The unit of a claim build is a Lean module. Each affected registered declaration in that module must appear in the kernel's axiom output. Independently staged VM relations have their own Make targets. A project check can build other modules as prerequisites.

`invalidated_evidence` lists the property obligations from the comparison. A plan alone cannot refresh a receipt, validate a solver certificate or demonstrate runtime coverage. The [property verification workflow](property-verification.md) gives the separate evidence procedure.

A missing comparison tree, an unsupported header, a shared library change or an unassigned executable input selects the complete suite. An invalid current registry or checkout fails before execution. A documentation-only change can have an empty verification plan. Stale artifacts cannot supply a successful exit code. This is a conservative module and component analysis, with no claim of a globally minimal proof set.
