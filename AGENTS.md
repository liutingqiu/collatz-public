# Public Collatz research collection

- Publish only curated mathematical sources, reproducible evidence, and accurate explanations.
- The repository owner's GitHub identity is approved for public use. Never import private repository history, internal coordination documents, conversations, raw machine logs, local machine details, credentials, or unrelated private identifiers.
- Read `docs/PUBLICATION_POLICY.md` before preparing or publishing an update. Local publication configuration and the private denylist live in the Git metadata directory resolved by `git rev-parse --absolute-git-dir`; this also supports linked worktrees. They must remain local.
- Keep the original Collatz map, shortcut map, and odd-only accelerated map distinct.
- Distinguish mathematical derivations, finite computations, conditional theorems, and Lean-checked statements. A successful local theorem or finite calculation does not establish Collatz convergence.
- Preserve unresolved objections and state the exact assumptions and axiom dependencies of every claimed result.
- Use the pinned Lean version and independent certificate verifier. Keep tools and generated build trees out of Git.
- Do not change a theorem's mathematical scope during presentation work. Record packaging changes and recheck the resulting source.
- Use the configured collective Git identity. Inspect staged files and reachable history before every push. Do not configure a remote or push when the publication destination is unresolved.
