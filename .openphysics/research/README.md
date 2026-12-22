# Research log

Give each research result its own title and summary. List affected chips in `claims` and any existing commit hashes in `commits`. Both lists belong to the contribution. A single commit can support several contributions. Add its ID to each commit as a `Contribution-ID` trailer. Repeat the trailer for a commit that includes several contributions. A claim can change without a file edit, and a contribution can refer to a claim without changing its status.

- [Contributions](contributions.json) record the original authors, result and affected claim IDs. [Schema](contribution.schema.json)
- [Claims](claims.json) record the statement, status, dependencies and research credit. [Schema](claim.schema.json)
- [Authors](authors.json) maps contributor IDs to display names.

Keep IDs stable. Preserve credit when someone else records the work. Use the Git diff for file and claim changes. A proposed proof leaves review open. For planned work, link the open claim and describe the next step in the contribution.

This directory is part of Git history. Keep private discussions out of public repositories.
