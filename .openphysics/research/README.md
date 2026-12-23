# Research log

Every contribution requires an `at` timestamp with a time zone. Use the original research event time, or the last contributing message for a grouped discussion. Preserve that time on import.

Before a research commit, use [openphysics-commit](../../maintenance/skills/openphysics-commit/SKILL.md). Review the credited author's latest log and propose the title, physics summary, affected chips and flags. Choose whether to update the entry or start one. Link existing chips, revise affected ones and ask about new open questions. A planned calculation uses `open` until evidence supports a change.

Each new research commit has one `Contribution-ID` trailer. Reuse that ID across commits for the same contribution. Split independent work before committing. Pure moves and maintenance are exempt. Record applicable `flags` from Paper, Notes, Lean and Slack. Older entries can omit flags.

- [Contributions](contributions.json) record the original authors, result and affected claim IDs. [Schema](contribution.schema.json)
- [Claims](claims.json) record the statement, status, dependencies and research credit. [Schema](claim.schema.json)
- [Authors](authors.json) maps contributor IDs to display names.

Keep IDs stable. Preserve credit when someone else records the work. Use the Git diff for file and claim changes. A proposed proof leaves review open. For planned work, link the open claim and describe the next step in the contribution.

This directory is part of Git history. Keep private discussions out of public repositories.

## Project Slack log

Use one [Slack log](slack.md) for the project. Any contributor with access can update it using their own Slack and GitHub accounts. Check the original permalink before writing. Update an existing entry for an edited message and retain the original timestamp.

Use a heading with the UTC date and physics topic, then the author, original message link and full UTC timestamp. Record the approved physics, including open questions. Link the source in contributions.json. Keep attachment-only posts out of the message log. Classify shared work by content as Notes, Paper or Lean. Use Slack for results in the message itself.

## File history

Record a retirement in `.openphysics/research/file-history.json`. Each entry has the original project-relative `path`, a timezone-aware `scratchAt`, and the stable `contribution` ID that documents the decision. Add `replacedBy` for a successor and `recordPath` when a citation file represents the indexed source. Mark reconstructed dates with `inferred: true`. Use the time the file left active use, independently of the research time or Git commit. A file remains visible before that instant. Keep its Git history, chips and citations. Move its repository copy to `scratch/` under the original relative path. A claim with another active source remains visible.
