---
name: claim-review
description: Trace a changed project claim through its dependencies and identify statements needing renewed review.
---

Read maintenance/README.md and the claim-review scope. Resolve the starting claim by stable ID in .openphysics/research/claims.json. Match contributions by their claims array and inspect the original evidence. Flag missing sources or ambiguous IDs.

Follow reverse inputs with a visited set. For each affected claim, identify the assumption used and whether the new evidence changes it. Separate demonstrated failures from possible downstream effects. A proposed proof stays open. Preserve original author credit.

Return a short list of IDs, evidence paths, status proposals and remaining checks. Do not propagate status changes automatically.

## Card wording

For a contribution, give the physics result or question a short distinctive title. In summary, describe the change and its limits in one or two sentences. For a claim card, name the physical object and the result or question in title. In claim, state one self-contained proposition with its hypotheses, regime, quantifiers, units and signs. Phrase an open problem as a direct question. Distinguish conjectures, conditional results, numerical checks and proofs. Preserve exact Lean evidence. Keep names of contributors, conversations, chronology, versions, files, links and IDs in attribution and source metadata only. Retain established terms such as Yang–Mills and Wilson loops. Replace “The reviewer asks about the sign” with the actual question, for example “Does the area difference remain nonnegative for noncyclic contractions?” Read the card without its byline. Never infer a stronger result or invent missing physics. Review the group title as well. Name the common physics question or mechanism.
