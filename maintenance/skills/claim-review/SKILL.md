---
name: claim-review
description: Trace a changed project claim through its dependencies and identify statements needing renewed review.
---

Read maintenance/README.md and the claim-review scope. Resolve the starting claim by stable ID in .openphysics/research/claims.json. Match contributions by their claims array and inspect the original evidence. Flag missing sources or ambiguous IDs.

Follow reverse inputs with a visited set. For each affected claim, identify the assumption used and whether the new evidence changes it. Separate demonstrated failures from possible downstream effects. A proposed proof stays open. Preserve original author credit.

Return a short list of IDs, evidence paths, status proposals and remaining checks. Do not propagate status changes automatically.
