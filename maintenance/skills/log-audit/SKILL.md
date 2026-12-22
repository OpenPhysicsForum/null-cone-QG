---
name: log-audit
description: Audit project research records for unresolved authors, claims, files, duplicate IDs and missing Slack evidence.
---

Read maintenance/README.md and run `python3 maintenance/skills/log-audit/audit.py` from the repository root. Review the flagged IDs against .openphysics/research/ and the cited revisions. Distinguish moved files from missing evidence. Check the project schemas and author credit separately. Empty records mean coverage is unknown.

Inspect nearby contributions by the same person for duplicate results within three hours. Preserve all original sources and timestamps when proposing a merge. Report specific corrections and unresolved cases. Leave records unchanged for an audit.
