# Publishing a proof with the reader

A release includes the source, proof blocks, any Lean evidence, the reviewed claim assignments, the generated [reader](../claim-circuit.html) and its [input hashes](lock.json). The [live copy](https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html) has a separate deployment step.

## Adding a proof

1. Put the note and its direct dependencies in a new directory under `docs/`. See [boost](../boost/) for a Markdown example and [one-mode](../one-mode/) for a PDF. Give each proof step a stable ID in `blocks.json`. Each input is another block or an existing claim ID. Use `related` for comparison across different hypotheses. Comparison links never enter a proof.
2. For standalone Lean sources, run `python3.11 -B scripts/audit_reader.py docs/NAME` with Lean 4.36.0. It writes the declaration locations, compiler references and theorem axiom lists in `lean-blocks.json`. The builder repeats the checks and compares the results. The audit covers the standalone supplements. The original library uses its recorded audit.
3. Review the statements in `cards.json` against their precise hypotheses. Assign a code, title and statement to each block and each Lean declaration. When the note and Lean prove exactly the same claim, use one entry with both sources. A special case needs a separate card. A new reading of an existing chip uses its original ID and code with `same` set to true. If a proposal now follows under an explicit assumption, record the previous status in `review`, the new conditional status and a reason. The review applies from this event onward. Only a checked Lean statement can receive Solved.
4. Append the dated event to [releases.json](releases.json). Include the new bookmark, author, source rows and the SHA-256 hashes of the reviewed files. Use `shasum -a 256 docs/NAME/*` to inspect these. Keep earlier events intact. If an existing source changes, review the scope and the affected statements again. The initial paper history through Clock windows is pinned to commit `cfc349a`. Changing those sources needs a new version of the source adapter.
5. Run the local release check below. It rebuilds the chips, dependency routes, contribution list and HTML, then exercises the views in offline Chromium. Check the selected claims and their prerequisites before publishing.

## Applying a proof to an existing chip

The [one-cut example](../upstream/) updates C025, C027 and F50 in place. Compare the exact result to the statement used by the next step. Keep its ID, title and claim unchanged when the new proof establishes that implication under the recorded inputs. The new reading supplies the proof and lists the premises that remain.

Use `same` with a `discharge` entry in [cards.json](../upstream/cards.json). Record the previous status, the scope of the proof and any earlier checked components. The builder requires an active matching statement, an audited theorem and a change to Solved on the same ID. For separately checked components, it verifies the source hashes and signatures. For an update consisting entirely of proofs for existing claims, the release check also requires the same set of IDs and rejects any other revision or status change. See the [clock estimates](../bounds/) for an example with an additional input on N81. The correspondence between mathematical hypotheses still needs review. If a proof needs stronger hypotheses or proves only part of a chip, keep the broader claim at its current status and link the narrower result separately.

## ResearchCircuit version

The project supplies the reviewed evidence and research history. ResearchCircuit supplies the Null Cone adapter, graph compiler, layout, HTML renderer and offline browser test. The release [lock](lock.json) records their file hashes. A local check reports which harness files have changed. Run the release check after updating the harness, even if the research files are unchanged. CI can verify the recorded project inputs and page without a sibling checkout.

The adapter loads the paper alignment from the pinned v5 export and the reviewed history through Clock windows from `cfc349a`. It uses only drawing coordinates and wire paths from `ed3339a` when the derived graph matches. The compiler replays the later cards, dependencies, contributions and proof records from [releases.json](releases.json). The interface lives in the harness at `research_circuit/viewer/reader.html`. The working page can be rebuilt from scratch.

## Local check

Run from the repository root. Building needs full Git history, Python 3.11, Lean 4.36.0, Node with Playwright and Chromium, and the ResearchCircuit reader and Null Cone adapter. The default harness location is `../CyclicHRT/ResearchCircuit`. Set `RESEARCH_CIRCUIT` to use another checkout and `LEAN` to use a specific compiler.

~~~sh
python3.11 -B scripts/release_reader.py
python3.11 -B scripts/reader.py check
~~~

The second command only checks the recorded inputs and output. On a fresh clone, enable the main-branch pre-push check with `git config --local core.hooksPath .githooks` if the repository has no other hooks. GitHub Actions checks the pushed tree and pull requests without deployment credentials.

## Publish

Commit the reviewed sources and mappings locally. Keep the working tree clean apart from the generated page and lock file. From the publishing machine with the matching OpenPhysicsWebsite checkout and SSH access, use the release command for the public push.

~~~sh
python3.11 -B scripts/release_reader.py --publish "$OPENPHYSICS_HOST"
~~~

This command rebuilds and tests, commits the generated files if changed, checks the exact outgoing tree and pushes it to main. It verifies the remote revision before deploying the reader and updating only its script hash in the website policy. It checks the served bytes and policy before confirming the install.

A plain Git push checks freshness when the hook is installed. It leaves the website alone. If the push succeeds and deployment fails, the repository can be ahead of the live page. After correcting the failure, retry the deployment with `python3.11 -B scripts/publish_reader.py --apply "$OPENPHYSICS_HOST"`. Running that command without `--apply` only previews the policy change.
