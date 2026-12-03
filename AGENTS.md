# Working on Left to Solve

- Work on one target at a time. Record the exact upstream problem ID, declaration and import before proving anything. Check upstream for an already merged proof or an open PR adding the exact same proof path before duplicating work.
- Keep scratch files, computations and partial results in `work/`. A witness check, bounded subcase or informal argument is not a proof of an unrestricted upstream target. Do not copy one into `proofs/` or label it ready.
- Put a complete candidate at `proofs/<id>.lean`. Use the exact upstream import and `theorem OMA.solution : type_of% @<decl>` (or the upstream-prescribed disproof/answer form). No `sorry`, `admit`, or extra axioms.
- From this repo, run `bash tools/setup.sh` once to prepare the official checker and dependencies, then `bash tools/check-submissions.sh <id>`. Call a file verified only when the official checker accepts that exact file with the permitted axiom set. Report the target ID, commit or file digest, and any prerequisite. If the checker is unavailable, mark the result unverified; a standalone Lean compile is not an alternative.
- Do not run `oma.sh submit`, `send`, or the site's signed submission API when asked only to prepare or verify proofs. Recheck upstream status and dependencies before any authorized submission.
