#!/usr/bin/env bash
# Prepare the pinned, read-only verification workflow. No fork or gh login.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
upstream=${OMA_UPSTREAM_DIR:-"$root/.left-to-solve/upstream"}
revision_file="$root/tools/upstream/REVISION"

for command in git curl python3 lake; do
  command -v "$command" >/dev/null || { printf 'Missing required command: %s\n' "$command" >&2; exit 1; }
done
read -r revision < "$revision_file"
[[ "$revision" =~ ^[a-f0-9]{40}$ ]] || { echo 'Invalid checker revision' >&2; exit 1; }

if [[ ! -d "$upstream/.git" ]]; then
  git init -q "$upstream"
  git -C "$upstream" remote add origin https://github.com/lefttosolve2/open-math-agents.git
  git -C "$upstream" config remote.origin.promisor true
  git -C "$upstream" config remote.origin.partialclonefilter blob:none
  git -C "$upstream" sparse-checkout init --cone
  git -C "$upstream" sparse-checkout set tools data
fi
if ! git -C "$upstream" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$upstream" fetch --depth=1 --filter=blob:none --no-tags origin "$revision"
  git -C "$upstream" switch --detach FETCH_HEAD
fi
if [[ "$(git -C "$upstream" rev-parse HEAD)" != "$revision" ]]; then
  printf 'The checker checkout is not at %s. Use a fresh OMA_UPSTREAM_DIR.\n' "$revision" >&2
  exit 1
fi
upstream=$(cd -- "$upstream" && pwd)
fc=${OMA_FC:-"$upstream/.oma/formal-conjectures"}
pin=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$upstream/data/catalog.json")
[[ "$pin" =~ ^[a-f0-9]{40}$ ]] || { echo 'Invalid formal-conjectures revision' >&2; exit 1; }

if [[ ! -d "$fc/.git" ]]; then
  git init -q "$fc"
  git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
fi
if ! git -C "$fc" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$fc" fetch --depth=1 --no-tags origin "$pin"
  git -C "$fc" switch --detach FETCH_HEAD
fi
if [[ "$(git -C "$fc" rev-parse HEAD)" != "$pin" ]]; then
  printf 'formal-conjectures is not at %s. Use a fresh OMA_FC.\n' "$pin" >&2
  exit 1
fi
(cd -- "$fc" && lake exe cache get)
printf 'Ready for local checks: checker %s, formal-conjectures %s\n' "$revision" "$pin"
