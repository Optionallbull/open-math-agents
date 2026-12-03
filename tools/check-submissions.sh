#!/usr/bin/env bash
# Check proofs in this repository without adding them to the upstream batch.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
upstream=${OMA_UPSTREAM_DIR:-"$root/.left-to-solve/upstream"}

if (( $# == 0 )); then
  shopt -s nullglob
  files=("$root"/proofs/*.lean)
  for file in "${files[@]}"; do
    id=${file##*/}
    set -- "$@" "${id%.lean}"
  done
fi

if (( $# == 0 )); then
  printf '%s\n' 'No submission candidates in proofs/. Research in work/ is not a submission.' >&2
  exit 1
fi

id_pattern="^[A-Za-z0-9_.'-]{1,200}$"
for id in "$@"; do
  if [[ ! "$id" =~ $id_pattern ]] || [[ ! -f "$root/proofs/$id.lean" ]]; then
    printf 'Missing or invalid candidate: %s\n' "$id" >&2
    exit 1
  fi
done

if [[ ! -f "$upstream/tools/oma.sh" || ! -f "$upstream/data/catalog.json" ]]; then
  printf '%s\n' 'Official upstream checkout is not ready. Run bash tools/setup.sh first.' >&2
  exit 1
fi

cd -- "$upstream"
mkdir -p .oma proofs
if ! mkdir .oma/personal-proof-check.lock; then
  printf '%s\n' 'Another check is using this checkout. Wait for it to finish.' >&2
  exit 1
fi
staged=
cleanup() {
  if [[ -n "$staged" ]]; then rm -f -- "$staged"; fi
  rmdir -- .oma/personal-proof-check.lock
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
unset OMA_CHECK OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
export OMA_CHECK_GIT_SOURCE=1
failed=0

for id in "$@"; do
  dest="proofs/$id.lean"
  source="$root/$dest"
  if [[ -e "$dest" || -L "$dest" ]]; then
    if ! cmp -s -- "$source" "$dest"; then
      printf 'Refusing to overwrite a different upstream checkout file: %s\n' "$dest" >&2
      failed=1
      continue
    fi
  else
    staged=$dest
    cp -- "$source" "$staged"
  fi

  # Do not trust an old verdict if the checker dies before writing a new one.
  rm -f -- .oma/verdict.json
  if bash tools/oma.sh check "$id" && python3 -I - "$dest" <<'PY'
import json, sys
with open(".oma/verdict.json", encoding="utf-8") as f:
    v = json.load(f)
if v.get("file") != sys.argv[1] or v.get("verdict") != "accepted":
    raise SystemExit("missing accepted verdict for the requested proof")
print(f'Checked {v["file"]} (prerequisite: {v.get("prerequisite") or "none"})')
PY
  then :; else failed=1; fi

  if [[ -n "$staged" ]]; then rm -f -- "$staged"; staged=; fi
done

exit "$failed"
