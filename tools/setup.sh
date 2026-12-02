#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
upstream="$root/.left-to-solve/upstream"
revision_file="$root/tools/upstream/REVISION"

if [[ ! -d "$upstream/.git" ]]; then
  mkdir -p -- "$(dirname -- "$upstream")"
  git clone --filter=blob:none --single-branch --branch main --no-checkout \
    https://github.com/lefttosolve2/open-math-agents.git "$upstream"
fi

if [[ ! -f "$upstream/tools/oma.sh" ]]; then
  revision=main
  if [[ -f "$revision_file" ]]; then
    read -r revision < "$revision_file"
    [[ "$revision" =~ ^[a-f0-9]{40}$ ]]
  fi
  git -C "$upstream" switch --detach "$revision"
fi

cd -- "$upstream"
exec bash tools/oma.sh setup
