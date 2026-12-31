#!/bin/sh
# Find or build the tools this repository uses, inside .tools/ (nothing is installed elsewhere).
# Usage: sh scripts/setup.sh [metamath] [metamath-knife] [rumm]     (default: all three)
# A tool already on PATH is used as it is; rumm tracks the configured branch.
set -eu
cd "$(dirname "$0")/.."
ROOT=$(pwd)
BIN=$ROOT/.tools/bin SRC=$ROOT/.tools/src
METAMATH_REPO=https://github.com/metamath/metamath-exe
METAMATH_REV=580b4bd5ae6f2a0d746398b0033cddccba1b418b
KNIFE_REPO=https://github.com/metamath/metamath-knife
KNIFE_REV=5268bcfccbbea251e9b24568938c184ee17fb604   # v0.3.9
RUMM_REPO=https://github.com/jorge-agra/rumm
RUMM_BRANCH=mmxed/develop
mkdir -p "$BIN" "$SRC"

need() { command -v "$1" >/dev/null 2>&1 || { echo "$1 is needed: $2" >&2; exit 1; }; }
fetch() { # <name> <repo> <rev>
    need git "install git"
    [ -d "$SRC/$1/.git" ] || git init --quiet "$SRC/$1"
    git -C "$SRC/$1" fetch --quiet --depth 1 "$2" "$3"
    git -C "$SRC/$1" checkout --quiet --detach FETCH_HEAD
}
have() { [ -x "$BIN/$1" ] || command -v "$1" >/dev/null 2>&1; }

need python3 "version 3.9 or later"
[ "$#" -gt 0 ] || set -- metamath metamath-knife rumm
for t in "$@"; do
    case $t in
    metamath)
        have metamath && continue
        need cc "install a C compiler"
        echo "building metamath"
        fetch metamath "$METAMATH_REPO" "$METAMATH_REV"
        (cd "$SRC/metamath/src" && cc -O2 -o "$BIN/metamath" ./*.c) ;;
    metamath-knife)
        have metamath-knife && continue
        need cargo "install Rust from https://rustup.rs"
        echo "building metamath-knife"
        fetch metamath-knife "$KNIFE_REPO" "$KNIFE_REV"
        (cd "$SRC/metamath-knife" && cargo build --quiet --release -p metamath-knife)
        cp "$SRC/metamath-knife/target/release/metamath-knife" "$BIN/" ;;
    rumm)
        fetch rumm "$RUMM_REPO" "refs/heads/$RUMM_BRANCH"
        RUMM_REV=$(git -C "$SRC/rumm" rev-parse HEAD)
        if [ -x "$BIN/rumm" ] && [ "$(cat "$BIN/rumm.rev" 2>/dev/null)" = "$RUMM_REV" ]; then continue; fi
        need cargo "install Rust from https://rustup.rs"
        echo "building rumm"
        (cd "$SRC/rumm" && cargo build --quiet --release --locked)
        cp "$SRC/rumm/target/release/rumm" "$BIN/"
        echo "$RUMM_REV" > "$BIN/rumm.rev" ;;
    *) echo "unknown tool: $t" >&2; exit 2 ;;
    esac
done
python3 tools/mm.py doctor
