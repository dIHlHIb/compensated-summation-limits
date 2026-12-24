#!/bin/sh
# Reproduces the numbers of the paper. Well under a minute.
set -e
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/src"
: "${CC:=cc}"
for case in "8 0" "11 0" "24 0" "24 8" "53 0" "53 10" "53 23" "53 24" "53 40"; do
    set -- $case
    echo "p=$1 D=$2"
    python3 limits.py "$1" "$2"
done
python3 test_limits.py
out=$(mktemp -d)
"$CC" -std=c99 -O2 exhaustive.c -o "$out/exhaustive"
"$CC" -std=gnu99 -O2 -ffp-contract=off replay.c -o "$out/replay" -lm
search() {  # precision, sign, expected first failures for D = 0, 1, ...
    p=$1; sign=$2; shift 2
    D=0
    for want in "$@"; do
        "$out/exhaustive" "$p" "$D" "$sign" "$want"
        D=$((D + 1))
    done
}
search 5 0 11 8 6 5 4 3
search 6 0 14 10 8 6 5 4 3
search 7 0 20 14 10 8 6
search 7 1 20 15 11 8 6 5
for D in 24 23 10 0; do
    "$out/replay" "$D" 0
    "$out/replay" "$D" 1
done
rm -f "$out/exhaustive" "$out/replay"
rmdir "$out"
echo "done, every check passed"
