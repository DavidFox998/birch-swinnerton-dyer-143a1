#!/bin/sh
# Steward BSD gate (per brick). Run from the project root: sh gate.sh
# Toolchain pin; clean build exit 0; sorry 0 two ways (token grep, and no sorryAx in any axiom list);
# native_decide nowhere; #print axioms on every theorem, trio only (propext, Classical.choice, Quot.sound);
# no import of any house module (Towers.*), no Mathlib.
set -u
export ELAN_NO_OVERRIDE_NOTICE=1
fail=0
echo "toolchain: $(cat lean-toolchain)"; lean --version
[ "$(cat lean-toolchain)" = "leanprover/lean4:v4.12.0" ] || { echo "FAIL pin"; fail=1; }
rm -rf .lake/build
start=$(date +%s); lake build; rc=$?
echo "build exit $rc, $(( $(date +%s) - start ))s"; [ $rc = 0 ] || fail=1
s=$(grep -rnwE "sorry|admit" StewardBSD | wc -l); n=$(grep -rn native_decide StewardBSD | grep -v "^StewardBSD/Commands.lean" | wc -l)
a=$(grep -rnE "^ *axiom " StewardBSD | wc -l); im=$(grep -rnE "^import (Towers|Mathlib)" StewardBSD *.lean | wc -l)
echo "sorry/admit tokens: $s  native_decide: $n  axiom declarations: $a  house/Mathlib imports: $im"
[ "$s" = 0 ] && [ "$n" = 0 ] && [ "$a" = 0 ] && [ "$im" = 0 ] || fail=1
python3 -I - <<'P'
import re, glob
out = ['import StewardBSD']
for f in sorted(glob.glob('StewardBSD/*.lean')):
    stack = []
    for line in open(f, encoding='utf-8'):
        m = re.match(r'^namespace (\S+)', line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'^end (\S+)', line)
        if m and stack and stack[-1] == m.group(1): stack.pop(); continue
        m = re.match(r'^(theorem|kernel_decide) (\S+)', line)
        if m: out.append('#print axioms ' + '.'.join(stack + [m.group(2)]))
open('gate-axioms.lean', 'w').write('\n'.join(out) + '\n')
P
lake env lean gate-axioms.lean > gate-axioms.out 2>&1 || fail=1
listed=$(grep -c '^#print axioms' gate-axioms.lean); printed=$(grep -c -e 'does not depend on any axioms' -e 'depends on axioms' gate-axioms.out)
bad=$(grep 'depends on axioms' gate-axioms.out | sed 's/.*\[//; s/\]//' | tr ',' '\n' | sed 's/ //g' | grep -v -x -e propext -e Classical.choice -e Quot.sound | wc -l)
sx=$(grep -c sorryAx gate-axioms.out)
echo "axioms: listed $listed, printed $printed, outside the trio $bad, sorryAx $sx"
[ "$listed" = "$printed" ] && [ "$bad" = 0 ] && [ "$sx" = 0 ] || fail=1
cat gate-axioms.out
h=../Towers/BSD/BSD_SchaeferBL5Assembly.lean
if [ -f "$h" ]; then sed -n 96,111p "$h" | cmp -s - HYPOTHESES-VERBATIM.txt && echo "verbatim inputs: match (BL5Assembly.lean:96-111)" || { echo "FAIL verbatim inputs"; fail=1; }; else echo "verbatim inputs: house file not present, check skipped"; fi
[ $fail = 0 ] && echo "GATE: PASS" || { echo "GATE: FAIL"; exit 1; }
