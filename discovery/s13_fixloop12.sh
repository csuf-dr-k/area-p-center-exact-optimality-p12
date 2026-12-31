#!/bin/bash
# p = 12 port (discovery/port_gen.py) of Research/ExactOptimalityP11/discovery/s13_fixloop.sh.
# S0013: alternate generator runs and engine re-splits (option nomroot) until no relaxation leaf fails export.
# usage: s13_fixloop.sh OUTDIR ROUNDS GENERATOR-ARGS...   (OUTDIR must be the generator's output directory;
#        run from discovery/ at niceness 19; MFIX directory runs/eng/s13/mfix)
D=runs/eng12/prod; OUT=$1; ROUNDS=$2; shift 2
PY=${PYTHON:-python3}
mkdir -p $D/mfix
for r in $(seq 1 $ROUNDS); do
  rm -rf $OUT
  OMP_NUM_THREADS=1 nice -n 19 $PY -I s13_gen12.py "$@" --mfix $D/mfix > $OUT.log.$r 2>&1
  tail -2 $OUT.log.$r
  [ -f $OUT/mfix.tasks ] || { echo "round $r: no relaxation leaf left to re-split"; exit 0; }
  TMP=$OUT.mfix_tmp; rm -rf $TMP; mkdir -p $TMP
  nice -n 19 ./loc12m emit runs/ff12/loc12_consts.txt $OUT/mfix.tasks 8 400000 $TMP $(cat $D/../opts_prod.txt) nomroot > $OUT.eng.$r 2>&1
  $PY -I -c "
import json, shutil
m = json.load(open('$OUT/mfix_map.json'))
for n, v in m.items():
    shutil.copy('$TMP/%s.txt' % n, '$D/mfix/%s.txt' % v['key'])
print('round $r: re-split', len(m), 'boxes')
"
done
echo "rounds exhausted"; exit 1
