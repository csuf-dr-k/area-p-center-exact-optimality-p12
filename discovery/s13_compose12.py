# p = 12 port (discovery/port_gen.py) of Research/ExactOptimalityP11/discovery/s13_compose.py (engine name only).
"""S0013 (2026-12-15): compose one task's emit stream from a sub-skeleton and the emit streams of its frontier boxes.

usage: python3 -I s13_compose.py TASKFILE SKELFILE SUBEMITDIR OUTFILE
TASKFILE holds the task (TASK id / ROOT box), SKELFILE is the output of `loc12m skel ... skelroot=TASKFILE` (a ROOT
line, the root-to-frontier stream with `X fid` frontier markers, END), SUBEMITDIR holds `loc12m emit` outputs <fid>.txt
for the frontier boxes.  The output is the task's stream in the format of `loc12m emit` (each `X fid` replaced by the
stream of frontier box fid), so s13_gen.py exports and re-checks it like any other task.  Fails if a frontier stream
is missing, CAPPED, has FAILNODE, or the roots disagree.
Own code.
"""
import sys, os, re
taskf, skelf, subd, outf = sys.argv[1:5]
tl = open(taskf).read().split('\n')
tid = int(tl[0].split()[1]); root = tl[1]
assert tl[0].startswith('TASK') and root.startswith('ROOT')
sk = open(skelf).read().rstrip('\n').split('\n')
assert sk[0] == root, 'skeleton root differs from the task root'
assert sk[-1] == 'END'
body = sk[1:-1]
out = ['TASK %d' % tid, root]
agg = dict(explored=0, tree=0, M=0, fail=0, sec=0.0); nsub = 0
for l in body:
    if l.startswith('X '):
        fid = int(l.split()[1]); nsub += 1
        sl = open(os.path.join(subd, '%d.txt' % fid)).read().rstrip('\n').split('\n')
        end = sl[-1]
        m = re.match(r'ENDTASK (\d+) explored (\d+) tree (\d+) M (\d+) fail (\d+) sec ([\d.]+)$', end)
        assert m and int(m.group(1)) == fid, 'bad ENDTASK in %d' % fid
        assert int(m.group(5)) == 0 and 'CAPPED' not in sl and 'FAILNODE' not in sl, 'frontier %d not closed' % fid
        for k, g in (('explored', 2), ('tree', 3), ('M', 4)):
            agg[k] += int(m.group(g))
        agg['sec'] += float(m.group(6))
        assert sl[0] == 'TASK %d' % fid and sl[1].startswith('ROOT')
        out.extend(sl[2:-1])
    else:
        out.append(l)
out.append('ENDTASK %d explored %d tree %d M %d fail 0 sec %.1f' % (tid, agg['explored'], agg['tree'], agg['M'], agg['sec']))
open(outf, 'w').write('\n'.join(out) + '\n')
print('composed task %d from %d frontier streams: %s' % (tid, nsub, out[-1]))
