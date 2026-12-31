# How the p = 12 certificates were generated, and how to generate them again

**You do not need this file to check the proof.** The Lean sources in `cert/P12Cert` are complete, and the Lean kernel
checks them without any of the programs described here. The programs are untrusted: they only propose certificates.

Everything below uses only files of this repository. No file of another project is needed. Comments that name
`Research/ExactOptimalityP11` or `Research/QinghuaExactOptimality` only record where a piece of code was first written.

All paths are relative to the root folder of this repository.

## Files

| Path | Content |
|---|---|
| `handoff/data/` | Numerical input: candidate layout, root certificate, anchors, vertices, improving direction |
| `generators/` | Programs that write the supporting proofs in `parts/` |
| `parts/`, `leaf/parts/` | Sources of `Base.lean` |
| `leaf/build_base.sh`, `leaf/mkbase_module.py` | Join these sources into `Base.lean` |
| `discovery/loc12m.cpp`, `discovery/mwr12_inc.h` | Far-field search program |
| `discovery/runs/eng12/opts_prod.txt` | Search options |
| `discovery/s12_export12.py`, `s13_export12.py`, `s13_gen12.py` | Exact replay of the search output and writing of the Lean modules |
| `discovery/s13_compose12.py`, `s13_fixloop12.sh`, `s13_install12.py`, `s13_build12.py` | Splitting of slow tasks, repeated splitting of single leaves, installation, build driver |
| `discovery/runs/eng12/prod/mfix/` | 31 leaves that were split again because they were too expensive or could not be exported |
| `discovery/data/tasks.csv` | The 3,338 tasks: nodes, relaxation leaves, search time in seconds |
| `discovery/data/plans.json` | Module of every task, and the order in which the modules were generated |
| `discovery/reproduce12.py` | Regenerates chosen tasks and compares them with the library |

## Requirements

- Linux on x86-64, Bash and a C++17 compiler. The original run used GCC 15.2.0.
- Python 3 with `sympy` and `mpmath`. The original run used Python 3.11.11, sympy 1.13.3 and mpmath 1.3.0. Only step 1
  needs the two packages.

The search uses floating-point arithmetic and is compiled for the processor at hand. On another computer it may take
different decisions and find a different certificate. Such a certificate is equally valid if Lean accepts it.

## Quick check

This regenerates five random tasks and compares them with the published library, word for word:

```bash
cd discovery
python3 reproduce12.py --random 5
```

The first call also compiles the search program and computes the skeleton, which takes about 5 minutes of processor
time. `--seed`, `--threads` and `--max-seconds` change the choice. Task numbers can be given instead of `--random`.

## Step 1. Supporting proofs, constants and acceptance boxes

```bash
for g in root sys ub stress fin; do python3 generators/gen_$g.py; done
python3 generators/gen_nf.py --inv 96
(
    cd discovery
    python3 export12.py ../handoff/data runs/ff12/loc12_consts.txt
    python3 acc12.py runs/ff12/loc12_consts.txt ../parts/H_nf.lean runs/acc/acc12
    python3 gen_acc_lean.py runs/acc/acc12.json ../leaf/parts/T4_acc.lean
)
bash leaf/build_base.sh
python3 leaf/mkbase_module.py
git diff --stat
```

This rewrites six files in `parts/`, the acceptance boxes in `leaf/parts/T4_acc.lean`, the constants of the search, and the module
`cert/P12Cert/Base.lean`. All other files in `parts/` and `leaf/parts/` are hand-written sources, some of them adapted from
earlier projects of the authors.

`git diff --stat` must print nothing: every file is reproduced exactly. `build_base.sh` also writes `leaf/TreeBase.lean`, the same
text as `Base.lean` without the module header.

## Step 2. Search program and skeleton

```bash
cd discovery
g++ -O2 -march=native -std=c++17 -pthread -o loc12m loc12m.cpp
D=runs/eng12/prod
./loc12m skel runs/ff12/loc12_consts.txt 14 8 $D/sk14 $(cat runs/eng12/opts_prod.txt)
sha256sum $D/sk14.skel $D/sk14.tasks
```

The skeleton divides the search region into 3,338 tasks. The number 8 is the number of threads. The expected hashes are

```text
6de4413133656356a1e82ab8c4a8043238f835aa043b3b7af53451caefd20740  runs/eng12/prod/sk14.skel
72d2fbda5adf4da765a4059e3340f5bf21cff4bf9f491b22c6f27c64c92b8abf  runs/eng12/prod/sk14.tasks
```

## Step 3. Search in the tasks

```bash
mkdir -p $D/emit
./loc12m emit runs/ff12/loc12_consts.txt $D/sk14.tasks 30 400000 $D/emit $(cat runs/eng12/opts_prod.txt) > $D/emit.log
```

Task 2327 needs more than the limit of 400,000 nodes, and task 2411 was very slow. Both were split. For `j` equal to
2327 and 2411, let `$D/split/t$j.task` hold the task with that number from `$D/sk14.tasks`. Then

```bash
./loc12m skel runs/ff12/loc12_consts.txt 8 8 $D/split/s$j $(cat runs/eng12/opts_prod.txt) skelroot=$D/split/t$j.task
mkdir -p $D/split/c$j
./loc12m emit runs/ff12/loc12_consts.txt $D/split/s$j.tasks 30 400000 $D/split/c$j $(cat runs/eng12/opts_prod.txt)
python3 s13_compose12.py $D/split/t$j.task $D/split/s$j.skel $D/split/c$j $D/emit/$j.txt
```

This gives 134 and 68 parts.

## Step 4. Lean modules

```bash
python3 s13_gen12.py skel $D/sk14.skel $D/lib/skel --mfix $D/mfix
python3 s13_gen12.py wave $D/sk14.skel $D/emit $D/lib/w00 --wave 0 --tasks LIST --mfix $D/mfix --nproc 8 --mmaxcost 900
python3 s13_gen12.py final $D/lib/skel $D/lib/final $D/lib/w00 $D/lib/w01 $D/lib/w02 $D/lib/w03
```

- The tasks were generated in four waves of 2,373, 416, 543 and 6 tasks. `data/plans.json` lists the tasks of every module and
  wave. `LIST` stands for the comma-separated task numbers of the wave.
- A relaxation leaf whose estimated kernel time was above 900 seconds, or that could not be exported, was split again by
  the search program (`s13_fixloop12.sh`). The results are in `runs/eng12/prod/mfix/`.
- In the last wave, `s13_gen12.py usplit $D/lib/w03 --umax 25000000` cut very large modules into several files.
- Every generated module states the date of its generation in one comment line. A module generated today differs from the
  published one in that line.

`s13_install12.py` copies the modules into `cert/P12Cert`, and `s13_build12.py` builds them with a limited number of
parallel jobs. The library is then checked by Lean as described in the [README](README.md).

## What was tested for this repository

On December 31, 2026 the programs in this repository were run in a separate folder that contained only these files, on the
computer of the original run.

| Test | Result |
|---|---|
| Step 1 | All generated files, constants, the 5 acceptance boxes and `Base.lean` identical |
| Step 2 | Search program identical to the original one; skeleton with 3,338 tasks identical |
| Tasks | 49 of 3,338 repeated, all identical |
| Split tasks | Skeletons of tasks 2327 and 2411 identical; task 2411 composed from its original parts, identical |
| `Front.lean`, `K00.lean` to `K02.lean` and `Final.lean` | Identical except for the date line |

The full search and the generation of the full library were **not** repeated. The published library itself is checked
completely by the Lean kernel.

## Cost of the original run

- Search: 669 hours of processor time, with up to 30 threads; 590 hours of it are in the published certificate.
- Search output: 11 GB. Generated Lean source: 11.5 GB.
- Lean build of the library: about 2,590 hours summed over all modules; see the [README](README.md).

## Changes made for this repository

Four programs were adapted on December 31, 2026. All other files are unchanged copies from the research workspace, except
for the additions listed below.

- `generators/gen_root.py`: a private path in a comment was removed.
- `discovery/s13_install12.py` and `discovery/s13_build12.py` find the library relative to this repository instead of a
  fixed private path.
- `discovery/s13_fixloop12.sh` uses `python3`, or the program named by the variable `PYTHON`.

Added: this file, `discovery/reproduce12.py`, `discovery/data/tasks.csv` (extracted from the logs of the original run) and
`discovery/data/plans.json` (the module plans written by `s13_gen12.py` in the original run, joined into one file).
