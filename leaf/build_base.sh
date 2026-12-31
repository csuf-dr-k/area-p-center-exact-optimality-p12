#!/bin/bash
# Assemble leaf/TreeBase.lean (all parts of P12Main.lean, the leaf checker, the far-field tree checker and the
# acceptance boxes) from project parts.  The P12Cert library's Base module is this file with a module header
# (leaf/mkbase_module.py).  p = 12 counterpart of Research/ExactOptimalityP11/leaf/build_base.sh.
renice -n 19 -p $$ >/dev/null
cd "$(dirname "$0")/.." || exit 1
/usr/bin/python3 -I generators/build.py leaf/TreeBase.lean parts/A_defs.lean parts/B_iv.lean parts/C_qpoly.lean \
  parts/C_rootdata.lean parts/C_root.lean parts/C_sys.lean parts/C_cand.lean parts/D_geom.lean parts/E_ub.lean \
  parts/F_stress.lean parts/G_fin.lean parts/H_nf.lean parts/M_reduce.lean leaf/parts/N_gen.lean \
  leaf/parts/L0_pig.lean leaf/parts/L1_dual.lean leaf/parts/L2_geo.lean leaf/parts/L3_step.lean \
  leaf/parts/L4_side.lean leaf/parts/L5_tip.lean leaf/parts/L6_leaf.lean leaf/parts/T2_glue.lean \
  leaf/parts/T3_ntree.lean leaf/parts/T4_acc.lean "$@"
