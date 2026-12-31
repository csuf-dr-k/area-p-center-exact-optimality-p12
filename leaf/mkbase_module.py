#!/usr/bin/env python3
"""Write cert/P12Cert/Base.lean, the Base module of the P12Cert library: leaf/TreeBase.lean (assembled by
leaf/build_base.sh) with a module header in place of its `import Mathlib` line.  p = 12 counterpart of
Research/ExactOptimalityP11/leaf/mkbase_module.py (own code)."""
import hashlib
from pathlib import Path
proj = Path(__file__).resolve().parent.parent
src = (proj / 'leaf/TreeBase.lean').read_text()
assert src.startswith('import Mathlib\n')
body = src[len('import Mathlib\n'):]
h = hashlib.sha256(src.encode()).hexdigest()
hdr = ('module\n\npublic import Mathlib\n\n/-! # P12Cert.Base\n\n`leaf/TreeBase.lean` without its `import` line,\n'
       'sha256 %s.\nAll parts of `P12Main.lean`, the leaf checker, the far-field tree checker and the acceptance boxes.\n'
       'Written by `leaf/mkbase_module.py`.\nNo `sorry`, no `admit`, no `axiom`, no `native_decide`. -/\n\n'
       'set_option linter.mathlibStandardSet false\n\n@[expose] public section\n' % h)
(proj / 'cert/P12Cert').mkdir(parents=True, exist_ok=True)
(proj / 'cert/P12Cert/Base.lean').write_text(hdr + body + '\nend\n')
print('wrote cert/P12Cert/Base.lean from TreeBase', h[:16])
