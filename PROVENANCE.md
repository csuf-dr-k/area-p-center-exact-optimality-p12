# Provenance

- Original project: `Research/ExactOptimalityP12` in the authors' private Lean workspace.
- Formalization: 2026-12-11 to 2026-12-23. First complete verification of `P12.p12_claims`: 2026-12-23
  14:54:00 UTC, taken from the project's verification journal (local system clock).
- The files under `cert/` are byte-for-byte the verified sources. `provenance/P12Cert_MANIFEST.sha256` lists their
  SHA-256 values. The SHA-256 of that manifest is
  `93ad61552e51ad8365370a22d04e860d23ac1eb37d997b8ce39404b71ec0d3c3`.
- `lake-manifest.json` pins the dependency revisions used for the verification; only the package name was changed.
  `lakefile.toml` was written for this repository.
- The logs in `verification/` are unmodified. Paths in them refer to the original workspace, where `Final.lean` is
  `Research/ExactOptimalityP12/cert/P12Cert/Final.lean`.
- The documentation, `verify.sh` and `scripts/Audit.lean` were written for this repository.

The complete research history is kept separately and privately. Git timestamps alone are not proof of
priority.

# Publication provenance

## Replication

On December 31, 2026 the researcher, Pawel Kalczynski, reported that the replicability of the exact proof for
p = 12 is confirmed. This entry records that report. The logs of that run are not included here.
The records in `verification/` remain the evidence of the original verification.
Replication is not an independent human review of the mathematics.

## Publication changes

Baseline commit before the publication changes: `486247e1c52cc1e2978e9da8babca0586a85416d`

On December 31, 2026, `README.md` was rewritten in the format of the p <= 10 repositories, and `CITATION.cff`,
`REFERENCES.md` and this file were updated. The programs and data that generated the certificates were added;
`REGENERATION.md` describes them, the changes made to four of them, and the tests. The `PUBLICATION_SHA256SUMS` entries
were refreshed. The Lean library, dependency pins, verification scripts, research report and verification records are
unchanged from the baseline commit.

After the release, the DOI was added to `README.md`, `CITATION.cff` and this file, and
their `PUBLICATION_SHA256SUMS` entries were refreshed. Release `v1.0.0`: commit `cc26e1f9d213d02320577efa6efeb47b737a0b7d`, DOI 10.5281/zenodo.25836245.

Git timestamps alone are not proof of public priority.
