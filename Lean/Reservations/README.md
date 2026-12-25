# Build and verify

Use Linux with Bash, Git, [elan](https://github.com/leanprover/elan), and GNU `sha256sum`. Both Lake projects pin Lean 4.36.0. Run these commands from this directory. The first build needs network access, substantial disk space and several hours.

## Verify both projects

```bash
(cd Ratio && lake exe cache get)
(cd Algorithm && lake exe cache get)
bash check.sh
```

The two builds have overlapping module names. Keep the directories separate. The script checks the source hashes, builds the targets, checks the final statements, audits the axioms and runs kernel replay. Each project writes its own `Audit.jsonl`. A successful run exits with status zero and prints `Kernel replay succeeded.` for each project.

## Verify one project

```bash
bash check.sh ratio
bash check.sh algorithm
```

Choose the first command for the integrality ratio or the second for the polynomial-time algorithm. To reduce peak memory usage, set `LEAN_NUM_THREADS=1` before the command.
