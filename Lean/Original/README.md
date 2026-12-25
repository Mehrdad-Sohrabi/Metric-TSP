# Build and verify

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or newer. Run these commands from this directory.

```bash
lake exe cache get
lake build
bash check.sh
```

For the extended checks, run `bash scripts/audit.sh` from this directory in a full repository checkout. See the [verification guide](verification/README.md) for details.
