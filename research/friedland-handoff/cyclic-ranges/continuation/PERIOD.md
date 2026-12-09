# Generic ranks across 597 middle widths

For every integer $b$ from 193 through 789, put $c=\lfloor43(b+8)/5\rfloor$. The generic complex rank of $10\times b\times c$ is $\lceil 10bc/(b+c+8)\rceil$. In particular, the interval from 670 through 789 contains a proved representative of every residue modulo 120. [Range and residue theorems](FriedlandRounded789.lean)

The additional cyclic certificate gives rank 6,656 at $10\times743\times6458$. The previously established packet constructions verify every subsequent width through 789. Lean checks all 46 rows and combines them with the theorem through 742. The separate full-plateau theorem covers 193 through 536. [Endpoint at 743](endpoints/Friedland743.lean) · [Widths 744 through 789](FriedlandTo789.lean) · [Full plateaus](FriedlandPlateaus536.lean)

## Replay

From the continuation directory, build the earlier published prerequisites as described in the [base replay instructions](README.md). The following command checks the rounded line through 742, the 743 certificate, the tail through 789, and the two final theorems. It records the result in `verification-period.json` in the new build directory.

```sh
python3 replay_period.py /path/to/formal-conjectures /path/to/prior-range-build --lean /path/to/lean --build /path/to/new-range-build
```

All nine endpoint modules in the combined range work share the same cyclic foundation. The source manifests pin their input bytes, and the replay checks each declared theorem’s axiom report. [Base source manifest](inputs.json) · [Period extension manifest](period-inputs.json)
