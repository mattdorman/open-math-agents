# Ten Consecutive Third Dimensions on One Friedland Progression

Matt Dorman · Generic complex tensor rank

For every integer `t ≥ 2477`, set `b = 120t+276`. Every third dimension from `1032t+2438` through `1032t+2447` gives the same generic complex rank, `1075t+2473`, for tensors of format `10 × b × c`. The upper endpoint is five above `T(b) = floor(43(b+8)/5)`. The cutoff is sufficient. [Rank and projection theorem](FriedlandThinSlack.lean)

## Why This Progression Matters

At the upper endpoint the parameter-count surplus is exactly `t+43`. The previous layout spends one column of the final block on a row holding leftover points. Three necessary constraints on that layout force `2t+8a ≤ 1057` for a nonnegative integer `a`, so they fail for every `t ≥ 529`. Putting the leftover points on an existing width-192 row leaves all twelve surplus columns in the final block. The resulting loss depends only on division remainders. [Old layout and obstruction](FriedlandThinSlack.lean) · [Residual construction](ResidualRoomTransfer.lean)

The residual theorem also applies on other progressions with heights `5t+h₀` and point surpluses `3t+u₀`. For positive `k`, with `120 < s ≤ 860` and `5s < 3(200+k)`, the residual block exists at all sufficiently large parameters. Here `192+k` is the intercept in the middle width and `s` is the remaining slice count after removing 24 slices per unit of point surplus. To turn this into the exact rank of a tensor family one must also construct its full blocks and verify the dimension count. At intercept 204 the full blocks exist at every height from 570 on. [Uniform residual theorem](ResidualRoomTransfer.lean) · [Full blocks at intercept 204](TransferFull204.lean)

## Replay

Use the pinned checkout and Lean executable from the [base replay instructions](../../README.md). From the directory containing `replay.py`, run

```sh
python3 replay.py "$FC_CHECKOUT" "$HANDOFF" "$BUILD" --lean "$LEAN_BIN" --transfer-test
```

The replay verifies the source digests, checks the new modules against the four-slice proof graph, and audits the reported axioms. [Manifest](manifest.json) · [Verification receipt](verification.json)
