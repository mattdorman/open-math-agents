# One mixed cap for the remaining Friedland sectors

The augmented cap is `Aug 10 240 191 149 0 45 2001`. It reuses the binary sample from the class-70 proof. The sole geometric change is to promote one existing product to an ordinary tangent point. Its raw sample index is 1 and its position in the previous normalized sample list is 148, with zero-based indexing.

The old and new systems have the same 2,150 common product samples. Of these, 1,920 are the pinned coordinate matrix units in a ten-by-240 plane. The 230 additional rank-one products leave a 250-dimensional common matrix annihilator. Promoting the point leaves those equations intact. The 149 selected ordinary contractions each have a two-dimensional normal, and the 45 extra middle-fibre contractions each have a ten-dimensional normal. This gives 748 scalar degrees of freedom.

The three relation groups have ordinary and extra occupancies (50,15), (50,15), and (49,15). Their binary normal matrices have 250 rows each and ranks 250, 250 and 248. The stacked system has 748 independent columns on 750 rows. A third-factor matrix can therefore use 149+45−3=191 independent coordinates. The common-product specialization and integral lifting of the weighted normal matrix give the complex augmented span.

## Replay

The script `verify_cap71.py` reads the compact input `cap71-certificate.json`. It reconstructs the physical coordinate sample, the individual normal spaces, the three relations, and all bits of `Sector71Data.lean`. It also writes a verification record next to the script. The replay uses Python 3 and its standard library.

```sh
python3 -B verify_cap71.py
python3 -B verify_delta.py
```

The incremental verifier computes two explicit binary covectors of length 250. They kill all 246 former columns of the third group and their values on the two newly added columns form the identity matrix of order two. The certificate thus identifies both newly obtained dimensions. As an additional numerical check, promoting raw sample 14 gives the same number of marked points to all three groups and fills the last two rows. This stronger optional cap has 150 ordinary points, 45 extra middle fibres, and a 192-dimensional third side.
