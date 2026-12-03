# The 95 residue class

Write b=120n+215, c=1032n+1917 and r=1075n+1926. The geometry proves the predicted complex generic rank r for every n≥0 from the one shared mixed cap `Aug 10 240 191 149 0 45 2001`. The class-71 proof uses the very same cap.

Eight full normal packets at height 5n+1 leave a fractional packet with 72n+133 third coordinates and 75n+134 marks. For n=0 the published one-normal theorem supplies the seed at (10,215,133) with 134 marks. For n=1 the published partial marked-packet theorem uses height six, four groups, and 209 marks at middle width 335. The two-period step uses the common left interaction and appends 14 third coordinates to the right side. Its pure rectangle has parameters a=10, b=240, c=14, f=10 and k=1. The incidence constraint is 10·14≤240. Consequently the shared cap suffices for every step, with no additional finite certificate.

At b=215 the dimension-count plateau runs from c−9 through c. For all n≥1 it runs from c−8 through c. The difference occurs because the lower threshold crosses an integer precisely at n=1. Projection of the verified top witness proves the predicted generic rank throughout the plateau. For example, 10 × 215 × k has generic rank 1926 for 1908≤k≤1917, and 10 × 335 × k has generic rank 3001 for 2941≤k≤2949.

`FriedlandNinetyFiveMixed.all_class95` is the rounded-endpoint entry point. `FriedlandNinetyFiveMixed.plateau_count` gives the sharp dimension-count interval without a cap hypothesis. `FriedlandNinetyFiveMixed.all_class95_plateau` gives the full rank conclusion using the shared cap.

Both Lean modules were checked with warnings treated as errors and the three standard project axioms. The checked class-71 period recurrence is the sole direct project dependency of the main geometry module.
