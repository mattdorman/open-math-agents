# Three Friedland generic complex ranks

The predicted ranks hold at the largest third dimension on each of these rank plateaus.

| Middle dimension | Third dimension | Generic rank | Prime | Private rank | Nonzero shared minors |
| ---: | ---: | ---: | ---: | ---: | --- |
| 670 | 5,830 | 6,002 | 30,011 | 680 | 16,046 and 5,504 |
| 671 | 5,839 | 6,011 | 36,067 | 680 | 13,574 and 9,949 |
| 695 | 6,045 | 6,226 | 18,679 | 714 | 17,672 |

The first dimension is ten. The third dimension in each row also equals `floor(43(b+8)/5)`. The certified generic rank holds at each lower ordered third dimension on the same dimension-count plateau by projecting the spanning tangent onto those coordinates.

## Independent replay

The complete input for all three witnesses is the 706-byte file `certificates.txt`. The verifier requires a C++17 compiler and its standard library.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates.txt
```

Each line of output gives the ranks, determinants and selected rows of the reduced systems. The input records the ten first-axis exponents, exceptional gap lengths in the second-axis exponents, and a short list of packet shapes. All unlisted cyclic gaps have length nine.

## How the rank check works

For a proposed rank r and primitive r-th root ω in the specified prime field, choose first and second tensor factors with entries `ω^(t α[i])` and `ω^(t β[j])` at mark t. Every color α[i]+β[j] modulo r occurs. The Fourier color equations reduce the space of matrices orthogonal to these r outer products to D=10b−r free coordinates. The first and second tangent-arm equations at the identity mark have rank 10+b−2. Their kernel has dimension h=D−(10+b−2), equal to 20, 20 and 21 in the three cases. The kernel at mark t has the same basis twisted by the inverse character of each free cell's color.

A packet with u groups and v shared marks uses 34 private marks per group. Its relation matrix W has one row per group, supported with coefficient one on its own private marks and all v shared marks. Eliminating each ordinary private block leaves D−34h quotient rows per group. The verifier checks that the resulting u(D−34h) by hv matrix has full column rank. The schedules are seventeen 10/9 packets and one 2/1 packet at b=670, eight 20/19 packets and one 12/11 packet at b=671, and thirty-six 5/2 packets and one 1/0 packet at b=695. Here u/v means u groups with v shared marks. Translating the mark indices preserves the packet rank.

Take the third factors as the rows of a basis matrix Z for the kernel of the block-diagonal relation matrix. It has r rows and the required third dimension many independent columns. For a dual tensor annihilating the Jacobian, varying third factors puts all matrix slices in the common color annihilator. Contracting the slices against Z gives one matrix at each mark in its tangent-arm kernel. These matrices satisfy the W-relations since WZ=0. The injectivity checked above forces every contracted matrix, hence every original slice, to vanish. Thus the Jacobian is surjective over the finite field.

Lifting the chosen factor entries to integers preserves a nonzero Jacobian minor over the complex numbers. The rank-r parameterization therefore attains a nonempty Zariski-open subset. The dimension bound (r−1)(10+b+c−2)<10bc rules out a smaller generic rank.

The recorded finite-field parameter surpluses for b=670, 671 and 695 are 16, eight and 298, respectively.
