# Original closing-prefix bound: third coefficient at most10

For `Right228 R 0`, with every row containing at least five coefficients,
\[
R_0[0]=2,\ R_0[1]=0 \quad\Longrightarrow\quad R_0[2]\le10.
\]
The endpoint is `N76RightPrefix205Successor.right228_prefix20_third_le10`.

The accepted source retains the previous two public statements and proof bodies verbatim. In particular, prefix \((2,0,5)\) permits only fourth coefficients \(9,15,16,17,18\), so \((2,0,5,6)\) is excluded.

## Evidence

- [Exact accepted source](RightPrefix205Successor.lean.txt)
- [Text evidence, input manifests, source delta, logs and independent reviews](text_evidence.zip)
- [P196_RightPrefix20_ThirdBound_Verified_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_18c01718f0e88191aa709d3b8729a6e2&account_id=personal): complete source/object archive, including all107 dependency pairs
- [Earlier accepted prefix205 proof and retained failed attempts](https://github.com/taco-jpg/p196-algorithm/tree/c60c5394f2416033f2e3aeaca3bd1b7d8eeb186e/reports/research/AAECRightPrefix205Successor)

Strict Lean4.19.0 compilation exited0 in4.486835535 seconds. Official same-object kernel replay exited0 in1.288638854 seconds. All107 dependency source/object pairs remained unchanged; there were no dependency rebuilds. The only endpoint axioms are the standard `propext`, `Classical.choice`, and `Quot.sound`.

The proof uses the actual row227-to0 closing edge, the actual row226-to227 high edge, and the genuine suffix carries. It assumes neither fixed width17 nor correctness of a CSP trace.

| Item | SHA256 |
| --- | --- |
| Accepted source | ea83ccb8f6879ac549fc85b5b738f8853130ad7412b5b9ff2702c5d243775585 |
| Replayed object | a64054abd83a85583f6ed8cf6069ec0ec414adcbaa710c8ab0cf996ffd508447 |
| Actual gate report | c26587b5835e366d7e8489b26a0be9de533378a6d8206cea57812e186bc2a8bf |
| Independent actual review | 05f730fa581314756875101a920c97f78854824db6d8a7aa777af8345f8a5bcc |
| Complete Library archive | 8c398fa9b62db149aca3af5607fbe38cfd4fa98f3f2a3b7a39a6348b648b1ec3 |
| Public text archive | d905c8798b9adcf54cea1b65851e6b9f4cce7080437f6db9fc11d274311c201b |

This publication is a necessary cap restriction. It does not establish a complete cap or settle P196. Canonical integration is tracked separately.
