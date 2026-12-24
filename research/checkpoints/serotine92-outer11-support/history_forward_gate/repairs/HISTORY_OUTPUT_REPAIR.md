# Same-statement History output qualification

Status: EXCLUDED COMPLETE REPAIR SOURCE, pending actual native verification.

Actual failed source: 6f39c6015a543cf9b1d6e5011ee6085d9fd97794.
Run 51672340922 / job 159727539783 failed while compiling OuterElevenHistory.
Immutable preservation commit: 134ebea655687b13a08a4da026c10d735566a4d8.
The original target-build log is 34683 bytes, SHA256 29e238c3a27f9b024522690fb52eb110b4e57976af4d108d380f1dc0fc3e00d2.
The full evidence capsule is 13908381 bytes, SHA256 b52202ff64cfb98262711a643f45d5dffa1b54f245e0503aa2e8d9817849c2c0, with 342 authenticated payload records.

Original errors at lines 37,40,43,46,48,49,53,55,60 resolved unqualified output to a function expecting Nat while receiving Nat→Nat.
The original unsolved goals explicitly show the intended DecimalDigits.output.
The repair qualifies exactly those nine calls inside canonical_0001000_allowed's proof body.
Both complete public theorem declarations, numeric_0001000_allowed's proof, imports, namespace, options 和 original expanded audit remain byte-identical.
Forward5 remains byte-identical 和 was not built in the failed attempt.

Original History source commit: e0b162ee261fd2061c98638966a8a39950630a84.
Original source Git blob: c558eaccc5995e568ede55fd35ec0d2356790598.
Original source SHA256: ac8376865435b095734a98743b594b1608ef93b1af705b99cd173a81bdc7d911.
Repaired source bytes: 4580.
Repaired source SHA256: c6ba2745a7748a8a4ad45f63d687cc07093588f18b844e7982519622a906efbc.
Original expanded audit Git blob: de9682e315fb41c5d92ab0d4f7529e7dc12478cd.

The failed attempt successfully authenticated 和 restored all twelve accepted imported modules. The original 636-byte ledger remained unchanged, SHA256 c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa.
There was no new endpoint acceptance. P196 remains unresolved.
