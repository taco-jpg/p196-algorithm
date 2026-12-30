# Exact allocator and zero-encoding evidence

The original archive is pinned in binding.json. The actual archive SHA and
selected member hashes passed in cloud V8; no encoder or solver was run.

- csp.js allocates X, U, V as 240 rows of23 values each, followed by C as
  240 rows of24 carry fields. Thus C[t][3] is16560+24*t+3.
- csp.js gives these carry fields domain mask3 and binds each low normalization
  as [X[t][i],C[t][i],U[t][i],C[t][i+1]].
- The extracted model names are c_49_3,c_129_3,c_209_3. Their retained masks
  remain3, so each actual bit vector has width1 and is not a fixed constant.
- cdcl_encoding.py allocates non-singleton vectors with positive fresh IDs.
  The extracted sat-mapping.json gives [64595],[66155],[67713].
- reused/compact_encoding.py decode uses the least-significant bit first;
  a positive signed bit is true iff that variable is in the positive model.
  Its single-bit integer value is therefore1 when true and0 when false.
- Consequently the required zero values are exactly the three negative units
  in lowcarry49-units.cnf. Native IDs, original row IDs, and all other clauses
  remain untouched.

This is source/input binding, not a proof of the external serializer.
LowCarryUnits.lean.txt keeps LowAssignmentAgrees and the three concrete
OriginalBitAssignmentAgrees equalities explicit. The underlying physical
carry-zero theorem is already accepted; the new thin consumer awaits its
own canonical compilation/replay/audit.
