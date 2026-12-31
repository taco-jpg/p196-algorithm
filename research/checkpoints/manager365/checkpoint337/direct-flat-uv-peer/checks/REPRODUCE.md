# Reproduce this source/API peer

Fetch every UTF-8 body named in checks/INPUTS.json through the GitHub blob API. Bind I[role] to its body, M to the parsed manifest, 和 T to independent_reader.js.

Run Function(checkerSource+";return checkDirectFlatUVPeer;")()(I,M,T). Serialize JSON.stringify(result,null,2)+"\n"; it must equal CHECK_REPORT.json. The checker authenticates32 inputs 和 its reader, recovers complete declarations, checks inherited assertions/inverses, 和 reproduces both author reports.

This is source-text/data verification. It does not run Lean, a host/native provider, enumeration or evaluated axiom checks.
