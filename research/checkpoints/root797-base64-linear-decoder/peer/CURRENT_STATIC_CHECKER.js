function reviewBase64GuardPacket(files, carrier, H) {
  const checks = [];
  const check = (name, pass) => {
    checks.push({name, pass: !!pass});
    if (!pass) throw Error("Independent Base64 review: " + name);
  };
  const samePin = (a,b) => ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const occurrences = (s,x) => s.split(x).length-1;
  const expected = ["BASE64_ORIGINAL.js","BASE64_LINEAR.js","GUARD_DELTA.json","REGRESSION.json","PUBLIC_TRANSPORT_ORIGINAL.js","PUBLIC_TRANSPORT_CURRENT.js","NATIVE_INTAKE_ORIGINAL.js","NATIVE_INTAKE_CURRENT.js"];
  check("exact eight body paths",JSON.stringify(Object.keys(files).sort())===JSON.stringify(expected.slice().sort()));
  check("exact eight manifest entries",carrier.manifest.length===8 && new Set(carrier.manifest.map(x=>x.path)).size===8);
  for (const row of carrier.manifest) check("whole body bytes/SHA256/Git/mode "+row.path,samePin(H.fingerprint(files[row.path]),row));
  const delta=JSON.parse(files["GUARD_DELTA.json"]), before=files["BASE64_ORIGINAL.js"], after=files["BASE64_LINEAR.js"];
  check("one exact original guard",occurrences(before,delta.guard.before)===1);
  check("one exact replacement guard",occurrences(after,delta.guard.after)===1);
  check("complete decoder forward transformation",before.replace(delta.guard.before,delta.guard.after)===after);
  check("complete decoder inverse transformation",after.replace(delta.guard.after,delta.guard.before)===before);
  check("decoder change is only 26 ASCII bytes",after.length-before.length===26&&H.fingerprint(after).bytes-H.fingerprint(before).bytes===26);
  check("actual original decoder size",H.fingerprint(before).bytes===780);
  check("actual current decoder size including final LF",H.fingerprint(after).bytes===806&&after.endsWith("\n"));
  check("exact type and quartet-length rejection prefix",delta.guard.before.startsWith('if(typeof s!=="string"||s.length%4!==0||')&&delta.guard.after.startsWith('if(typeof s!=="string"||s.length%4!==0||'));
  check("exact negative alphabet scan",delta.guard.after.includes('/[^A-Za-z0-9+/=]/.test(s)'));
  check("exact terminal one/two-padding-only scan",delta.guard.after.includes('s.slice(0,s.length-(s.endsWith("==")?2:s.endsWith("=")?1:0)).includes("=")'));
  const start=' const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";';
  check("entire alphabet, size, decode, pad-bit and return tail unchanged",before.slice(before.indexOf(start))===after.slice(after.indexOf(start)));
  check("two-pad unused-bit condition retained",after.includes('(s[i+2]==="="&&(b&15)!==0)'));
  check("one-pad unused-bit condition retained",after.includes('(s[i+3]==="="&&s[i+2]!=="="&&(c&3)!==0)'));
  check("canonical-padding exception retained",after.includes('throw Error("Noncanonical padding")'));
  const dependency=carrier.dependency_delta;
  check("exact approved helper-reference mapping",dependency.before==='load("root199_base64_decode_code")'&&dependency.after==='load("root797_base64_decode_linear_code")');
  for(const stem of ["PUBLIC_TRANSPORT","NATIVE_INTAKE"]){
    const old=files[stem+"_ORIGINAL.js"],current=files[stem+"_CURRENT.js"];
    check(stem+" one original helper reference",occurrences(old,dependency.before)===1);
    check(stem+" one current helper reference",occurrences(current,dependency.after)===1);
    check(stem+" complete forward transformation",old.replace(dependency.before,dependency.after)===current);
    check(stem+" complete inverse transformation",current.replace(dependency.after,dependency.before)===old);
  }
  const transport=files["PUBLIC_TRANSPORT_CURRENT.js"], intake=files["NATIVE_INTAKE_CURRENT.js"];
  const controls=[
    ["16 MiB wire cap",'MAX=16777216'],
    ["600000-byte canonical record budget",'line.length+1<=600000'],
    ["exact 32768-byte raw chunks",'m.raw_chunk_bytes===32768'],
    ["safe integer and bounded raw file length",'Number.isSafeInteger(row.bytes)&&row.bytes>=0&&row.bytes<=MAX'],
    ["ordered chunk raw hash binding",'H.sha256bytes(part)===r.raw_sha256'],
    ["complete SHA256 and Git blob binding",'H.sha256bytes(raw)===row.sha256&&H.sha1bytes(git)===row.git_blob_sha1'],
    ["524288-character encoded carrier parts",'i+=524288'],
    ["complete raw inventory cap",'total===m.total_raw_bytes&&total<=MAX'],
    ["transport is not component admission",'component_admission:false']
  ];
  for(const [name,needle] of controls)check("retained "+name,transport.includes(needle)&&files["PUBLIC_TRANSPORT_ORIGINAL.js"].includes(needle));
  check("same-object native gates retained",intake.includes('["compile","default_replay","full_literal_audit"]')&&intake.includes('"official default same-object replay"'));
  check("full decoded original object hashes retained",intake.includes('h.sha256bytes(raw)===object.identity.sha256&&h.sha1bytes(all)===object.identity.git_blob_sha1'));
  check("large receipt integers remain lossless and opaque",intake.includes('const r=lossless(')&&intake.includes('BigInt(r.current_runner_charge_ns)')&&intake.includes('"_actual_receipt_raw",d.files.find(x=>x.role==="complete_public_receipt").body'));
  check("no native/provider/replay execution in packet scope",carrier.execution.native===0&&carrier.execution.provider===0&&carrier.execution.actual_native_replay===0);
  return {status:"PASS_CURRENT_STATIC_DELTA",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,decoder_or_native_execution:0,author_regressions_reexecuted:0};
}
