function reviewTarget228(f,H,targets){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(f[p]),pin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const t=targets[0],q=J("QUERY_INVENTORY.json"),manifest=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),transport=J("accepted221/OBJECT_TRANSPORT.json"),admission=J("accepted221/ROOT_COMPONENT_ADMISSION.json"),newRow=manifest.objects.at(-1),ident=J("ACCEPTED_OBJECT_IDENTITIES_51.json").objects.at(-1);
 ok("sole exact target module",targets.length===1&&t.module==="OneEightLow111SmallSurvivorSuccessor");
 for(const [kind,path]of [["source","source/OneEightLow111SmallSurvivorSuccessor.lean.txt"],["audit","source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"]]){
  const raw=f[path],p=H.fingerprint(raw),imports=[...raw.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),commands=raw.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
  ok(kind+" runner exact source pin",p.bytes===t[kind+"_pin"][0]&&p.sha256===t[kind+"_pin"][1]&&p.git_blob_sha1===t[kind+"_git_sha1"]);
  ok(kind+" actual import list",same(imports,t[kind+"_imports"]));
  ok(kind+" complete ordered commands",same(commands,t[kind+"_commands"])&&same(commands,q[kind+"_commands"]));
  ok(kind+" exact ordered query namespaces",same(t[kind+"_queries"],q[kind+"_queries"])&&t[kind+"_queries"].length===2);
  ok(kind+" no unsafe proof extension tokens",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(raw.replace(/--[^\n]*/g,"").replace(/\/\-[\s\S]*?\-\//g,""))));
 }
 ok("17 original and17 literal arguments declared",same(q.public_arities,[17])&&same(q.full_literal_arities,[17])&&q.literal_declarations===1&&q.total_outputs===4);
 ok("no26 wrapper or old223 examples selected",q.wrapper26_selected===false&&q.embedded_examples===0&&q.accepted223_examples_recompiled===false);
 ok("source peer exact genuine116 reuse",t.source_review_blob==="56d4dc5cc9d49adf61fcb552806d812e68346442"&&t.source_peer_descriptor==="5833555df97ab7d73f81b65f1cd123d63b4a25f8");
 ok("new221 object admission transport manifest identity exact",pin(newRow.expected_object,transport.original_object)&&pin(transport.original_object,admission.actual_generated_object)&&pin(ident,admission.actual_generated_object)&&transport.original_object.permissions===420);
 ok("new221 native identity and complete parts",transport.original_native_run_id===52504854872&&transport.parts.length===9&&newRow.parts.every((p,i)=>same(Object.fromEntries(Object.entries(p).filter(([k])=>k!=="commit")),transport.parts[i])));
 ok("new221 actual receipt and admission pin joins",pin(H.fingerprint(f["accepted221/ROOT_COMPONENT_ADMISSION.json"]),newRow.admission)&&pin(H.fingerprint(f["accepted221/LEAN_VERIFICATION.redacted.json"]),newRow.admission.actual_receipt));
 ok("new221 exact direct source sole208",same([...f["accepted221/source/OneEightLow111FifteenSixReduction.lean.txt"].matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),["OneEightLow111ZeroNineFiniteRun"]));
 return rows;
}