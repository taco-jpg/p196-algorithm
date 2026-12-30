return function(H,R){
 const checks=[],need=(v,c)=>{checks.push({name:c,pass:!!v});if(!v)throw Error(c);},same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const [role,r]of Object.entries(R))need(typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity),"whole:"+role);
 const p=JSON.parse(R["selection.json"].complete_utf8),code=R["relay.py"].complete_utf8,tests=R["test_relay.py"].complete_utf8;
 need(p.source_review===null&&p.main_before===null&&p.execution===null,"inert-current-bindings");
 need(p.target.artifact_id===18229851454&&p.target.run_id===52724487810&&p.target.run_attempt===1,"fixed-artifact-run-attempt");
 need(p.target.archive.bytes===22394040&&p.target.archive.sha256==="fcaac98a5e4c1252c8780db54a24b8aa05a51941ca6ce321ae62a45a4b37e346","fixed-zip");
 need(p.target.head==="fdc10eddf14ad41538fb5c06fd9fc6f72df9dfda","fixed-head");
 need(p.limits.raw_chunk_bytes===524288&&p.limits.chunks===43&&Math.ceil(p.target.archive.bytes/p.limits.raw_chunk_bytes)===43,"forty-three-bounded-chunks");
 need(p.target.archive.bytes-42*p.limits.raw_chunk_bytes===373944,"last-chunk-size");
 need(p.limits.metadata_gets===2&&p.limits.archive_gets===1&&p.limits.signed_delivery_gets===1&&p.limits.blob_posts===43&&p.limits.requests===47,"exact-request-bounds");
 need(p.limits.wall_seconds===300&&p.limits.cpu_seconds===120&&p.limits.address_space_bytes===268435456,"process-bounds");
 need(p.limits.metadata_response_bytes*2+p.limits.redirect_response_bytes+p.target.archive.bytes+p.limits.blob_response_bytes*43<p.limits.received_bytes,"aggregate-response-fit");
 need(p.limits.blob_request_bytes*43===p.limits.sent_bytes,"aggregate-post-fit");
 for(const name of ["relay.py","test_relay.py"])need(same(p.programs[name],R[name].identity),"program:"+name);
 for(const needle of ["urllib.request.ProxyHandler({})","NoRedirect()","ssl.create_default_context()",
  'if not authenticated:\n            delivery_url(url)','headers.update({"Authorization": "Bearer " + self.token',
  'if authenticated:','"X-GitHub-Api-Version": "2026-03-10"','self.counts[category] += 1',
  'outcome": "REQUEST_SENT_RESPONSE_UNKNOWN"','self.publication_ready(self.manifest())',
  'reply.get("sha") == row["text_identity"]["git_blob"]','"encoding": "utf-8"',
  'signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])','signal.setitimer(signal.ITIMER_REAL, 0)',
  'resource.setrlimit(resource.RLIMIT_AS','resource.setrlimit(resource.RLIMIT_CPU',
  'self.token.encode("ascii") not in raw','base64.b64encode(self.token.encode("ascii")) not in raw',
  'sys.exit(main())'])need(code.includes(needle),"operative:"+needle.slice(0,48));
 need(!/^\s*(?:import|from)\s+(?:subprocess|zipfile|tarfile)/m.test(code),"no-child-or-archive-execution-import");
 need(code.indexOf("records = list(chunks(raw))")<code.indexOf('self.once("POST", BLOB_URL'),"whole-zip-before-post");
 need(code.indexOf("self.publication_ready(self.manifest())")<code.indexOf('self.once("POST", BLOB_URL'),"planned-pins-before-post");
 need((code.match(/self\.once\("GET", ZIP_URL/g)||[]).length===1,"one-archive-callsite");
 need((code.match(/self\.once\("GET", location/g)||[]).length===1,"one-delivery-callsite");
 const names=[...tests.matchAll(/^    def (test_[^(]+)\(/gm)].map(x=>x[1]);
 need(names.length===11&&new Set(names).size===11,"eleven-owned-methods");
 for(const label of ["test_01_partition","test_02_fixed","test_03_metadata","test_04_exact","test_05_positive","test_06_wrong",
  "test_07_delivery","test_08_partial","test_09_deadline","test_10_response","test_11_current"])need(names.some(x=>x.startsWith(label)),"fixture:"+label);
 const render=new Function(R["render.js"].complete_utf8)(),args=[H,R["selection.json"].complete_utf8,code,tests];
 const inert=render(...args);need(inert.workflow===R["workflow.yml"].complete_utf8,"exact-inert-render");
 need(inert.selection===R["selection.json"].complete_utf8&&inert.bound_before===null&&inert.bound_review===null,"inert-render-selection");
 need(inert.workflow.includes("      false &&")&&inert.fragments<=8&&inert.max_fragment_chars===10000,"disabled-and-fragment-bound");
 need((inert.workflow.match(/          GITHUB_TOKEN:/g)||[]).length===1,"token-single-transfer-step");
 need(inert.workflow.includes("permissions:\n  actions: read\n  contents: write"),"explicit-data-publication-permission");
 need(inert.workflow.includes("paths: [.github/workflows/verify-outercatalog-failure-evidence-transfer.yml]"),"self-path-push-only");
 const fake=H.pin("owned renderer model; not authority\n"),before={commit:"a".repeat(40),tree:"b".repeat(40)};
 const bound=render(...args,fake,before),selected=JSON.parse(bound.selection);
 need(bound.workflow.includes("      true &&")&&bound.workflow.includes("github.event.before == '"+before.commit+"'"),"qualified-bound-model");
 selected.source_review=null;selected.main_before=null;
 need(JSON.stringify(selected,null,2)+"\n"===args[1],"only-two-selection-bindings");
 const b64=new Function(R["base64.js"].complete_utf8)(),utf8=new Function(R["utf8.js"].complete_utf8)();
 for(const out of [inert,bound]){
  const fragments=[...out.workflow.matchAll(/P196_PART_(\d+): "([A-Za-z0-9+/=]+)"/g)].map(x=>({i:Number(x[1]),value:x[2]})).sort((a,b)=>a.i-b.i);
  need(fragments.length===out.fragments&&fragments.every((r,i)=>r.i===i&&r.value.length<=10000),"exact-fragment-domain:"+!!out.bound_review);
  const raw=utf8(b64(fragments.map(x=>x.value).join("")));
  need(same(H.pin(raw),out.payload_identity),"whole-payload:"+!!out.bound_review);
  const payload=JSON.parse(raw);need(payload.records.length===3,"payload-three-files:"+!!out.bound_review);
  for(const r of payload.records)need(same(H.pin(r.complete_utf8),r.identity),"payload-file:"+r.path+":"+!!out.bound_review);
  need(payload.records[0].complete_utf8===code&&payload.records[1].complete_utf8===tests&&payload.records[2].complete_utf8===out.selection,"literal-program-payload:"+!!out.bound_review);
 }
 const reject=(f,name)=>{let rejected=false;try{f();}catch(_){rejected=true;}need(rejected,"reject:"+name);};
 reject(()=>render(...args,fake,null),"missing-before");
 reject(()=>render(...args,null,before),"missing-review");
 reject(()=>render(...args,{...fake,extra:1},before),"extra-review-field");
 reject(()=>render(...args,fake,{commit:"0".repeat(40),tree:before.tree}),"zero-before");
 reject(()=>render(...args,fake,{...before,extra:1}),"extra-before-field");
 reject(()=>render(H,bound.selection,code,tests,fake,before),"prebound");
 reject(()=>render(H,args[1],code+" ",tests),"wrong-program");
 const bad=JSON.parse(args[1]);bad.target.artifact_id=1;
 reject(()=>render(H,JSON.stringify(bad),code,tests),"wrong-artifact");

 const prior=JSON.parse(R["history/transfer2-source.json"].complete_utf8),old=Object.fromEntries(prior.records.map(r=>[r.role,r.complete_utf8]));
 need(code.slice(code.indexOf("RUN_URL = "))===old["relay.py"].slice(old["relay.py"].indexOf("RUN_URL = ")),"all-relay-function-bodies-literal");
 for(const role of ["base64.js","utf8.js","hash.js"])need(R[role].complete_utf8===old[role],"literal-support:"+role);
 const getMethods=raw=>{const re=/^    def (test_[^(]+)\(/gm,a=[...raw.matchAll(re)],out={};for(let i=0;i<a.length;i++){let end=i+1<a.length?a[i+1].index:raw.indexOf("\n\ndef main():",a[i].index);out[a[i][1]]=raw.slice(a[i].index,end).trimEnd();}return out;};
 const om=getMethods(old["test_relay.py"]),nm=getMethods(tests);
 for(const name of Object.keys(om)){if(!name.startsWith("test_09_"))need(nm[name]===om[name],"literal-prior-method:"+name);}
 const nine=Object.keys(om).find(n=>n.startsWith("test_09_"));
 need(nm[nine]===om[nine].replace('M.LIMITS["requests"], 17','M.LIMITS["requests"], 47').replace('M.LIMITS["blob_posts"], 13','M.LIMITS["blob_posts"], 43'),"only-two-case09-counter-expectations");
 need(tests.includes('size = 22394040')&&tests.includes('self.assertEqual(relay.counts["requests"], 47)')&&tests.includes('self.assertEqual(relay.planned[-1]["raw_identity"]["bytes"], 373944)')&&tests.includes('response.headers["X-GitHub-Request-Id"] = "A" * 128'),"current-size-focused-fixture");
 const fit=new Function(R["budget-fit.js"].complete_utf8)()(H,R["selection.json"].complete_utf8);
 need(JSON.stringify(fit,null,2)+"\n"===R["budget-fit.json"].complete_utf8,"exact-format-fit-replay");
 need(fit.conditions===99&&fit.terminal_format_bytes.complete_manifest===38093&&fit.terminal_format_bytes.receipt_with_maximal_allowlisted_headers===32089,"finite-terminal-fit-values");
 const built=new Function(R["author/derive.js"].complete_utf8)()(H,R["history/transfer2-source.json"].complete_utf8,R["terminal-observation.json"].complete_utf8);
 for(const role of ["relay.py","test_relay.py","render.js","reassemble.js","selection.json","terminal-observation.json","README.md","workflow.yml"])need(built.outputs[role]===R[role].complete_utf8,"exact-finite-derivation:"+role);
 const correspondence=JSON.parse(R["evidence/whole-correspondence.json"].complete_utf8);
 need(correspondence.pairs.length===10,"complete-ten-current-pairs");
 for(const pair of correspondence.pairs){
  need(same(H.pin(pair.before.complete_utf8),pair.before.identity)&&same(H.pin(pair.after.complete_utf8),pair.after.identity),"pair-whole-identities:"+pair.role);
  need(pair.before.complete_utf8===old[pair.role]&&pair.after.complete_utf8===R[pair.role].complete_utf8,"pair-selected-before-after:"+pair.role);
  let f=pair.before.complete_utf8;
  for(const span of pair.spans){need(f.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before,"forward:"+pair.role+":"+span.offset_utf16);f=f.slice(0,span.offset_utf16)+span.after+f.slice(span.offset_utf16+span.before.length);}
  need(f===pair.after.complete_utf8,"whole-forward:"+pair.role);
  let z=pair.after.complete_utf8;
  for(const span of pair.spans.slice().reverse()){need(z.slice(span.offset_utf16,span.offset_utf16+span.after.length)===span.after,"inverse:"+pair.role+":"+span.offset_utf16);z=z.slice(0,span.offset_utf16)+span.before+z.slice(span.offset_utf16+span.after.length);}
  need(z===pair.before.complete_utf8,"whole-inverse:"+pair.role);
 }
 const observation=JSON.parse(R["terminal-observation.json"].complete_utf8);
 need(observation.original_log.git_blob==="136c45af8cafa91435cc0ef8888721fd7c9c07dc"&&observation.terminal.proof_processes_started===19&&observation.terminal.replay_count===9&&observation.specific_failure_reason===null,"actual-failure-not-inferred");
 need(observation.artifact.id===p.target.artifact_id&&observation.artifact.digest==="sha256:"+p.target.archive.sha256&&observation.artifact.size_in_bytes===p.target.archive.bytes,"actual-artifact-join");
 const evidence=JSON.parse(R["evidence/current-log-custody.json"].complete_utf8);
 need(same(H.pin(R["evidence/current-log-custody.json"].complete_utf8),observation.evidence)&&evidence.original_log_request_count===1&&evidence.artifact_requests_in_this_lane===0,"complete-current-log-custody-join");
 need(R["history/transfer2-root.json"].identity.git_blob==="3d294b086cc355d0409d49ed23dec300d8b9ea2c"&&R["history/transfer2-peer.json"].identity.git_blob==="1059286e4e37f2c7421399a81e5e47e83bb93a2d","genuine-literal-predecessor-reviews");
 const runBlocks=w=>[...w.matchAll(/^        run: \|\n((?:          [^\n]*\n)*)/gm)].map(m=>m[1].split("\n").filter(Boolean).map(s=>s.slice(10)).join("\n"));
 for(const [label,w] of [["inert",inert.workflow],["bound",bound.workflow]]){const blocks=runBlocks(w);need(blocks.length===3&&blocks.every(s=>s.length<=21000),"every-run-size:"+label);}
 need(!inert.workflow.includes("workflow_dispatch")&&inert.workflow.includes("timeout-minutes: 10")&&inert.workflow.includes("timeout-minutes: 6"),"fixed-event-and-wall-profile");

 return {schema:"p196-fixed-python-evidence-transfer-source-checks-v1",status:"PASS_SOURCE_ONLY",
  checks:checks.length,conditions:checks,qualified_renderer_models:9,python_cases_executed:null,
  archive_requests:0,blob_publications:0,actual_controller:null,actual_authority:null};
};