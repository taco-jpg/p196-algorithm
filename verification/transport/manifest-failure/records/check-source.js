return function(H,R){
 const checks=[],need=(v,c)=>{checks.push({name:c,pass:!!v});if(!v)throw Error(c);},same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const [role,r]of Object.entries(R))need(typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity),"whole:"+role);
 const p=JSON.parse(R["selection.json"].complete_utf8),code=R["relay.py"].complete_utf8,tests=R["test_relay.py"].complete_utf8;
 need(p.source_review===null&&p.main_before===null&&p.execution===null,"inert-current-bindings");
 need(p.target.artifact_id===18227352186&&p.target.run_id===52718196624&&p.target.run_attempt===1,"fixed-artifact-run-attempt");
 need(p.target.archive.bytes===912735&&p.target.archive.sha256==="98461840b0c339d1c74f7086de653d4d5bd5b307f42f9706a84f708be20e3d4c","fixed-zip");
 need(p.target.head==="38ee5890f17d6760015f149916e89d5fbe0677e3","fixed-head");
 need(p.limits.raw_chunk_bytes===524288&&p.limits.chunks===13&&Math.ceil(p.target.archive.bytes/p.limits.raw_chunk_bytes)===2,"two-bounded-chunks");
 need(p.target.archive.bytes-p.limits.raw_chunk_bytes===388447,"last-chunk-size");
 need(p.limits.metadata_gets===2&&p.limits.archive_gets===1&&p.limits.signed_delivery_gets===1&&p.limits.blob_posts===13&&p.limits.requests===17,"exact-request-bounds");
 need(p.limits.wall_seconds===300&&p.limits.cpu_seconds===120&&p.limits.address_space_bytes===268435456,"process-bounds");
 need(p.limits.metadata_response_bytes*2+p.limits.redirect_response_bytes+p.target.archive.bytes+p.limits.blob_response_bytes*13<p.limits.received_bytes,"aggregate-response-fit");
 need(p.limits.blob_request_bytes*13===p.limits.sent_bytes,"aggregate-post-fit");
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
 need(names.length===10&&new Set(names).size===10,"ten-owned-methods");
 for(const label of ["test_01_partition","test_02_fixed","test_03_metadata","test_04_exact","test_05_positive","test_06_wrong",
  "test_07_delivery","test_08_partial","test_09_deadline","test_10_response"])need(names.some(x=>x.startsWith(label)),"fixture:"+label);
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
 return {schema:"p196-fixed-python-evidence-transfer-source-checks-v1",status:"PASS_SOURCE_ONLY",
  checks:checks.length,conditions:checks,qualified_renderer_models:9,python_cases_executed:null,
  archive_requests:0,blob_publications:0,actual_controller:null,actual_authority:null};
};