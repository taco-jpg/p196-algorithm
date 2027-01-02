(function(input, helperText) {
  const H=(()=>{const utf8=s=>{const a=[];for(const ch of s){let n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;};const hex=x=>(x>>>0).toString(16).padStart(8,"0");const pad=a=>{a=Array.from(a);let n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);for(let i=7;i>=0;i--)a.push(Math.floor(n/2**(i*8))&255);return a;};const rol=(x,n)=>(x<<n)|(x>>>(32-n));const rr=(x,n)=>(x>>>n)|(x<<(32-n));const sha1=b=>{const a=pad(b);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(a[p+i*4]<<24)|(a[p+i*4+1]<<16)|(a[p+i*4+2]<<8)|a[p+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h=h.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return h.map(hex).join("");};const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const sha256=b=>{const a=pad(b);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(a[p+i*4]<<24)|(a[p+i*4+1]<<16)|(a[p+i*4+2]<<8)|a[p+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((rr(x,7)^rr(x,18)^(x>>>3))+w[i-16]+(rr(y,17)^rr(y,19)^(y>>>10))+w[i-7])|0;}let[A,B,C,D,E,F,G,J]=h;for(let i=0;i<64;i++){let t1=(J+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}h=h.map((v,i)=>(v+[A,B,C,D,E,F,G,J][i])|0);}return h.map(hex).join("");};return{utf8,sha1,sha256,id:s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}};})();
  const EXPECTED_PINS={"native_receipt":{"bytes":77150,"sha256":"304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063","git_blob":"e54c8bae590c1fc51a758b833af62016b989a28c"},"Root_adoption":{"bytes":20553,"sha256":"765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96","git_blob":"d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9"},"transport_receipt":{"bytes":4784,"sha256":"a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46","git_blob":"6ce9cc4122f50634c125345ef5e89ce256dd5979"},"transport_reconstruction":{"bytes":2299,"sha256":"ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2","git_blob":"381d69ca92a65b09cbc65baf28b03e628b7718c8"},"physical_readback":{"bytes":1630,"sha256":"65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d","git_blob":"c651ca507d3bbdf3b4f7e298322b3ac22ef7818d"}};
const EXPECTED_SOURCE={"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"};
const EXPECTED_OBJECT={"bytes":121080,"sha256":"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228","git_blob":"45136df57102fed7aa13504d2e114cbf6627c5a8"};

  function validateHistoryEvidence(input, H, semanticOnly = false) {
  const checks = [];
  const canonical = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
    Array.isArray(x) ? "[" + x.map(canonical).join(",") + "]" :
    "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
  const equal = (a,b) => canonical(a) === canonical(b);
  const ok = (name, truth) => { checks.push({name,passed:!!truth}); if (!truth) throw Object.assign(Error(name), {checks}); };
  const eq = (name,a,b) => ok(name,equal(a,b));
  const keys = (name,x,want) => eq(name,Object.keys(x).sort(),want.slice().sort());
  const hash = (name,t,p) => eq(name,H.id(t),p);
  const p=input.spec, pins=input.pins, providers=input.providers;
  ok("prerequisite MOD11 flag is literal true",input.mod11Validated === true);
  keys("fixed provider row keys",p,["module","source","object","imports","transport","qualification"]);
  eq("fixed history module",p.module,"P196.Original196ModElevenHistoryDomain");
  eq("fixed history source",p.source,EXPECTED_SOURCE);
  eq("fixed history object",p.object,EXPECTED_OBJECT);
  eq("sole mod11 direct import",p.imports,["P196.Original196FirstCountFourModEleven"]);
  eq("exact prior validated mod11 module",input.mod11Spec.module,p.imports[0]);
  eq("five fixed evidence pins",pins,EXPECTED_PINS);
  eq("catalog pins equal caller pins",providers.accepted_history_evidence_pins,pins);
  eq("exact compiled provider order",providers.compiled_proof_providers,[input.mod11Spec,p]);
  eq("exact RAW_GIT transport",p.transport,{kind:"RAW_GIT",payload:p.object});
  eq("exact copied qualification",p.qualification,{
    kind:"ORIGINAL_FULL_PASS_EXACT_COPY",original_receipt:pins.native_receipt,Root_adoption:pins.Root_adoption,
    transport_receipt:pins.transport_receipt,transport_reconstruction:pins.transport_reconstruction,
    physical_readback:pins.physical_readback,original_source_invocations:1,raw_object_available:true,
    compiler_invocations_in_current_context:0,checker_replays_in_current_context:0});
  const evidence=providers.accepted_history_evidence, d={};
  keys("exact evidence key set",evidence,Object.keys(pins));
  for(const [name,pin] of Object.entries(pins)){
    const entry=evidence[name];
    keys("evidence schema "+name,entry,["identity","full_text"]);
    eq("evidence identity "+name,entry.identity,pin);
    ok("full evidence text "+name,typeof entry.full_text==="string");
    if(!semanticOnly) hash("complete pinned text "+name,entry.full_text,pin);
    d[name]=JSON.parse(entry.full_text);
  }
  const r=d.native_receipt,a=d.Root_adoption;
  const audits=["canonical_after_six","literal_after_six","startup_checked","literal_all_times"]
    .map(n=>"Agent107.FoldedTransducer.ModElevenHistoryDomain."+n);
  const imported="import "+p.module+"\n\n"+audits.map(n=>"#print axioms "+n).join("\n\n")+"\n";
  const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
  for(const key of ["module","source","object","imports"]) eq("native exact "+key,r[key],p[key]);
  eq("source after native",r.source_after,p.source);
  eq("single actual invocation",r.invocations,1);
  eq("original overall status",r.status,PASS);
  eq("original verification status",r.verification_status,PASS);
  eq("original transport status",r.transport_status,"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED");
  eq("audit-only verification scope",r.verification_scope,"PUBLIC_THEOREM_AUDITS");
  eq("exact ordered claim scope",r.proof_claim,"EXACT_ORDERED_AUDITED_THEOREMS_ONLY");
  eq("four public reports",r.expected_public_theorem_audits,4);
  eq("four imported reports",r.expected_imported_axiom_reports,4);
  eq("no declared API type checks",r.expected_existing_api_type_checks,[]);
  eq("literal imported driver",r.imported_audit_source_utf8,imported);
  for(const k of ["accepted_provider_compiles","accepted_provider_replays"]) eq("original zero "+k,r[k],0);
  for(const k of ["source_entry_claim_created","root_original_binding_exists","root_current_binding_exists",
                  "root_original_binding_validated","compile_preserved_before_checker","provider_source_objects_unchanged"])
    eq("native true "+k,r[k],true);
  hash("exact complete source text",r.exact_source_utf8,p.source);
  eq("original first-continuation entry kind",r.entry_kind,"UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION");
  eq("earliest original run string",r.original_run_id,"53149039245");
  eq("earliest original zero entries",r.original_run_source_native_entries,0);
  eq("maximum one native entry",r.maximum_total_selected_source_native_entries,1);
  eq("nonrecursive continuation",r.recursive_continuation,false);
  eq("runner did not create Root source binding",r.source_entry_claim_created_by_runner,false);
  eq("original Root create authority",r.source_entry_claim_creation_authority,
     "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY");
  eq("pre-entry snapshot remains zero",r.original_entry.source_invocations,0);
  eq("no runner repository write",r.original_entry.repository_write_by_runner,false);
  eq("single captured object version",r.object_versions.length,1);
  eq("captured compile object stage",r.object_versions[0].stage,"compile");
  eq("captured exact compile object",r.object_versions[0].identity,p.object);
  keys("exact three stage names",r.stages,["compile","official_checker","imported_axiom_audit"]);
  for(const [name,stage] of Object.entries(r.stages)){
    eq(name+" collected",stage.status,"COLLECTED");
    eq(name+" actual process",stage.process_created,true);
    eq(name+" actual exit",stage.exit_code,0);
    eq(name+" no wall timeout",stage.wall_timeout,false);
    for(const s of ["stdout","stderr"])hash(name+" complete "+s,stage[s],stage[s+"_identity"]);
  }
  eq("exact checker module output",r.stages.official_checker.stdout,"replaying "+p.module+"\n");
  eq("exact checker argument suffix",r.stages.official_checker.argv.slice(-2),["-v",p.module]);
  const auditOutput=(stage)=>{
    const reports=[...(stage.stdout+"\n"+stage.stderr).matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)]
      .map(m=>({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
    return {passed:stage.exit_code===0&&!stage.wall_timeout&&equal(reports.map(x=>x.name),audits)&&
      reports.every(x=>x.axioms.every(y=>input.allowedAxioms.includes(y))),reports,expected:audits};
  };
  for(const [key,stage] of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]){
    const parsed=auditOutput(r.stages[stage]);eq(key+" reparsed",parsed,r[key]);eq(key+" passed",parsed.passed,true);
  }
  const ty=r.imported_api_type_checks;
  eq("imported types no extra checks",ty.names,[]);
  eq("imported driver passed",ty.passed,true);
  eq("imported driver command template",ty.command_template,"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS");
  hash("imported driver complete identity",imported,ty.source);
  const rt=r.runtime_integrity_before;
  eq("original runtime unchanged",rt,r.runtime_integrity_after);
  eq("runtime exact",rt.status,"EXACT");
  eq("manifest standard catalog",rt.standard_catalog,input.standardCatalog);
  eq("copy runtime standard catalog",rt.standard_catalog,input.copyRuntime.standard_object_catalog);
  eq("standard object count",rt.standard_object_count,1471);
  eq("pinned Lean SHA",rt.lean_sha256,input.leanSha);
  eq("copy runtime compiler SHA",rt.lean_sha256,input.copyRuntime.compiler_sha256);
  eq("copy runtime checker SHA",rt.checker_identity.sha256,input.copyRuntime.checker_sha256);
  eq("Root adoption schema",a.schema,"ROOT_ORIGINAL196_HISTORY_DOMAIN_CLOSURE_NATIVE_ADOPTION_V1");
  eq("Root mixed result preserved",a.status,"ONE_ORIGINAL_SOURCE_FULL_PASS_ONE_SOURCE_REJECTED");
  eq("Root original run retains string",a.run_id,"53176243701");
  eq("Root original job",a.job_id,164669413701);
  eq("Root run attempt",a.run_attempt,1);
  eq("Root original head",a.head,"0bc8c479a7bc681b369ef940bf08f0fe892bf572");
  const hits=a.results.filter(v=>v.module===p.module);
  eq("exact one accepted Root row",hits.length,1);
  for(const k of ["source","object"])eq("Root adopted "+k,hits[0][k],p[k]);
  eq("Root adopted receipt",hits[0].receipt,pins.native_receipt);
  eq("Root adopted PASS",hits[0].status,PASS);
  eq("Root adopted ordered audits",hits[0].ordered_audits,audits);
  eq("Root inline audit matches",hits[0].inline_axioms,r.inline_axiom_audit.reports);
  eq("Root imported audit matches",hits[0].imported_axioms,r.imported_axiom_audit.reports);
  eq("Root compile carrier matches",hits[0].compile_carrier,r.compile_carrier);
  eq("historical raw availability preserved false",hits[0].object_raw_Git_available,false);
  for(const k of ["accepted_rebuilds","accepted_replays"])eq("Root zero "+k,a[k],0);
  const tr=d.transport_receipt,carrier=r.compile_carrier;
  eq("transport schema",tr.schema,"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1");
  eq("transport status",tr.status,"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION");
  eq("transport repository",tr.repository,"taco-jpg/p196-algorithm");
  for(const k of ["source","object"])eq("transport exact "+k,tr[k],p[k]);
  eq("transport original receipt",tr.original_full_PASS_receipt,pins.native_receipt);
  eq("transport Root adoption",tr.Root_adoption,pins.Root_adoption);
  eq("transport original run number",tr.original_run,53176243701);
  eq("transport original head",tr.original_head,a.head);
  eq("transport current run string",tr.current_run,"53179283128");
  eq("transport current attempt",tr.current_attempt,1);
  eq("transport current head",tr.current_head,"0730756d114094f75f7df32edfddec3093a57e13");
  eq("original artifact exact ID",tr.artifact_id,18416622122);
  for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"])
    eq("original carrier match "+k,tr[k],carrier[k]);
  eq("exact extracted member",tr.extracted_member,"object/"+p.module.replaceAll(".","/")+".olean");
  eq("eight chunks",tr.chunk_count,8);eq("chunk limit",tr.chunk_bytes,16384);
  for(const k of ["compiler_invocations","checker_invocations","source_entries","provider_rebuilds",
    "original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem",
    "non_object_tar_file_contents_read","request_retries"])eq("transport zero "+k,tr[k],0);
  eq("redirect auth not forwarded",tr.signed_redirect_authorization_forwarded,false);
  eq("exact four transport requests",tr.requests.length,4);
  eq("request labels",tr.requests.map(x=>x.label),["activation_commit","artifact_metadata","artifact_zip","signed_artifact_zip"]);
  eq("request statuses",tr.requests.map(x=>x.status),[200,200,302,200]);
  eq("request methods",tr.requests.map(x=>x.method),["GET","GET","GET","GET"]);
  eq("request authorization boundary",tr.requests.map(x=>x.authorization_attached),[true,true,true,false]);
  eq("downloaded outer bytes",tr.requests[3].bytes,carrier.outer_archive.bytes);
  const meta=tr.artifact_metadata;
  eq("archive metadata ID",meta.id,tr.artifact_id);eq("archive metadata name",meta.name,tr.artifact_name);
  eq("archive metadata size",meta.size_in_bytes,carrier.outer_archive.bytes);
  eq("archive metadata digest",meta.digest,"sha256:"+carrier.outer_archive.sha256);
  eq("archive original workflow run",meta.workflow_run.id,tr.original_run);
  eq("archive original workflow head",meta.workflow_run.head_sha,a.head);
  const rc=d.transport_reconstruction;
  eq("reconstruction schema",rc.schema,"ROOT_EXACT_HISTORY_DOMAIN_OBJECT_RECONSTRUCTION_V1");
  eq("reconstruction run number",rc.run_id,53179283128);eq("reconstruction job",rc.job_id,164679035105);
  eq("reconstruction head",rc.head,tr.current_head);
  eq("reconstruction transport receipt",rc.receipt,pins.transport_receipt);
  eq("reconstruction object",rc.object,p.object);eq("reconstruction frames",rc.frame_count,11);
  eq("new transport log read once",rc.original_job_log_endpoint_reads,1);
  eq("original proof log never read by transport",rc.original_proof_job_log_endpoint_reads,0);
  eq("reconstruction exact chunks and whole",rc.all_chunk_and_whole_identities_exact,true);
  eq("reconstruction source",rc.accepted_original_source,p.source.git_blob);
  eq("reconstruction compiler zero",rc.compiler_invocations,0);eq("reconstruction checker zero",rc.checker_invocations,0);
  eq("reconstruction chunk count",rc.chunks.length,tr.chunk_count);
  let offset=0;
  for(let i=0;i<rc.chunks.length;i++){
    const ch=rc.chunks[i],size=Math.min(tr.chunk_bytes,p.object.bytes-offset);
    eq("chunk "+(i+1)+" index",ch.index,i+1);eq("chunk "+(i+1)+" offset",ch.offset,offset);
    eq("chunk "+(i+1)+" size",ch.bytes,size);ok("chunk "+(i+1)+" positive size",size>0);
    eq("chunk "+(i+1)+" SHA length",ch.sha256.length,64);offset+=size;
  }
  eq("complete reconstructed length",offset,p.object.bytes);
  const rb=d.physical_readback;
  eq("physical readback schema",rb.schema,"ROOT_EXACT_BINARY_GIT_READBACK_V1");
  eq("physical readback status",rb.status,"FULL_EXACT_ORIGINAL_OBJECT_AVAILABLE");
  eq("physical repository",rb.repository,"taco-jpg/p196-algorithm");
  eq("physical commit",rb.commit,"2ba5c6451c1a6ff90c41d4882716276b82fc297b");
  eq("physical path",rb.path,"research/checkpoints/original196-history-domain-object-once-transport01/object/P196/Original196ModElevenHistoryDomain.olean");
  eq("physical encoding",rb.encoding,"base64");eq("physical object",rb.object,p.object);
  eq("physical decoded bytes",rb.decoded_bytes,p.object.bytes);eq("physical full exact",rb.full_exact,true);
  eq("physical transport receipt",rb.transport_receipt,pins.transport_receipt);
  eq("physical reconstruction",rb.reconstruction,pins.transport_reconstruction);
  eq("physical original source",rb.original_source,p.source);
  eq("physical original native receipt",rb.original_native_receipt,pins.native_receipt);
  eq("physical original Root adoption",rb.original_Root_adoption,pins.Root_adoption);
  eq("physical accepted rebuilds zero",rb.accepted_proof_rebuilds,0);
  eq("physical original proof log zero",rb.original_proof_job_log_endpoint_reads,0);
  return {checks,accepted:true,scope:"Pinned text evidence only; no binary or native execution."};
}

  const positive=validateHistoryEvidence(input,H);
  const cases=[["mod11 prerequisite false","x.mod11Validated=false",false],["mod11 prerequisite numeric one","x.mod11Validated=1",false],["wrong copied object","x.spec.object.bytes++",false],["wrong exact source","x.spec.source.git_blob='0'.repeat(40)",false],["provider order reversed","x.providers.compiled_proof_providers.reverse()",false],["extra compiled provider","x.providers.compiled_proof_providers.push(x.spec)",false],["missing evidence key","delete x.providers.accepted_history_evidence.physical_readback",false],["extra evidence key","x.providers.accepted_history_evidence.extra=x.providers.accepted_history_evidence.physical_readback",false],["evidence entry extra field","x.providers.accepted_history_evidence.native_receipt.extra=true",false],["evidence identity tampered","x.providers.accepted_history_evidence.native_receipt.identity.bytes++",false],["pinned full text tampered","x.providers.accepted_history_evidence.native_receipt.full_text+='\\n'",false],["native invocation zero","mutate('native_receipt',r=>r.invocations=0)",true],["native invocation two","mutate('native_receipt',r=>r.invocations=2)",true],["native invocation boolean","mutate('native_receipt',r=>r.invocations=true)",true],["native invocation numeric string","mutate('native_receipt',r=>r.invocations='1')",true],["native claimed broad proof","mutate('native_receipt',r=>r.proof_claim='ALL_MODULE_DECLARATIONS')",true],["changed imported driver","mutate('native_receipt',r=>r.imported_audit_source_utf8+='\\n')",true],["changed full source","mutate('native_receipt',r=>r.exact_source_utf8+='\\n')",true],["pre-entry snapshot recast one","mutate('native_receipt',r=>r.original_entry.source_invocations=1)",true],["earliest run type lost","mutate('native_receipt',r=>r.original_run_id=53149039245)",true],["recursive continuation allowed","mutate('native_receipt',r=>r.recursive_continuation=true)",true],["accepted provider compile replay","mutate('native_receipt',r=>r.accepted_provider_compiles=1)",true],["checker stage absent","mutate('native_receipt',r=>delete r.stages.official_checker)",true],["checker never created","mutate('native_receipt',r=>r.stages.official_checker.process_created=false)",true],["imported stage exit one","mutate('native_receipt',r=>r.stages.imported_axiom_audit.exit_code=1)",true],["stage timeout","mutate('native_receipt',r=>r.stages.compile.wall_timeout=true)",true],["wrong compile object","mutate('native_receipt',r=>r.object_versions[0].identity.bytes++)",true],["audit metadata order changed","mutate('native_receipt',r=>r.inline_axiom_audit.expected.reverse())",true],["runtime checker changed","mutate('native_receipt',r=>{r.runtime_integrity_before.checker_identity.sha256='0'.repeat(64);r.runtime_integrity_after=JSON.parse(JSON.stringify(r.runtime_integrity_before));})",true],["runtime standard count changed","mutate('native_receipt',r=>{r.runtime_integrity_before.standard_object_count=1470;r.runtime_integrity_after=JSON.parse(JSON.stringify(r.runtime_integrity_before));})",true],["adoption run loses string type","mutate('Root_adoption',a=>a.run_id=53176243701)",true],["duplicate Root history row","mutate('Root_adoption',a=>a.results.push(a.results[0]))",true],["historical adoption rewritten to raw available","mutate('Root_adoption',a=>a.results[0].object_raw_Git_available=true)",true],["Root replay admitted","mutate('Root_adoption',a=>a.accepted_replays=1)",true],["transport original run loses numeric type","mutate('transport_receipt',t=>t.original_run='53176243701')",true],["transport original proof endpoint reused","mutate('transport_receipt',t=>t.original_job_log_endpoint_reads=1)",true],["transport source executed","mutate('transport_receipt',t=>t.compiler_invocations=1)",true],["transport retry allowed","mutate('transport_receipt',t=>t.request_retries=1)",true],["signed URL received authorization","mutate('transport_receipt',t=>t.requests[3].authorization_attached=true)",true],["wrong transported member","mutate('transport_receipt',t=>t.extracted_member='object/Other.olean')",true],["archive digest changed","mutate('transport_receipt',t=>t.artifact_metadata.digest='sha256:'+'0'.repeat(64))",true],["missing reconstruction chunk","mutate('transport_reconstruction',r=>r.chunks.pop())",true],["overlapping reconstruction chunks","mutate('transport_reconstruction',r=>r.chunks[7].offset--)",true],["transport log falsely zero reads","mutate('transport_reconstruction',r=>r.original_job_log_endpoint_reads=0)",true],["original proof log read in reconstruction","mutate('transport_reconstruction',r=>r.original_proof_job_log_endpoint_reads=1)",true],["readback not complete","mutate('physical_readback',r=>r.full_exact=false)",true],["readback wrong source","mutate('physical_readback',r=>r.original_source.git_blob='0'.repeat(40))",true],["readback changed object length","mutate('physical_readback',r=>r.decoded_bytes--)",true],["readback proof rebuilt","mutate('physical_readback',r=>r.accepted_proof_rebuilds=1)",true],["wrong physical publication","mutate('physical_readback',r=>r.commit='0'.repeat(40))",true]];
  const negatives=[];
  for(const [name,body,semanticOnly] of cases){
    const x=JSON.parse(JSON.stringify(input));
    const mutate=(key,fn)=>{const e=x.providers.accepted_history_evidence[key];const v=JSON.parse(e.full_text);fn(v);e.full_text=JSON.stringify(v);};
    (new Function("x","mutate",body))(x,mutate);
    let rejected=false,reason=null;
    try{validateHistoryEvidence(x,H,semanticOnly);}catch(e){rejected=true;reason=e.message;}
    negatives.push({name,semantic_only_pinned_text_bypass:semanticOnly,rejected,reason});
    if(!rejected)throw Error("Mutation escaped: "+name);
  }
  const structural=[];
  const require=(name,truth)=>{structural.push({name,passed:!!truth});if(!truth)throw Error(name);};
  require("one standalone Python function",(helperText.match(/^def /gm)||[]).length===1);
  require("exact no-argument function signature",helperText.startsWith("def validate_history_original_pass():\n"));
  require("validation flag reset at entry",helperText.includes("global HISTORY_COPY_VALIDATED\n    HISTORY_COPY_VALIDATED = False"));
  require("single success flag assignment",(helperText.match(/HISTORY_COPY_VALIDATED = True/g)||[]).length===1);
  require("success flag at sole final return",helperText.endsWith("    HISTORY_COPY_VALIDATED = True\n    return origin\n"));
  require("strict mod11 prerequisite",helperText.includes("if MOD11_COPY_VALIDATED is not True:"));
  require("no executable external effect",!/(^|\n)\s*(import |from |exec\(|eval\(|open\(|subprocess\.|urllib\.|requests\.|blob\(|install_provider\(|run_process\()/m.test(helperText));
  require("pinned full text uses existing checked helper",helperText.includes('checked(raw, pin, "Accepted history " + name)'));
  require("fixed five evidence names",Object.keys(EXPECTED_PINS).every(k=>helperText.includes('"'+k+'"')));
  require("native versus original pre-entry counts preserved",helperText.includes('r["invocations"] != 1')&&helperText.includes('r["original_entry"]["source_invocations"] != 0'));
  require("actual run string preserved",helperText.includes('a["run_id"] != "53176243701"'));
  require("transport run number preserved",helperText.includes('type(tr["original_run"]) is not int'));
  require("original checker qualification retained",helperText.includes('"original_separate_official_checker": True'));
  require("historical availability retained false",helperText.includes('hits[0]["object_raw_Git_available"] is not False'));
  require("current physical readback exact",helperText.includes('rb["full_exact"] is not True'));
  require("new transport log read retained one",helperText.includes('rc["original_job_log_endpoint_reads"] != 1'));
  require("original proof log read retained zero",helperText.includes('rc["original_proof_job_log_endpoint_reads"] != 0'));
  require("exact original source pin embedded",helperText.includes(EXPECTED_SOURCE.git_blob));
  require("exact original object pin embedded",helperText.includes(EXPECTED_OBJECT.git_blob));
  require("full evidence pin literals embedded",Object.values(EXPECTED_PINS).every(p=>helperText.includes(p.git_blob)&&helperText.includes(p.sha256)));
  require("no circular policy identity",!helperText.includes('"policy"'));
  return {schema:"B581_ACCEPTED_HISTORY_VALIDATOR_HELD_DATA_CHECKS_V1",
    status:"ALL_HELD_TEXT_AND_TYPED_NEGATIVE_CHECKS_PASS",
    positive:positive.checks,negative_cases:negatives,structural,
    count:positive.checks.length+negatives.length+structural.length,
    scope:"Pure JavaScript held-text checks and typed negative cases. The Python helper was not executed. No endpoint, binary, native proof or source-entry action.",
    selected_helper:H.id(helperText)};
})
