"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}

function verifyThreeControlChanges(input) {
 const checks=[],check=(name,p,detail)=>{checks.push({name,passed:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const journal=JSON.parse(input.inverse),workflowJournal=JSON.parse(input.workflowInverse),records=[];
 function positions(s,needle){const out=[];let from=0;while(true){const i=s.indexOf(needle,from);if(i<0)break;out.push(i);from=i+needle.length;}return out;}
 function replaceAt(s,from,to,ps){for(const p of [...ps].reverse()){if(s.slice(p,p+from.length)!==from)throw Error("Span at"+p);s=s.slice(0,p)+to+s.slice(p+from.length);}return s;}
 const files=journal.rows.map(r=>({...r,old:input["old_"+r.kind],selectedText:input[r.kind]}));
 files.push({...workflowJournal,kind:"workflow",old:input.old_workflow,selectedText:input.workflow});
 for(const r of files){
  let text=r.old;check("Exact baseline "+r.kind,gitBlob(text)===r.base);
  const stages=[];
  for(let i=0;i<r.stages.length;i++){
   const x=r.stages[i],before=text,beforeBlob=gitBlob(text);
   check("Complete occurrence set "+r.kind+"/"+(i+1),same(positions(text,x.from),x.positions));
   if(x.before_characters!==undefined&&text.length!==x.before_characters)throw Error("Before length");
   text=replaceAt(text,x.from,x.to,x.positions);
   if(x.after_characters!==undefined&&text.length!==x.after_characters)throw Error("After length");
   const ps=x.positions.map((p,j)=>p+j*(x.to.length-x.from.length));
   check("Exact transformed offsets "+r.kind+"/"+(i+1),same(ps,x.after_positions));
   stages.push({stage:i+1,label:x.label,occurrences:x.positions.length,before:beforeBlob,after:gitBlob(text)});
  }
  check("Complete forward "+r.kind,text===r.selectedText&&gitBlob(text)===r.selected);
  for(const x of [...r.stages].reverse())text=replaceAt(text,x.to,x.from,x.after_positions);
  check("Complete inverse "+r.kind,text===r.old&&gitBlob(text)===r.base);
  records.push({kind:r.kind,base:r.base,selected:r.selected,stages,stage_count:stages.length,
   occurrences:stages.reduce((n,x)=>n+x.occurrences,0),full_forward:true,full_inverse:true});
 }
 const part=(text,a,b)=>{const i=text.indexOf(a),j=text.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Block:"+a);return text.slice(i,j);};
 const blocks=[
 ["checker original donor validation and shared custody",input.old_checker,input.checker,"centralone_directory =","target_products ="],
 ["checker old product/source/ledger guards",input.old_checker,input.checker,"products = {name for module in t.APPLICATION_ACCEPTED_MODULES","new_keys = {}"],
 ["checker exact accepted-module no-build guard",input.old_checker,input.checker,"unexpected = [line","full_audit_raw ="],
 ["collector original two-archive inventory and custody",input.old_collector,input.collector,"consumed = {tag:","audit_directory ="],
 ["collector immutable-donor copy function",input.old_collector,input.collector,"def copy(","paths = ["],
 ["preflight protected controls and ownership/helper identities",input.old_preflight,input.preflight,"protected = [","for target in manifest[\"targets\"]:"],
 ["workflow isolated storage policy",input.old_workflow,input.workflow,"          tmp=Path(os.environ['RUNNER_TEMP'])","          (tmp/"],
 ["workflow guarded installer",input.old_workflow,input.workflow,"          set -euo pipefail","      - name: Download one exact accepted central-one archive"]
 ];
 const preserved=blocks.map(([name,old,now,a,b])=>{
  const left=part(old,a,b),right=part(now,a,b);check(name+" byte-exact",left===right);
  return{name,git_blob:gitBlob(right),bytes:utf8(right).length};
 });
 const apiRefs=[...new Set([input.preflight,input.checker,input.collector,input.imported].flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_][A-Za-z0-9_]*)/g)].map(m=>m[1])))].sort();
 const intakeFields=[...new Set([...input.checker.matchAll(/\bintake\[\"([^\"]+)\"\]/g)].map(m=>m[1]))].sort();
 const oldIntake=[...new Set([...input.old_checker.matchAll(/\bintake\[\"([^\"]+)\"\]/g)].map(m=>m[1]))].sort();
 check("All inherited intake field consumers retained",same(intakeFields,oldIntake));
 check("Selected checker emits/accepts precisely selected intake schema",
  input.checker.includes('assert intake["schema"] == "p196-third-growth-local-controls-application"')&&
  !input.checker.includes('assert intake["schema"] == "serotine90-outer-five-third-growth-controls-intake-v1"'));
 check("Full raw acceptance still written before compact stdout",
  input.checker.includes('.write_text(json.dumps(result, indent=2) + "\\n")')&&
  input.checker.indexOf('.write_text(json.dumps(result, indent=2) + "\\n")')<input.checker.indexOf("compact_acceptance = {"));
 check("Compact stdout is bounded and clearly labels raw artifact authority",
  input.checker.includes('"schema": "COMPACT_ACCEPTANCE_THIRD_GROWTH_CONTROLS_V1"')&&
  input.checker.includes('"evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"')&&
  input.checker.includes('assert len(compact_stdout.encode("utf-8")) < 200000')&&
  !input.checker.includes("print(json.dumps(result"));
 check("Imported schema/status and all287 fields agree",
  [input.checker,input.imported].every(s=>s.includes("p196-third-growth-controls-full-imported-audits-v1")&&
   s.includes("ALL_THREE_FULL_IMPORTED_EXAMPLES_PASSED")&&s.includes("all287_product_fingerprints_before")&&s.includes("all287_product_fingerprints_after")));
 check("All three source/header guards retain exact proof delimiter",
  [input.preflight,input.checker,input.imported].every(s=>s.includes('count(header + " := by") == 1')));
 check("Final three replay keys and21 fresh products remain exact",
  input.checker.includes('replay["module_count"] == replay["requested_replay_count"] == 3')&&
  input.checker.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&
  input.checker.includes('set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 3')&&
  input.checker.includes('len(new_products) == 21')&&input.checker.includes('assert ledger == {**original_ledger, **new_keys}'));
 check("Imported runner checks all287 final fingerprints and exact post-canonical ledger",
  input.imported.includes("assert len(before) == 287")&&input.imported.includes("assert after == before")&&
  input.imported.includes("assert t.regular_bytes(root,t.LEDGER) == ledger_before")&&
  input.checker.includes('fingerprints == full_audits["all287_product_fingerprints_before"] == full_audits["all287_product_fingerprints_after"]'));
 check("Imported runner compiles exact three files without object-output flags",
  input.imported.includes('command = ["lake", "env", "lean", str(local)]')&&
  input.imported.includes('assert len(inputs) == 3')&&input.imported.includes('== [0,0,0]')&&
  input.imported.includes('receipt["status"]="FAILED_CLOSED"')&&input.imported.includes('receipt["error"]={"type":type(error).__name__,"message":str(error)}'));
 check("Three fixed companion schemas contain no stale357/TWENTY target field",
  [input.preflight,input.checker,input.collector,input.imported].every(s=>!s.includes("all357")&&!s.includes("ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED")));
 const pins={"preflight.py":journal.rows.find(r=>r.kind==="preflight").selected,
 "check.py":journal.rows.find(r=>r.kind==="checker").selected,
 "collect_evidence.py":journal.rows.find(r=>r.kind==="collector").selected,
 "run_imported_audits.py":journal.rows.find(r=>r.kind==="imported").selected};
 check("Workflow pins all four final exact bodies",Object.entries(pins).every(([name,sha])=>input.workflow.includes("'"+name+"':'"+sha+"'")));
 check("Only two physical original downloads are requested",
  (input.workflow.match(/uses: actions\/download-artifact@v4/g)||[]).length===2&&
  input.workflow.includes("outputs.centralone_id")&&input.workflow.includes("outputs.actual1359_id")&&
  !input.workflow.includes("outputs.uniform_id }}")&&!input.workflow.includes("outputs.history_id }}"));
 check("Workflow exact original producer identities retained",
  input.workflow.includes("'uniform':(17871324896,51845089764)")&&
  input.workflow.includes("'history':(17850688440,51792252625)")&&
  input.workflow.includes("'centralone':(17881195849,51867597104)")&&
  input.workflow.includes("'actual1359':(17874134064,51854054499)"));
 check("Workflow serial and bounded resources retained",
  input.workflow.includes('timeout-minutes: 60')&&
  ["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>input.workflow.includes(k+': "1"'))&&
  input.workflow.includes("timeout 300 python3 -B ")&&input.workflow.includes("timeout 1800 python3 -B tools/verify.py")&&
  input.workflow.includes("timeout 900 python3 -B ")&&
  (input.workflow.match(/ulimit -v 8388608/g)||[]).length===3);
 const sequence=["preflight.py","host-boundary.json","Install pinned Lean","Download one exact accepted central-one",
 "Download exact actual1359","Restore266","Run unchanged canonical verifier","Compile three complete closed",
 "Bind three first replays","Preserve actual results","Upload third-growth"];
 let prev=-1;const locs=sequence.map((s,i)=>{const n=input.workflow.indexOf(s,prev+1);if(n<0)throw Error("Workflow order:"+s);prev=n;return {label:s,offset:n};});
 check("Workflow phase ordering matches restore/canonical/imported/check/collection",locs.length===sequence.length,locs);
 check("Workflow allows only read permissions and retains always evidence",
  input.workflow.includes("permissions:\n  contents: read\n  actions: read")&&
  (input.workflow.match(/if: always\(\)/g)||[]).length===2&&input.workflow.includes("include-hidden-files: true"));
 return {schema:"p196-three-controls-independent-transform-verifier-v1",status:"PASS_STATIC_PENDING_WRAPPER_COUPLING",
  checks,check_count:checks.length,records,stage_count:records.reduce((n,r)=>n+r.stage_count,0),
  occurrence_count:records.reduce((n,r)=>n+r.occurrences,0),preserved_blocks:preserved,
  referenced_APIs:apiRefs,intake_fields:intakeFields,
  limits:{Python:0,controllers:0,native:0,provider:0,refs:0}};
}


function verifyThreeControlInterfaces(input) {
 const checks=[];
 const check=(name,p,detail)=>{checks.push({name,passed:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stable=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
 const same=(a,b)=>eq(stable(a),stable(b));
 const constants={};
 const assignments=[...input.constants.matchAll(/^(APPLICATION_[A-Z_]+)\s*=\s*/gm)];
 for(let i=0;i<assignments.length;i++){
  const x=assignments[i],end=i+1<assignments.length?assignments[i+1].index:input.constants.length;
  constants[x[1]]=JSON.parse(input.constants.slice(x.index+x[0].length,end).trim());
 }
 const C=constants,M=JSON.parse(input.manifest),old=JSON.parse(input.old_manifest),R=JSON.parse(input.registry);
 const contract=JSON.parse(input.contract);
 check("Concrete wrapper/constant/manifest/registry identities",gitBlob(input.wrapper)==="c9969e3912da3272b55074d08092ae4bfa7b3d76"&&gitBlob(input.constants)==="de8cac7d236360ac588ed4a433735ccb1f21ad20"&&gitBlob(input.manifest)==="2bdd5bd896aa9b5ae284da9264cbfbb901d95af7"&&gitBlob(input.registry)==="8dd224d6eab62fc74361dcc2594d22eec9fd5a74");
 check("Baseline wrapper/manifest identities",gitBlob(input.old_wrapper)==="abd7dce82b600aa6356788c468af240f616b0060"&&gitBlob(input.old_manifest)==="a6e8e14863728b3b739de5673095411cfb9bc964");
 check("Constants are all literal JSON data and exactly match frozen contract",same(C,contract.target_values)&&assignments.length===19);
 check("One final intake schema is emitted and consumed",input.wrapper.includes('"schema": "p196-third-growth-local-controls-application"')&&input.checker.includes('intake["schema"] == "p196-third-growth-local-controls-application"')&&contract.receipt_contract.intake_schema==="p196-third-growth-local-controls-application");
 check("Success is dynamically bound from exact target constants",C.APPLICATION_SUCCESS==="EXACT_ACCEPTED_THIRD_GROWTH_LOCAL_CONTROLS_INPUTS_READY"&&input.wrapper.includes('state["status"] = APPLICATION_SUCCESS')&&input.checker.includes('intake["status"] == t.APPLICATION_SUCCESS'));
 const names=new Set([...Object.keys(C),...[...input.wrapper.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]),...[...input.wrapper.matchAll(/^([A-Z][A-Z0-9_]+)\s*=/gm)].map(m=>m[1])]);
 for(const m of input.wrapper.matchAll(/for _name in \(([\s\S]*?)\):\n    globals\(\)\[_name\]/g))for(const q of m[1].matchAll(/"([A-Za-z_]\w*)"/g))names.add(q[1]);
 const apiRefs=[...new Set([input.preflight,input.checker,input.collector,input.imported].flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(m=>m[1])))].sort();
 check("All67 concrete companion API names resolve through declarations or exact inherited aliases",apiRefs.length===67&&apiRefs.every(n=>names.has(n)),{count:apiRefs.length,unresolved:apiRefs.filter(n=>!names.has(n))});
 const required=[...new Set([...input.checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(m=>m[1]))].sort();
 const assigned=new Set([...input.wrapper.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(m=>m[1]));
 const initial=input.wrapper.slice(input.wrapper.indexOf("    state = {"),input.wrapper.indexOf("    write_receipt(receipt, state)"));
 for(const m of initial.matchAll(/"([^"]+)"\s*:/g))assigned.add(m[1]);
 check("All38 consumed intake fields are assigned by the concrete wrapper",required.length===38&&required.every(n=>assigned.has(n)),{count:required.length,missing:required.filter(n=>!assigned.has(n))});
 function functions(s){const a=[...s.matchAll(/^def (\w+)\(/gm)],r={};for(let i=0;i<a.length;i++){const e=i+1<a.length?a[i+1].index:s.indexOf('\nif __name__',a[i].index);r[a[i][1]]=s.slice(a[i].index,e);}return r;}
 const nf=functions(input.wrapper),of=functions(input.old_wrapper);
 const unchanged=Object.keys(nf).filter(n=>nf[n]===of[n]),changed=Object.keys(nf).filter(n=>nf[n]!==of[n]);
 check("All11 historical and custody-facing wrapper functions are byte-exact",unchanged.length===11&&same(unchanged,contract.guard_preservation.old_controller_functions_unchanged),unchanged.map(n=>({name:n,git_blob:gitBlob(nf[n])})));
 check("Only four target-facing wrapper function spans differ",eq(changed,["_import_pinned","require_application_target_pins","expected_manifest","main"]),changed);
 check("Imported1 and restored38/266/267/23 remain distinct",M.expected_imported_project_modules===1&&M.expected_restored_project_modules===38&&M.expected_original_product_count===266&&M.expected_installed_file_count===267&&Object.keys(M.accepted_dependencies).length===38&&M.ownership_files.length===23&&M.retained_not_imported_modules.length===37);
 check("Exact3 fresh/replay/audit scope and0/0/0 arguments",M.expected_fresh_modules===3&&M.expected_fresh_replays===3&&M.expected_audited_endpoints===3&&eq(Object.values(M.audit_explicit_argument_counts),[0,0,0]));
 check("Manifest remains base-null and binds the exact concrete wrapper",M.base_commit===null&&M.restorer_source_git_blob===gitBlob(input.wrapper));
 const fieldMap={endpoints:"APPLICATION_AUDITS",imported_audit_inputs:"APPLICATION_IMPORTED_AUDIT_INPUTS",audit_explicit_argument_counts:"APPLICATION_EXPLICIT_ARGUMENT_COUNTS",audit_public_types:"APPLICATION_PUBLIC_TYPES",audit_result_types:"APPLICATION_RESULT_TYPES",source_audit_declarations:"APPLICATION_SOURCE_AUDITS",allowed_standard_imports:"APPLICATION_STANDARD_IMPORTS",fresh_module_dependencies:"APPLICATION_FRESH_DEPENDENCIES",imported_dependencies:"APPLICATION_IMPORTED_KEYS"};
 for(const [field,key]of Object.entries(fieldMap))check("Concrete manifest "+field+" exactly matches target constant",same(M[field],C[key]));
 const targetRows=C.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:C.APPLICATION_BLOBS[m],source_checkpoint_path:C.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",imports:C.APPLICATION_IMPORTS[m],endpoints:C.APPLICATION_ENDPOINTS[m]}));
 check("All three actual source/checkpoint/import/audit target rows exact",same(M.targets,targetRows));
 check("Packet/runtime/project/workflow/registry names agree",C.APPLICATION_PACKET==="research/checkpoints/serotine90-zero-gap-predecessor/outer-five-third-growth-controls"&&C.APPLICATION_RUNTIME==="serotine90-outer-five-third-growth-controls"&&M.registry_key===C.APPLICATION_PROJECT&&M.registry_path==="lean/registry.d/"+C.APPLICATION_PROJECT+".json"&&M.workflow_path===C.APPLICATION_WORKFLOW&&[input.preflight,input.checker,input.collector,input.imported,input.workflow].every(s=>s.includes(C.APPLICATION_PACKET)));
 const entry=R[C.APPLICATION_PROJECT];
 check("Registry complete three roots/modules/endpoints and owner mapping agree",eq(Object.keys(R),[C.APPLICATION_PROJECT])&&eq(entry.roots,C.APPLICATION_MODULES)&&eq(entry.modules,C.APPLICATION_MODULES)&&eq(entry.endpoints,C.APPLICATION_AUDITS)&&same(entry.endpoint_modules,Object.fromEntries(C.APPLICATION_MODULES.flatMap(m=>C.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
 check("Local witnesses are not presented as actual196 or arbitrary-n canonical numeral controls",entry.scope.includes("do not assert occurrence or nonoccurrence in the orbit of 196")&&entry.scope.includes("for their respective fixed seeds")&&input.checker.includes("zero explicit arguments"));
 const invariantFields=contract.guard_preservation.expected_manifest_unchanged_fields;
 for(const field of invariantFields)check("Original manifest authority preserved: "+field,same(M[field],old[field]));
 check("Same nine helpers retain five old paths and three immutable new-layer bodies",Object.keys(M.authority_helper_blobs).length===9&&Object.entries(old.authority_helper_blobs).every(([path,sha])=>{const name=path.split("/").at(-1);const match=Object.entries(M.authority_helper_blobs).find(([p])=>p.split("/").at(-1)===name);return !!match&&(name==="target_constants.py"?match[1]===gitBlob(input.constants):match[1]===sha);}));
 check("All old-three source sharing remains confined to original logical donors",input.wrapper.includes('APPLICATION_SHARED_DONOR_TAGS = list(LEGACY_PRODUCER_TAGS)')&&input.wrapper.includes('for tag, data in (("uniform", left), ("history", right), ("centralone", left)):')&&input.checker.includes('shared[module] = {"donors": list(t.APPLICATION_SHARED_DONOR_TAGS), "files": files}'));
 check("The two physical archives retain original15809 and1976 bound payload counts",same(M.donors,old.donors)&&M.donors.find(r=>r.tag==="centralone").binding_count===15809&&M.donors.find(r=>r.tag==="actual1359").binding_count===1976&&input.collector.includes('"centralone": (donor, "original/centralone/", 15809)')&&input.collector.includes('"original/actual1359/", 1976)'));
 check("Genuine6535 ledger remains installed separately from archived6517",M.live_ledger_donor==="centralone"&&M.donors.find(r=>r.tag==="centralone").ledger_pin.bytes===6535&&M.donors.find(r=>r.tag==="actual1359").raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].bytes===6517&&input.wrapper.includes('install[LEDGER] = original_ledger_raw')&&input.wrapper.includes('original_ledger_raw = bundles["centralone"]["payload"][LEDGER]'));
 const P=C.APPLICATION_PACKET;
 check("CLI donor order and nested paths match exact concrete main",input.wrapper.includes('len(sys.argv) == 6')&&input.wrapper.includes('zip(PRODUCER_TAGS, sys.argv[1:5])')&&input.wrapper.includes('receipt = Path(sys.argv[5]).absolute()')&&input.workflow.includes('restore_inputs.py "$RUNNER_TEMP/'+C.APPLICATION_RUNTIME+'-centralone-donor/original/uniform" "$RUNNER_TEMP/'+C.APPLICATION_RUNTIME+'-centralone-donor/original/history" "$RUNNER_TEMP/'+C.APPLICATION_RUNTIME+'-centralone-donor" "$RUNNER_TEMP/'+C.APPLICATION_RUNTIME+'-actual1359-donor" "$RUNNER_TEMP/'+C.APPLICATION_RUNTIME+'-intake.json"'));
 check("Resource dictionaries and workflow budgets agree exactly",same(M.resource_limits,old.resource_limits)&&same(M.resource_limits,contract.resource_limits)&&M.resource_limits.native_wall_seconds===1800&&M.resource_limits.restore_wall_seconds===300&&M.resource_limits.imported_audit_wall_seconds===900&&M.resource_limits.virtual_memory_kib===8388608);
 const sourceRecords=[];
 for(let i=0;i<C.APPLICATION_MODULES.length;i++){
  const module=C.APPLICATION_MODULES[i],source=input.math_sources[i],audit=input.math_audits[i],endpoint=C.APPLICATION_ENDPOINTS[module][0],full=C.APPLICATION_PUBLIC_TYPES[endpoint],result=C.APPLICATION_RESULT_TYPES[endpoint],row=C.APPLICATION_IMPORTED_AUDIT_INPUTS[i];
  check("Exact reviewed mathematical source"+i,gitBlob(source)===C.APPLICATION_BLOBS[module]);
  check("Exact imported audit source"+i,gitBlob(audit)===row.git_blob);
  const header=full+" := by";
  check("Complete unspecialized zero-argument source header"+i,source.split(header).length-1===1&&full.startsWith("theorem "+endpoint.split(".").at(-1)+" :\n"));
  check("Complete imported example header"+i,audit.split(full.replace(/^theorem\s+[A-Za-z0-9_]+/,"example")+" := by").length-1===1&&(audit.match(/^example\b/gm)||[]).length===1&&row.explicit_arguments[0]===0);
  check("Full result type preserved"+i,full.trimEnd().endsWith(result.trimEnd())&&C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]===0&&same(M.audit_result_types[endpoint],result));
  const imports=[...source.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("Actual direct import source match"+i,eq(imports,C.APPLICATION_IMPORTS[module]),imports);
  const prints=[...source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim()).map(e=>e.startsWith("P196.")?e:module+"."+e);
  check("All selected source print declarations match"+i,eq(prints,C.APPLICATION_SOURCE_AUDITS[module]));
  const auditImports=[...audit.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("Imported example imports its selected module"+i,eq(auditImports,[module]));
  sourceRecords.push({module,source_git_blob:gitBlob(source),public_type_git_blob:gitBlob(full),result_type_git_blob:gitBlob(result),audit_git_blob:gitBlob(audit),explicit_arguments:0});
 }
 check("Imported recursive OLD closure is exactly Foundation",eq(C.APPLICATION_IMPORTED_MODULES,["P196.Foundations.LychrelDigitSums"])&&C.APPLICATION_MODULES.every(m=>C.APPLICATION_IMPORTS[m].every(d=>d==="Std"||d===C.APPLICATION_IMPORTED_MODULES[0]))&&C.APPLICATION_MODULES.every(m=>C.APPLICATION_FRESH_DEPENDENCIES[m].length===0));
 check("Result contract retains exact3/136/136",eq(contract.full_result_fields,[3,136,136])||eq(contract.scope.full_result_fields,[3,136,136]));
 const resultFieldCheck = s => {
   let depth=0,out=0;for(const ch of s){if(ch==="("||ch==="{"||ch==="[")depth++;else if(ch===")"||ch==="}"||ch==="]")depth--;else if(ch==="∧"&&depth===0)out++;}return out+1;
 };
 const counts=C.APPLICATION_AUDITS.map(e=>resultFieldCheck(C.APPLICATION_RESULT_TYPES[e]));
 check("Independent top-level result conjunction count is3/136/136",eq(counts,[3,136,136]),counts);
 const importedKeys=[...new Set([...input.checker.matchAll(/\bfull_audits\["([^"]+)"\]/g)].map(m=>m[1]))].sort();
 const emittedKeys=new Set([...input.imported.matchAll(/\breceipt\["([^"]+)"\]\s*=/g)].map(m=>m[1]));
 const initialReceipt=input.imported.slice(input.imported.indexOf("receipt = {"),input.imported.indexOf("receipt_path ="));
 for(const m of initialReceipt.matchAll(/"([^"]+)"\s*:/g))emittedKeys.add(m[1]);
 check("All imported-runner receipt fields consumed by checker are emitted",importedKeys.every(k=>emittedKeys.has(k)),{count:importedKeys.length,keys:importedKeys});
 check("Every final acceptance source/type/argument/key map derives from the same target tables",input.checker.includes('"fresh_replay_keys": new_keys')&&input.checker.includes('"complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES)')&&input.checker.includes('"explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)'));
 return {schema:"p196-three-controls-independent-concrete-interface-v1",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,referenced_APIs:apiRefs,intake_fields:required,imported_receipt_fields:importedKeys,source_records:sourceRecords,result_fields:counts,unchanged_wrapper_functions:unchanged,changed_wrapper_functions:changed,scope:contract.scope,limits:{Python:0,controllers:0,Lean:0,native:0,provider:0,refs:0}};
}
function verifyThreeControlPacket(input){
 const changes=verifyThreeControlChanges(input),interfaces=verifyThreeControlInterfaces(input);
 return {schema:"p196-three-controls-independent-complete-companion-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:changes.check_count+interfaces.check_count,changes,interfaces,scope:interfaces.scope,limits:{Python:0,controllers:0,Lean:0,native:0,provider:0,refs:0}};
}
