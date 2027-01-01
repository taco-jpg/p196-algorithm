function reviewNative4(I,H){
 const rows=[],findings=[],canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const add=(name,pass,detail)=>{const r={name,pass:Boolean(pass)};if(!pass){r.detail=detail??null;findings.push(r);}rows.push(r);};
 const D=k=>JSON.parse(I[k].raw),C=I.controller.raw,W=I.workflow.raw,P=I.publisher.raw,B=I.builder.raw,M=D("manifest"),Q=D("qualified106"),A98=D("actual98"),A=D("adoption"),CTX=D("current1004"),DV=D("derivation"),OV=D("overlay"),ACT3=D("native3_ACTIVATE.json"),M3=D("native3_MANIFEST.json"),INV3=D("native3_inventory"),PEER3=D("native3_peer"),MM=D("motif_mount"),MR=D("modular_recovery");
 for(const[k,v]of Object.entries(I))add("whole immutable text "+k,eq(H.textPin(v.raw),v.pin));
 add("executed Native3 controller parent",eq(ACT3.controller,I.old_controller.pin)&&eq(DV.old,ACT3.controller)&&eq(PEER3.subject.controller,DV.old));
 add("executed Native3 manifest parent",eq(ACT3.manifest,I["native3_MANIFEST.json"].pin)&&eq(PEER3.subject.manifest,ACT3.manifest));
 add("original Native3 inventory complete success",INV3.run_id===A.origin.run_id&&INV3.head===A.origin.head&&INV3.native_exit_code===0&&INV3.status==="ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED");
 add("prior distinct control peer closed",PEER3.status==="CLOSED_COMPACT_FINITE196_NATIVE3_CONTROL"&&eq(PEER3.findings,[]));
 add("inverse old whole",DV.old_whole_utf8===I.old_controller.raw);
 add("inverse current whole",DV.new_whole_utf8===C&&eq(DV.fresh,I.controller.pin));
 add("ten exact controller edits",DV.edits.length===10);
 let forward=DV.old_whole_utf8;
 for(const e of DV.edits){
  if(e.global){add("global edit count "+e.label,forward.split(e.before).length-1===e.occurrences);forward=forward.split(e.before).join(e.after);}
  else{add("forward region "+e.label,forward.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);}
 }
 add("whole forward bytes",forward===C);
 let back=C;
 for(const e of DV.edits.slice().reverse()){
  if(e.global){add("reverse global count "+e.label,back.split(e.after).length-1===e.occurrences);back=back.split(e.after).join(e.before);}
  else{add("reverse region "+e.label,back.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);back=back.slice(0,e.offset_utf16)+e.before+back.slice(e.offset_utf16+e.after.length);}
 }
 add("whole reverse bytes",back===I.old_controller.raw);
 function fn(s,name){const p=s.indexOf("def "+name+"(");if(p<0)return null;const rest=s.slice(p);const m=/\n(?:def |if __name__)/.exec(rest.slice(1));return m?rest.slice(0,m.index+1):rest;}
 const critical=["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits"];
 for(const n of critical)add("literal critical function "+n,fn(C,n)===fn(I.old_controller.raw,n));
 const normalize=s=>s.replaceAll("finite196-native3","finite196-native4").replaceAll("FINITE196_NATIVE3","FINITE196_NATIVE4").replaceAll("COPIED_ACTUAL94_QUALIFIED_NO_REEXECUTION","COPIED_QUALIFIED106_EXISTING_SCOPE_NO_REEXECUTION");
 for(const n of Array.from(C.matchAll(/^def ([A-Za-z0-9_]+)\(/gm),m=>m[1]).filter(n=>n!=="validate_inputs"&&!critical.includes(n)))add("retained function "+n,fn(C,n)===normalize(fn(I.old_controller.raw,n)));
 add("literal final failure preservation tail",C.slice(C.indexOf('if __name__ == "__main__":'))===normalize(I.old_controller.raw.slice(I.old_controller.raw.indexOf('if __name__ == "__main__":'))));
 const prefix="research/checkpoints/494839-finite196-native4";
 add("manifest identity paths",M.schema==="P196_FINITE196_NATIVE4_MANIFEST_V1"&&M.repository==="taco-jpg/p196-algorithm"&&M.checkpoint_root===prefix&&M.activation_path===prefix+"/ACTIVATE.json"&&M.workflow_path===".github/workflows/research-494839-finite196-native4-once.yml");
 const manifestPin=JSON.parse(C.match(/^MANIFEST_PIN=(.+)$/m)[1]),counts=JSON.parse(C.match(/^EXPECTED_COUNTS=(.+)$/m)[1]),rt=JSON.parse(C.match(/^EXPECTED_RUNTIME=json.loads\(r"""(.+)"""\)$/m)[1]);
 add("embedded complete manifest pin",eq(manifestPin,I.manifest.pin));add("embedded exact counts",eq(counts,M.counts));add("runtime literal Native3",eq(rt,M.runtime)&&eq(M.runtime,M3.runtime));add("limits literal Native3",eq(M.limits,M3.limits)&&eq(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 add("preservation literal Native3",eq(M.preservation,M3.preservation));
 add("current980 not used",C.includes("CURRENT_CONSUMED_COUNT=1004")&&!C.includes("CURRENT_CONSUMED_COUNT=1000"));
 add("current98 schema and status",A98.schema==="P196_ACTUAL98_QUALIFIED_PROVIDER_TABLE_V1"&&A98.status==="ACTUAL_COMPLETE_FINITE196_NATIVE3_PARTITION_ADOPTED");
 add("current98 original counts",A98.providers.length===98&&A98.counts.total_object_bytes===54315488);
 add("current98 adoption and consumed boundary",eq(A98.adoption,M.baseline.adoption)&&eq(A98.current1004,M.baseline.current1004));
 add("qualified106 schema/status",Q.schema==="P196_QUALIFIED106_PROVIDER_TABLE_V1"&&Q.status==="ROOT_EXTENDED_EXISTING_QUALIFIED_PROVIDER_TABLE_NO_REEXECUTION");
 add("qualified106 retained98 authority",eq(Q.retained_actual98,M.baseline.actual98)&&eq(Q.adoption,M.baseline.adoption)&&eq(Q.current1004,M.baseline.current1004));
 add("qualified106 first98 exact rows",eq(Q.providers.slice(0,98),A98.providers));
 add("qualified106 exact107-free scope",Q.providers.length===106&&Q.counts.total_object_bytes===60504424&&Q.counts.new_mathematical_admissions===0);
 add("five motif archived rows exact",eq(Q.providers.slice(98,103),MM.providers)&&MM.providers.length===5&&MM.compiler_invocations===0);
 add("three modular recovery authority",MR.status==="THREE_EXACT_ARCHIVED_OBJECTS_RECOVERED_NO_LEAN_EXECUTION"&&MR.lean_invocations===0&&MR.ref_updates===0&&MR.restored.length===3);
 for(let i=0;i<3;i++){const p=Q.providers[103+i],r=MR.restored[i];add("modular source/object "+i,p.module===r.module&&eq(p.source,r.source)&&eq(p.object,r.object));add("modular zero new type/source credit "+i,p.provider_compiler_invocations===0&&p.imported_type_audit_invocations===0&&p.new_full_public_type_credit===0);}
 add("Native3 adoption current exact authority",A.status==="VERIFIED_COMPLETE_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS"&&A.origin.run_id===53127317652&&A.provider_count_after_admission===98&&eq(A.findings,[])&&A.source_and_type_admissions.length===4&&A.rejected_sources.length===0);
 add("current1004 schema/status",CTX.schema==="P196_CURRENT_ORIGINAL1004_CONSUMPTION_V1"&&CTX.status==="ROOT_ADOPTED_CURRENT_EXACT1004");
 add("current1004 exact adoption",eq(CTX.native3_adoption,M.baseline.adoption));
 add("current1004 count and uniqueness",CTX.count===1004&&CTX.excluded_source_ids.length===1004&&new Set(CTX.excluded_source_ids).size===1004);
 add("manifest exclusions literal whole boundary",eq(CTX.excluded_source_ids,M.current_consumption.excluded_source_ids)&&eq(M.current_consumption.authority,M.baseline.current1004)&&M.current_consumption.count===1004);
 const providerMap=new Map(Q.providers.map(p=>[p.module,p])),sdk=["Std","Lean"],imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 add("106 unique safe provider modules",providerMap.size===106);
 for(const p of Q.providers){add("safe provider path "+p.module,/^[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*$/.test(p.module));add("closed provider imports "+p.module,p.imports.every(n=>providerMap.has(n)||sdk.includes(n)));add("complete provider pins "+p.module,[p.source,p.object].every(x=>/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isInteger(x.bytes)&&x.bytes>=0&&x.bytes<=64*1024**2));}
 add("106 exact object-byte sum",Q.providers.reduce((s,p)=>s+p.object.bytes,0)===60504424);
 for(let i=0;i<8;i++){const p=Q.providers[98+i];add("added provider whole source "+i,eq(I["added_provider_source_"+i].pin,p.source));add("added provider exact import text "+i,eq(imports(I["added_provider_source_"+i].raw),p.imports));}
 for(const name of ["motif_binary_readback","modular_binary_readback"]){const r=D(name);for(const row of r.rows){const p=providerMap.get(row.module);add("prior complete binary receipt "+row.module,p&&eq(row.pin,p.object)&&row.whole_bytes_read===p.object.bytes);}}
 const available=new Set(providerMap.keys()),select=(o,path)=>path.reduce((v,k)=>v[k],o),targetMap=new Map(M.build_order.map(t=>[t.module,t]));
 add("four unique fresh identities",M.build_order.length===4&&new Set(M.build_order.map(t=>t.source.git_blob)).size===4);
 for(let i=0;i<M.build_order.length;i++){
  const t=M.build_order[i],a=D("api"+i),peer=D("peer"+i),s=I["source"+i].raw,driver=I["driver"+i].raw;
  add("fresh role/order "+i,t.index===i&&t.role==="new_guard_source"&&!available.has(t.module));
  add("exact current source path "+i,/^P196\.[A-Za-z0-9_.]+$/.test(t.module)&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  add("fresh source not consumed "+i,!CTX.excluded_source_ids.includes(t.source.git_blob));
  add("topological current imports "+i,t.imports.every(n=>available.has(n)||sdk.includes(n)));
  add("source imports literal "+i,eq(imports(s),t.imports));
  add("driver imports own module only "+i,eq(imports(driver),[t.module]));
  add("driver exact relative path "+i,t.public_type_audit.relative_source===t.module.replaceAll(".","/")+"ImportedPublicTypes.lean");
  add("complete API current source/driver "+i,a.subject.module===t.module&&eq(a.subject.source,t.source)&&eq(a.subject.driver,t.public_type_audit.source));
  add("exact schema-selected source bytes "+i,select(a,t.api_source_text_path)===s);
  add("exact schema-selected driver bytes "+i,select(a,t.api_driver_text_path)===driver);
  add("distinct source/type peer tuple "+i,peer.status===t.peer_status&&eq(select(peer,t.peer_findings_check.path),t.peer_findings_check.expected)&&eq(peer.subject.source,t.source)&&eq(peer.subject.driver,t.public_type_audit.source)&&eq(peer.subject.API,t.api));
  add("closed required source/type peer status "+i,t.peer_status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&eq(t.peer_findings_check,{path:["findings"],expected:[]}));
  add("full type count "+i,a.public_types.length===t.public_type_audit.public_type_count&&(driver.match(/^example\b/gm)||[]).length===a.public_types.length);
  add("full example bytes present "+i,a.public_types.every(r=>driver.includes(r.full_example||r.full_imported_example)));
  add("API ordered audits "+i,eq(select(a,t.api_ordered_audits_path),t.audits));
  const sourceAudits=Array.from(s.matchAll(/^#print axioms\s+(\S+)/gm),m=>m[1].includes(".")?m[1]:t.namespace+"."+m[1]),driverAudits=Array.from(driver.matchAll(/^#print axioms\s+(\S+)/gm),m=>m[1]);
  add("exact source and driver audit commands "+i,eq(sourceAudits,t.audits)&&eq(driverAudits,t.audits)&&eq(t.audits,t.public_type_audit.audits));
  const forbidden=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m;
  add("current source/driver forbidden-token gate "+i,!forbidden.test(s)&&!forbidden.test(driver));
  add("current one driver lookup "+i,eq(M.public_type_audits_by_module[t.module],t.public_type_audit));
  available.add(t.module);
 }
 const derived={copied_providers:Q.providers.length,copied_object_bytes:Q.providers.reduce((s,p)=>s+p.object.bytes,0),new_sources:M.build_order.length,source_bytes:M.build_order.reduce((s,t)=>s+t.source.bytes,0),drivers:M.build_order.length,driver_bytes:M.build_order.reduce((s,t)=>s+t.public_type_audit.source.bytes,0),public_types:M.build_order.reduce((s,t)=>s+t.public_type_audit.public_type_count,0),ordered_audits:M.build_order.reduce((s,t)=>s+t.audits.length,0)};
 add("all frozen totals derived exactly",eq(derived,M.counts)&&Object.keys(M.public_type_audits_by_module).length===4);
 add("current source overlay authority",eq(OV.qualified106,M.baseline.qualified106)&&eq(OV.current1004,M.baseline.current1004)&&eq(M.current_parent_overlay,I.overlay.pin));
 for(const g of OV.graphs){add("current graph selected API "+g.name,M.build_order.some(t=>eq(t.api,g.api)));add("current graph counts "+g.name,g.rows.length===g.modules&&g.existing+g.fresh===g.modules);
  let nExisting=0,nFresh=0;
  for(const r of g.rows){if(providerMap.has(r.module)){const p=providerMap.get(r.module);add("current graph existing owner "+g.name+":"+r.module,eq(r.source,p.source)&&eq(r.object,p.object)&&r.qualification==="EXACT_EXISTING_PROVIDER_SCOPE");nExisting++;}else{const t=targetMap.get(r.module);add("current graph fresh owner "+g.name+":"+r.module,t&&eq(r.source,t.source)&&!r.object&&r.qualification==="FRESH_SAME_COHORT_SOURCE_NOT_YET_QUALIFIED");nFresh++;}}
  add("current graph exact scope split "+g.name,nExisting===g.existing&&nFresh===g.fresh);
 }
 const workflowPin=JSON.parse(W.match(/^\s+pin=(.+)$/m)[1]);add("workflow current controller pin",eq(workflowPin,I.controller.pin));
 let wf=I.native3_workflow.raw.replaceAll("finite196-native3","finite196-native4").replaceAll("finite196 native3","finite196 native4");
 const oldPinLine=I.native3_workflow.raw.match(/^\s+pin=(.+)$/m)[1],newPinLine=W.match(/^\s+pin=(.+)$/m)[1];
 wf=wf.replace(oldPinLine,newPinLine).replace("Copy94 qualified objects and verify four fresh Lean sources","Copy106 exact existing objects and verify frozen fresh Lean sources");
 add("whole workflow exact limited successor",wf===W);
 add("first-only workflow and controller gates",W.includes("if: github.run_attempt == 1 && github.run_number == 1")&&C.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1" and')&&C.includes('os.environ["GITHUB_RUN_NUMBER"] == "1"'));
 add("workflow temp write/read identical",W.includes(')/"p196-finite196-native4-controller.py").write_bytes(raw)')&&W.includes('run: python3 "$RUNNER_TEMP/p196-finite196-native4-controller.py"'));
 add("artifact path matches OUT",W.includes("path: ${{ runner.temp }}/p196-finite196-native4-${{ github.run_id }}/")&&C.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native4-"+os.environ["GITHUB_RUN_ID"])'));
 add("publisher syntax only parses",(()=>{try{new Function(P);return true;}catch{return false;}})());
 add("manifest builder syntax only parses",(()=>{try{new Function(B);return true;}catch{return false;}})());
 add("publisher requires peer/release/stage and prior inactive",P.includes('!load("finite196_native4_peer_pin")')&&P.includes('!load("finite196_native4_release_pin")')&&P.includes('load("finite196_native4_stage_verification")?.status!=="ALL_PATHS_MATCH"')&&P.includes('load("finite196_native4_activation_successful")'));
 add("publisher actual-parent five-file pins",["CONTROLLER.py","MANIFEST.json","research-494839-finite196-native4-once.yml","PEER.json","ROOT_RELEASE.json"].every(p=>P.includes(p))&&P.includes('if(!H.equal(got,pin))throw Error("native4 actual-parent mismatch "+name)'));
 add("publisher actual-parent activation absent",P.includes('d.some(x=>x.name==="ACTIVATE.json")')&&P.includes('"/contents/"+root+"?ref="+head'));
 add("publisher sole-file child and nonforced CAS",P.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]')&&P.includes("parent_sha:head")&&P.includes("expected_sha:head")&&P.includes("force:false"));
 add("publisher unknown publication confirmation",P.includes('head===load("finite196_native4_activation_candidate_commit")')&&P.includes('status:"prior_publication_confirmed"'));
 add("activation runtime exact peer triple",C.includes('peer["status"] == "CLOSED_COMPACT_FINITE196_NATIVE4_CONTROL"')&&C.includes('peer["subject"]["controller"] == a["controller"]')&&C.includes('peer["subject"]["manifest"] == MANIFEST_PIN')&&C.includes('peer["subject"]["workflow"] == a["workflow"] and peer["findings"] == []'));
 add("activation runtime sole added path",C.includes('len(commit["files"]) == 1')&&C.includes('change["filename"] == ACTIVATION_PATH and change["status"] == "added"')&&C.includes('[p["sha"] for p in commit["parents"]] == [a["stage_commit"]]'));
 add("execution source/type then ready ordering",C.indexOf('receipt = invoke_original_guard')<C.indexOf('audit = import_type_audit')&&C.indexOf('if audit["status"] == "PASS":')<C.indexOf('"origin": "FRESH_SOURCE_AND_TYPE_PASS"'));
 add("copied provider restore precedes runtime/source",C.indexOf('ready = restore_qualified')<C.indexOf('lean = install_runtime')&&C.indexOf('lean = install_runtime')<C.indexOf('receipt = invoke_original_guard'));
 add("write permission preflight precedes restored/compiler work",C.indexOf('preflight = publish_blob')<C.indexOf('ready = restore_qualified'));
 add("runner immutable evidence writes only",C.includes('require(path in ("git/blobs", "git/trees"), "Immutable evidence publication only")')&&!/\/git\/refs|update_ref|create_commit/.test(C));
 return{schema:"P196_NATIVE4_DISTINCT_CONTROL_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"ALL_EXACT_STATIC_JOINS_PASS",comparisons:rows.length,findings,rows,derived_counts:derived,scope:"Pure JavaScript text/data joins only; no controller, Python, Lean, helper, publisher, source, driver, original endpoint or ref action."};
}
