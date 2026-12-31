return async function(H, sourceRaw, external, mode) {
"use strict";
const S=JSON.parse(sourceRaw), R={}, checks=[], models=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=x=>H.pin(x), copy=x=>JSON.parse(JSON.stringify(x));
function need(ok,label){checks.push({label,passed:!!ok});if(!ok)throw Error(label);}
need(S.schema==="p196.public-manifest.optional-origin.SOURCE.v1"&&S.status==="UNSELECTED_SOURCE_ONLY_ALTERNATIVES","source schema/status");
const expectedRoles=[
"history/core-legacy.py","history/core-compact.py","current/core-origin-legacy.py","current/core-origin-compact.py",
"history/tests78.py","history/tests90.py","current/tests88.py","current/tests100.py",
"literal/render.py","literal/stream.py","literal/generated.py","literal/cli.py","literal/validator.py","literal/accounting.py","literal/checkpoint_history.py",
"context/proposal.json","history/proposal.json","interface/context.json","interface/boundary.json","interface/tests88.json","interface/tests100.json",
"evidence/correspondence.json","evidence/measurement.json","reference/maintenance-config.json","bootstrap/hash-factory.js","source-check.js",
"measured/legacy2729.block","extension/fixed73.json","extension/duplicate.json","extension/metadata.json","extension/R10.json","extension/catalog.json"];
need(Array.isArray(S.records)&&eq(S.records.map(x=>x.role),expectedRoles),"complete ordered32 role domain");
for(const d of S.records){need(!(d.role in R),"unique role "+d.role);const raw=typeof d.complete_utf8==="string"?d.complete_utf8:typeof external==="function"?await external(d.role,d.identity):external[d.role];need(typeof raw==="string"&&eq(pin(raw),d.identity),"whole role "+d.role);R[d.role]=raw;}
const fixed={
"history/core-legacy.py":"259ae00101c6519a0151455272eef01ad2b8c8c2","history/core-compact.py":"990f570707cb050e0904678549d9e30b2bf1493f",
"current/core-origin-legacy.py":"3a44ffc010f52e9b2fbffcd4b2dd1d06a53240d2","current/core-origin-compact.py":"756ff9fb70662d6faecc4357351d2c4ac8bb39cf",
"history/tests78.py":"bb85e56c0e980ecadf1cf3f8a06d59446640d186","history/tests90.py":"0568dd8db94aad1d500754f99a115bfdf59c6331",
"current/tests88.py":"97da81ba966c55d1af2530193408f1756743d539","current/tests100.py":"8343d3f0c001c67a00a0f1e770fa27c0676dd447",
"literal/render.py":"2e94d4389cc33f08d7077e29c9d8d47259f8d136","literal/stream.py":"734b84c71a6531985d06bf8f00809f8f05648754",
"literal/generated.py":"5c1c9319a6a6f4c8eac796b0f02ac849125faabe","literal/cli.py":"ed337df838b73d2d7c177e2bf3c81e16c4382774",
"literal/validator.py":"4bcca5cfcc775e6c54c844cec361a03cc064e70e","literal/accounting.py":"19c6d5eaacbf17018ad4600f62966c19ff6446ec",
"literal/checkpoint_history.py":"260dcfbd331ba5693d1df60c74f3f1531bf6b39a","context/proposal.json":"dfb9d871f8bb551e9f57bd7833d3e9f7ef8f82c9",
"history/proposal.json":"1a1cf11556dbb522ffcf83c792acb356129d60c7"};
for(const [role,blob] of Object.entries(fixed))need(pin(R[role]).git_blob===blob,"fixed identity "+role);
const pairs=JSON.parse(R["evidence/correspondence.json"]).pairs;
const pairRoles=[
["origin-only-core","history/core-legacy.py","current/core-origin-legacy.py",4],
["compact-origin-core","history/core-compact.py","current/core-origin-compact.py",4],
["origin-only-tests","history/tests78.py","current/tests88.py",2],
["compact-origin-tests","history/tests90.py","current/tests100.py",2]];
need(pairs.length===4,"four complete pairs");
for(let i=0;i<pairs.length;i++){
const p=pairs[i], [name,oldRole,newRole,count]=pairRoles[i],before=R[oldRole],after=R[newRole];
need(p.role===name&&eq(p.before,pin(before))&&eq(p.after,pin(after))&&p.forward.length===count&&p.inverse.length===count,"pair pins/domain "+name);
for(const [input,target,spans,label] of [[before,after,p.forward,"forward"],[after,before,p.inverse,"inverse"]]){
let out="",last=0;for(const span of spans){need(Number.isSafeInteger(span.offset_utf16)&&span.offset_utf16>=last&&input.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before,"exact selected "+name+" "+label+" "+last);need(H.utf8(input.slice(0,span.offset_utf16)).length===span.offset_utf8,"byte coordinate "+name+" "+label+" "+last);out+=input.slice(last,span.offset_utf16)+span.after;last=span.offset_utf16+span.before.length;}need(out+input.slice(last)===target,"whole "+name+" "+label);
}}
function funcs(raw){const ns=[...raw.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};for(let i=0;i<ns.length;i++)out[ns[i][1]]=raw.slice(ns[i].index,i+1<ns.length?ns[i+1].index:raw.length).trimEnd();return out;}
function methodNames(raw){return [...raw.matchAll(/^    def (test\d+_[A-Za-z0-9_]+)\(self\):/gm)].map(m=>m[1]);}
for(const [oldRole,newRole,oldCount,newCount] of [["history/core-legacy.py","current/core-origin-legacy.py",13,15],["history/core-compact.py","current/core-origin-compact.py",15,17]]){
const a=funcs(R[oldRole]),b=funcs(R[newRole]);need(Object.keys(a).length===oldCount&&Object.keys(b).length===newCount,"complete function census "+newRole);for(const name of Object.keys(a))if(name!=="derive")need(a[name]===b[name],"literal old function "+newRole+":"+name);
need(Object.keys(b).filter(n=>!(n in a)).join(",")==="selected_origin_metadata,add_origin_metadata","only two new helpers "+newRole);
}
const legacy=funcs(R["current/core-origin-legacy.py"]),compact=funcs(R["current/core-origin-compact.py"]);
need(legacy.selected_origin_metadata===compact.selected_origin_metadata&&legacy.add_origin_metadata===compact.add_origin_metadata,"literal same origin helper across variants");
for(const [oldRole,newRole,oldCount,newCount] of [["history/tests78.py","current/tests88.py",78,88],["history/tests90.py","current/tests100.py",90,100]]){
const a=methodNames(R[oldRole]),b=methodNames(R[newRole]);need(a.length===oldCount&&b.length===newCount&&new Set(b).size===newCount&&eq(b.slice(0,oldCount),a),"literal old case domain "+newRole);
need(eq(b.slice(oldCount),methodNames(R["current/tests100.py"]).slice(90)),"same ten exact new methods "+newRole);
}

const AU=S.authoring_refinement,originHelperRaw=R["current/core-origin-legacy.py"].slice(R["current/core-origin-legacy.py"].indexOf("def selected_origin_metadata("),R["current/core-origin-legacy.py"].indexOf("def derive("));
need(eq(pin(AU.before.complete_utf8),AU.before.identity)&&eq(pin(originHelperRaw),AU.after),"preseal complete helper before/after pins");
const as=AU.span,ar=AU.before.complete_utf8;
need(ar.slice(as.offset_utf16,as.offset_utf16+as.before.length)===as.before&&H.utf8(ar.slice(0,as.offset_utf16)).length===as.offset_utf8,"preseal exact byte span");
need(ar.slice(0,as.offset_utf16)+as.after+ar.slice(as.offset_utf16+as.before.length)===originHelperRaw,"preseal whole helper forward");
need(originHelperRaw.slice(0,as.offset_utf16)+as.before+originHelperRaw.slice(as.offset_utf16+as.after.length)===ar,"preseal whole helper inverse");

const body=R["current/core-origin-legacy.py"], helper=legacy.selected_origin_metadata, insert=legacy.add_origin_metadata;
for(const [needle,label] of [
['requests = context.get("post_baseline_origins", [])',"optional empty default"],
['type(requests) is list and len(requests) <= 20',"bounded strict list"],
['if not requests:\n        return {}',"empty-context no-op"],
['set(request) == {\n            "path", "identity", "mode", "post_baseline_origin"}',"exact request fields"],
['path in unowned and path not in selected',"unique genuine unowned append"],
['type(identity["bytes"]) is int',"Boolean/float size refusal"],
['0 <= identity["bytes"] <= MAX_MANIFEST_BYTES',"literal per-payload limit"],
['type(value) is str and len(value) == length',"typed exact digest"],
['all(c in "0123456789abcdef" for c in value)',"lowercase digest domain"],
['type(request["mode"]) is str and request["mode"] in MODES',"strict supported mode"],
['"source_commit", "source_path", "source_blob", "source_mode", "reference_policy"',"complete exact origin fields"],
['source_path = safe_name(origin["source_path"])',"safe original path"],
['origin["source_blob"] == identity["git_blob"]',"unchanged original body identity"],
['origin["source_mode"] == request["mode"]',"unchanged original mode"],
['origin["reference_policy"] == "historical"',"historical role only"],
['source not in sources',"unique original source owner"],
['entry.get("type") == "blob"',"actual current blob type"],
['type(entry.get("bytes")) is int and entry["bytes"] == identity["bytes"]',"exact current integer size"],
['for event in B.events(raw):',"whole existing-row scan"],
['(origin["source_commit"], origin["source_path"]) not in sources',"existing source owner refusal"],
['body = payload(read_current, path, current[path], L)',"literal current-body guard"],
['L.ident(body) == request["identity"]',"whole SHA/Git/size join"],
['"reference_policy": "historical", "immutable_evidence": True',"exact frozen flags"],
['copy.deepcopy(request["post_baseline_origin"])',"origin copy without caller mutation"]
])need(helper.includes(needle),label);
for(const [needle,label] of [
['row.get("path") == safe_name(path)',"selected row path join"],
['row.get("blob") == origin["source_blob"]',"selected row blob join"],
['row.get("mode") == origin["source_mode"]',"selected row mode join"],
['field not in row or L.canonical(row[field]) == L.canonical(value)',"type-exact existing field conflict refusal"],
['result = copy.deepcopy(row)',"whole prior fields preserved"],
['result.update(copy.deepcopy(metadata))',"only exact five fields inserted"]
])need(insert.includes(needle),label);
for(const raw of [R["current/core-origin-legacy.py"],R["current/core-origin-compact.py"]]){
need(raw.includes("MAX_MANIFEST_BYTES = 100663296")&&raw.includes('need(len(result) <= MAX_MANIFEST_BYTES, "Unchanged 96 MiB manifest limit")'),"literal global cap "+pin(raw).git_blob);
need(raw.includes('unowned = sorted(set(current) - set(reverse) - set(v["additions"]) - {MAP_PATH})'),"actual owner-derived append domain "+pin(raw).git_blob);
need(raw.indexOf("origin_metadata = selected_origin_metadata")>raw.indexOf('need(set(relocation_history) <= set(unowned)')&&raw.indexOf('row = add_origin_metadata')<raw.indexOf('appends["new_files"].append(row)'),"origin validation/application order "+pin(raw).git_blob);
need(raw.includes('"current_payload_verified": True, "original_snapshot_membership": None')&&raw.includes('if origin_metadata else {})'),"qualified optional receipt "+pin(raw).git_blob);
}
const CH=R["literal/checkpoint_history.py"];
for(const needle of ['def post_baseline_origins(', 'def frozen_post_baseline_origins(', 'def selected_manifests(',
'row.get("immutable_evidence") is True','type(row.get("bytes")) is not int',
'origin.get("source_mode") not in {"100644", "100755"}',
'now["sha256"] != row["sha256"] or now["bytes"] != row["bytes"]'])
need(CH.includes(needle),"literal downstream consumer "+needle);
const tests=R["current/tests100.py"];
for(const needle of ['CH.post_baseline_origins(document, frozen_only=True)','CH.frozen_post_baseline_origins(root, document)','CH.selected_manifests(document, set(f["current"]))',
'with patch.dict(run.__globals__, {"C": O})','self.assertEqual(actual, previous)',
'self.refuses_origin(self.origin_fixture(21), "At most twenty")',
'"boolean-size", "float-size"', 'f["bodies"][path] = b"X" * len(f["bodies"][path])',
'"No original fetch"', '"No original read"', 'L.canonical(bound[field]), L.canonical(value)',
'"Original source already has an existing owner"', '"Frozen post-baseline current identity differs"'])
need(tests.includes(needle),"meaningful owned case "+needle);

const cfg=JSON.parse(R["reference/maintenance-config.json"]);
need(cfg.commands.length===39&&cfg.commands[0].argv.at(-1).includes("countTestCases()==78"),"literal existing39-stage config is reference only");
for(const [role,count,prior,coreRole,testsRole,preRole] of [
["interface/tests88.json",88,78,"current/core-origin-legacy.py","current/tests88.py","history/core-legacy.py"],
["interface/tests100.json",100,90,"current/core-origin-compact.py","current/tests100.py","history/core-compact.py"]]){
const m=JSON.parse(R[role]);need(m.expected_cases===count&&m.literal_predecessor_cases===prior&&m.new_cases===10&&m.actual_cases===null&&m.production_selection===null,"test count/authority "+role);
need(m.file_count===10&&m.files.length===10&&new Set(m.files.map(x=>x.path)).size===10,"complete10 fixture paths "+role);
need(m.total_bytes===m.files.reduce((s,x)=>s+x.identity.bytes,0),"complete fixture bytes "+role);
need(eq(m.exact_case_methods,methodNames(R[testsRole])),"exact fixture method domain "+role);
const byPath=Object.fromEntries(m.files.map(x=>[x.path,x]));
for(const [path,sourceRole] of [["public_manifest_rebind_core.py",coreRole],["test_public_manifest_rebinding.py",testsRole],["origin_predecessor_core.py",preRole],["tools/checkpoint_history.py","literal/checkpoint_history.py"],["public_manifest_binding_cli.py","literal/cli.py"],["public_generated_manifest_binding.py","literal/generated.py"],["tools/maintenance_preservation_edits.py","literal/render.py"],["tools/maintenance_preservation_map.py","literal/stream.py"],["tools/maintenance_history_accounting.py","literal/accounting.py"],["tools/physical_migration.py","literal/validator.py"]])
need(eq(byPath[path].identity,pin(R[sourceRole]))&&byPath[path].mode==="100644","whole fixture "+role+":"+path);
need(eq(m.command,cfg.commands[0].argv.map(x=>x.replace("countTestCases()==78","countTestCases()=="+count))),"only selected suite census changes "+role);
}
const boundary=JSON.parse(R["interface/boundary.json"]);
need(boundary.status==="SOURCE_ONLY_UNSELECTED"&&boundary.literal_cap===100663296&&!boundary.cap_raised,"unselected unchanged resource boundary");
need(Object.values(boundary.selection_prerequisites).every(x=>x===null)&&boundary.original_endpoint_requests===0&&boundary.native_invocations===0&&boundary.ref_updates===0,"no inferred authority/runtime/acquisition");
const P=JSON.parse(R["context/proposal.json"]),P0=JSON.parse(R["history/proposal.json"]),K=JSON.parse(R["interface/context.json"]);
need(P.bindings.length===20&&P.unchanged_existing_origins.length===2,"exact20 plus2 old-owner domain");
const changed=Object.keys(P).filter(k=>!eq(P[k],P0[k]));need(eq(changed,["source_outputs"]),"proposal successor changes only source-output pins");
const requested=P.bindings.map(b=>({path:b.path,identity:b.identity,mode:b.mode,post_baseline_origin:b.metadata_after.post_baseline_origin}));
need(eq(K.context_value,requested)&&eq(K.proposal,pin(R["context/proposal.json"]))&&K.current_expected_bindings===20&&K.maximum_bindings===20,"exact optional context projection");
need(eq(K.unchanged_existing_origins,P.unchanged_existing_origins)&&eq(K.original_interval,P.original_interval)&&eq(K.matrix_identity,P.matrix_identity),"retained old owners/interval/matrix");
need(K.root_original_snapshot_binding===null&&K.current_runtime_unowned_proof===null,"no source-only current/original membership credit");
for(let i=0;i<P.bindings.length;i++){const b=P.bindings[i],o=b.selected_original_occurrence;
need(b.identity.git_blob===b.required_current_row.blob&&b.identity.sha256===b.required_current_row.sha256&&b.identity.bytes===b.required_current_row.bytes&&b.mode===b.required_current_row.mode,"proposal exact tuple "+i);
need(b.metadata_after.reference_policy==="historical"&&b.metadata_after.immutable_evidence===true&&o.commit===b.metadata_after.post_baseline_origin.source_commit&&o.original_path===b.metadata_after.post_baseline_origin.source_path,"original selected occurrence linkage "+i);
need(b.all_original_role_versions.some(v=>v.original_path===o.original_path&&v.original_tuple[2]===b.identity.git_blob&&v.original_tuple[3]===b.identity.bytes&&v.occurrences.some(x=>x.commit===o.commit&&x.stage===o.stage&&x.side===o.side&&x.kind===o.kind)),"retained full original-role provenance "+i);
}

const block=R["measured/legacy2729.block"];
need(block.startsWith(",\n"),"exact new-row insertion framing");
const rows=JSON.parse("["+block.slice(2)+"]");
function render(row){return "    "+JSON.stringify(row,null,2).replace(/\n/g,"\n    ");}
function compactRow(row){const raw=render(row);if(!raw.startsWith("    {\n")||!raw.endsWith("\n    }"))throw Error("frame");let quoted=false,escaped=false,out="";for(const ch of raw.slice(6,-6)){if(quoted){out+=ch;if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch==='"')quoted=false;}else if(ch==='"'){out+=ch;quoted=true;}else if(![" ","\n","\r","\t"].includes(ch))out+=ch;}if(quoted||escaped)throw Error("quote");return "    {\n      "+out+"\n    }";}
need(rows.length===2729&&new Set(rows.map(x=>x.path)).size===2729,"complete2729 distinct new rows");
need(",\n"+rows.map(render).join(",\n")===block,"exact legacy renderer over all2729");
need(eq(rows.map(x=>x.path),rows.map(x=>x.path).sort()),"exact sorted append order");
const fresh=new Map(),tuple=x=>({mode:x.mode,type:x.type,git_blob:x.git_blob,bytes:x.bytes});
const fixedOps=JSON.parse(R["extension/fixed73.json"]).operations;
need(fixedOps.length===2729&&fixedOps.every(x=>x.operation==="A"&&x.before===null),"fixed73 all2729 additions");
for(const [index,op] of fixedOps.entries()){need(!fresh.has(op.path)&&op.after.type==="blob"&&Number.isSafeInteger(op.after.bytes),"fresh typed addition "+index);fresh.set(op.path,tuple(op.after));}
const relevant=[];
for(const role of ["extension/duplicate.json","extension/metadata.json","extension/R10.json","extension/catalog.json"]){
const E=JSON.parse(R[role]);let n=0;
for(const op of E.operations){if(!fresh.has(op.path))continue;need(eq(fresh.get(op.path),tuple(op.before)),"selected prospective preimage "+role+":"+op.path);if(op.operation==="M")fresh.set(op.path,tuple(op.after));else if(op.operation==="R"){need(!fresh.has(op.destination)&&eq(tuple(op.before),tuple(op.after)),"literal new-domain relocation "+op.path);fresh.delete(op.path);fresh.set(op.destination,tuple(op.after));}else throw Error("Unexpected selected prospective operation");n++;}
relevant.push({role,selected_operations:n});
}
need(fresh.size===2729,"complete current prospective new domain");
for(const [index,row] of rows.entries()){const t=fresh.get(row.path);need(t&&t.type==="blob"&&t.git_blob===row.blob&&t.mode===row.mode,"row/actual typed tuple "+index);}
const rowMap=new Map(rows.map(x=>[x.path,x])), originMap=new Map();
for(const old of P.unchanged_existing_origins)need(!rowMap.has(old.path),"old origin never selected "+old.path);

const joins=[];
for(const request of requested){const t=fresh.get(request.path),row=rowMap.get(request.path);
need(t&&row&&!originMap.has(request.path)&&t.type==="blob"&&t.mode===request.mode&&t.git_blob===request.identity.git_blob&&t.bytes===request.identity.bytes,"exact new-domain origin tuple "+request.path);
const metadata={bytes:request.identity.bytes,sha256:request.identity.sha256,reference_policy:"historical",immutable_evidence:true,post_baseline_origin:copy(request.post_baseline_origin)};
for(const field of Object.keys(metadata))need(!(field in row)||eq(row[field],metadata[field]),"no projected existing-field conflict "+request.path+":"+field);
originMap.set(request.path,metadata);
joins.push({path:request.path,current:copy(t),declared_sha256:request.identity.sha256,original:copy(request.post_baseline_origin),exact_new_A_domain:true});
}
const projected=rows.map(x=>({...copy(x),...(originMap.has(x.path)?copy(originMap.get(x.path)):{})}));
for(let i=0;i<rows.length;i++){const old=rows[i],after=projected[i];need(Object.keys(old).every(key=>eq(old[key],after[key]))&&(originMap.has(old.path)||render(old)===render(after)),"complete prior/unselected row preservation "+i);}
const legacyBlock=",\n"+projected.map(render).join(",\n"),compactBlock=",\n"+projected.map(compactRow).join(",\n"),priorCompact=",\n"+rows.map(compactRow).join(",\n");
const measure=JSON.parse(R["evidence/measurement.json"]);
need(eq(measure.proposal,pin(R["context/proposal.json"]))&&measure.source_rows===20&&measure.whole_new_rows===2729,"measurement domain");
need(eq(measure.typed_new_domain_joins,joins)&&measure.unchanged_old_owners_absent_from_new_domain===true,"complete20 typed join correspondence");
need(eq(measure.legacy_block,pin(legacyBlock))&&eq(measure.compact_block,pin(compactBlock)),"whole origin block identities");
need(measure.legacy_added_bytes===pin(legacyBlock).bytes-pin(block).bytes&&measure.compact_added_bytes===pin(compactBlock).bytes-pin(priorCompact).bytes,"exact origin byte deltas");
need(measure.selected_payload_total_bytes===requested.reduce((n,x)=>n+x.identity.bytes,0)&&measure.selected_payload_total_bytes===5928421,"bounded selected payload total");
need(measure.current_full_payloads_pending===true&&measure.original_membership_replayed_here===false&&measure.full_current_map_size===null&&measure.cap===100663296,"unread actual payload/original scope and unchanged cap");

function canonical(x){if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x);}
const isDict=x=>x!==null&&typeof x==="object"&&!Array.isArray(x), hasKeys=(x,k)=>isDict(x)&&eq(Object.keys(x).sort(),[...k].sort());
function modelPath(x){if(typeof x!=="string"||!x||x.startsWith("/")||x.includes("\\")||x.includes("\0")||x.split("/").some(p=>["",".",".."].includes(p)))throw Error("path");return x;}
function selectModel(requests,unowned,current,bodies,oldRows){
if(!Array.isArray(requests)||requests.length>20)throw Error("request bound");if(!requests.length)return {};
const chosen=new Map(),sources=new Set();
for(const r of requests){
if(!hasKeys(r,["path","identity","mode","post_baseline_origin"]))throw Error("request shape");
const p=modelPath(r.path),id=r.identity,o=r.post_baseline_origin;
if(!unowned.has(p)||chosen.has(p))throw Error("unowned");
if(!hasKeys(id,["bytes","sha256","git_blob"])||!Number.isSafeInteger(id.bytes)||id.bytes<0||id.bytes>100663296)throw Error("size");
if(typeof id.git_blob!=="string"||!/^[0-9a-f]{40}$/.test(id.git_blob)||typeof id.sha256!=="string"||!/^[0-9a-f]{64}$/.test(id.sha256))throw Error("digest");
if(!["100644","100755"].includes(r.mode)||!hasKeys(o,["source_commit","source_path","source_blob","source_mode","reference_policy"]))throw Error("context shape");
if(typeof o.source_commit!=="string"||!/^[0-9a-f]{40}$/.test(o.source_commit))throw Error("commit");
const sp=modelPath(o.source_path);if(o.source_blob!==id.git_blob||o.source_mode!==r.mode||o.reference_policy!=="historical")throw Error("source identity");
const sk=o.source_commit+"\0"+sp;if(sources.has(sk))throw Error("duplicate source");
const t=current[p];if(!isDict(t)||t.type!=="blob"||t.mode!==r.mode||t.git_blob!==id.git_blob||!Number.isSafeInteger(t.bytes)||t.bytes!==id.bytes)throw Error("current tuple");
chosen.set(p,r);sources.add(sk);
}
for(const row of oldRows){if(!("post_baseline_origin" in row))continue;const o=row.post_baseline_origin;if(!isDict(o)||typeof o.source_commit!=="string"||typeof o.source_path!=="string")throw Error("old owner type");if(sources.has(o.source_commit+"\0"+o.source_path))throw Error("existing owner");}
const result={};for(const [p,r] of chosen){if(typeof bodies[p]!=="string"||!eq(pin(bodies[p]),r.identity))throw Error("payload");result[p]={bytes:r.identity.bytes,sha256:r.identity.sha256,reference_policy:"historical",immutable_evidence:true,post_baseline_origin:copy(r.post_baseline_origin)};}return result;
}
function applyModel(row,path,m){if(!hasKeys(m,["bytes","sha256","reference_policy","immutable_evidence","post_baseline_origin"]))throw Error("field shape");const o=m.post_baseline_origin;if(row.path!==modelPath(path)||row.blob!==o.source_blob||row.mode!==o.source_mode)throw Error("row identity");for(const key of Object.keys(m))if(key in row&&canonical(row[key])!==canonical(m[key]))throw Error("field conflict");return{...copy(row),...copy(m)};}
function modelFixture(n=20){const requests=[],current={},bodies={},unowned=new Set();for(let i=0;i<n;i++){const path="research/control-"+i+".json",raw=JSON.stringify({fixture_only:true,index:i,text:" preserve  whitespace\n"},null,2)+"\n",identity=pin(raw);bodies[path]=raw;unowned.add(path);current[path]={type:"blob",mode:"100644",git_blob:identity.git_blob,bytes:identity.bytes};requests.push({path,identity,mode:"100644",post_baseline_origin:{source_commit:(i+1).toString(16).padStart(40,"0"),source_path:"original/fixture-"+i+"/MANIFEST.json",source_blob:identity.git_blob,source_mode:"100644",reference_policy:"historical"}});}return{requests,current,bodies,unowned,oldRows:[]};}
function runModel(f){return selectModel(f.requests,f.unowned,f.current,f.bodies,f.oldRows);}
function qualified(label,fn){const ok=fn();need(ok===true,"qualified model "+label);models.push({label,passed:true,qualification:"JavaScript finite strict-JSON model; no Python execution or original membership proof."});}
function refusesModel(label,change){qualified(label,()=>{const f=modelFixture(2);change(f);try{runModel(f);return false;}catch(e){return e instanceof Error;}});}

qualified("twenty exact synthetic bindings and caller immutability",()=>{const f=modelFixture(),before=canonical(f.requests),m=runModel(f);return Object.keys(m).length===20&&canonical(f.requests)===before&&Object.values(m).every(x=>x.immutable_evidence===true&&x.reference_policy==="historical");});
qualified("absent selection does not inspect malformed old-owner records",()=>eq(selectModel([],new Set(),{},{},[{post_baseline_origin:false}]),{}));
qualified("field splice preserves every unselected value and whole prior object",()=>{const f=modelFixture(1),m=runModel(f),p=f.requests[0].path,r={path:p,blob:f.current[p].git_blob,mode:"100644",reason:" keep  exact\n",unknown:{zero:0,truth:false}},before=canonical(r),a=applyModel(r,p,m[p]);return canonical(r)===before&&Object.keys(r).every(k=>canonical(r[k])===canonical(a[k]))&&eq(applyModel(a,p,m[p]),a);});
for(const [label,change] of [
["Boolean byte size",f=>{f.requests[0].identity.bytes=true;}],
["fractional byte size",f=>{f.requests[0].identity.bytes=1.5;}],
["negative byte size",f=>{f.requests[0].identity.bytes=-1;}],
["oversized payload",f=>{f.requests[0].identity.bytes=100663297;}],
["extra identity field",f=>{f.requests[0].identity.type="blob";}],
["non-list selection",f=>{f.requests={};}],
["twenty-one selection",f=>{Object.assign(f,modelFixture(21));}],
["owned destination",f=>{f.unowned.delete(f.requests[0].path);}],
["duplicate destination",f=>{f.requests[1].path=f.requests[0].path;}],
["duplicate source",f=>{const a=f.requests[0].post_baseline_origin,b=f.requests[1].post_baseline_origin;b.source_commit=a.source_commit;b.source_path=a.source_path;}],
["existing original owner",f=>{f.oldRows.push({post_baseline_origin:copy(f.requests[0].post_baseline_origin)});}],
["changed current type",f=>{f.current[f.requests[0].path].type="tree";}],
["changed current mode",f=>{f.current[f.requests[0].path].mode="100755";}],
["changed current byte count",f=>{f.current[f.requests[0].path].bytes++;}],
["changed current payload",f=>{f.bodies[f.requests[0].path]+=" ";}],
["wrong whole SHA",f=>{f.requests[0].identity.sha256="f".repeat(64);}],
["non-string mode",f=>{f.requests[0].mode=[];}],
["malformed commit",f=>{f.requests[0].post_baseline_origin.source_commit="a".repeat(39);}],
["unsafe original path",f=>{f.requests[0].post_baseline_origin.source_path="../MANIFEST.json";}],
["reassigned original blob",f=>{f.requests[0].post_baseline_origin.source_blob="0".repeat(40);}],
["reassigned original mode",f=>{f.requests[0].post_baseline_origin.source_mode="100755";}],
["nonhistorical policy",f=>{f.requests[0].post_baseline_origin.reference_policy="live";}],
["unknown origin field",f=>{f.requests[0].post_baseline_origin.unchecked=true;}],
["unknown request field",f=>{f.requests[0].unchecked=true;}]
])refusesModel(label,change);

for(const [field,value] of [["bytes",true],["sha256","0".repeat(64)],["reference_policy","live"],["immutable_evidence",1],["post_baseline_origin",{}]]){
qualified("type-exact selected field conflict "+field,()=>{const f=modelFixture(1),p=f.requests[0].path,m=runModel(f)[p],r={path:p,blob:f.current[p].git_blob,mode:"100644",...copy(m),[field]:value};try{applyModel(r,p,m);return false;}catch(e){return e instanceof Error;}});
}
for(const [field,value] of [["path","elsewhere.json"],["blob","0".repeat(40)],["mode","100755"]]){
qualified("exact row identity conflict "+field,()=>{const f=modelFixture(1),p=f.requests[0].path,m=runModel(f)[p],r={path:p,blob:f.current[p].git_blob,mode:"100644",[field]:value};try{applyModel(r,p,m);return false;}catch(e){return e instanceof Error;}});
}
if(mode==="legacy-block")return legacyBlock;
if(mode==="compact-block")return compactBlock;
if(mode==="context")return R["interface/context.json"];
need(mode==="check","explicit bounded check mode");
const result={schema:"p196.public-manifest.optional-origin.check-result.v1",status:"PASS_SOURCE_ONLY",source:pin(sourceRaw),conditions:checks.length,qualified_models:models.length,complete_checks:checks,models,
roles:S.records.map(d=>({role:d.role,identity:d.identity})),variants:[{name:"origin-only",required_python_cases:88,actual:null},{name:"compact-plus-origin",required_python_cases:100,actual:null}],
whole_pairs:4,exact_spans:12,selected_origin_rows:20,existing_origins_untouched:2,complete_new_rows:2729,relevant_extension_operations:relevant,
legacy_origin_block:pin(legacyBlock),compact_origin_block:pin(compactBlock),metadata_added_bytes:{legacy:measure.legacy_added_bytes,compact:measure.compact_added_bytes},
current_full_payloads_read:false,original_snapshot_membership_replayed:false,full_current_map_size:null,cap:100663296,root_selection:null,authority:null,native:false,original_endpoint_requests:0,ref_updates:0,
qualification:"All Python is unrun. JavaScript models cover finite strict JSON values; Python float-versus-int refusal is source-bound and owned by the unrun case94. Original occurrence authority comes from separately selected Root proof; current payloads and unowned membership are checked during actual derive. Compact persistence remains unselected until the independently authored maintained-writer compatibility source is accepted and exact dependencies joined."};
return JSON.stringify(result,null,2)+"\n";
};