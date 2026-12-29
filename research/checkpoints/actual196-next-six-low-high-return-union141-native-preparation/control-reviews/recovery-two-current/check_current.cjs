"use strict";
const {H}=require("./hash_runtime.cjs");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const parse=s=>JSON.parse(s);
const sameKeys=(a,b)=>eq(Object.keys(a).sort(),Object.keys(b).sort());
function pinEqual(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);}
function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}
function ascii(v){return canonical(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function assignment(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("missing "+name);let start=m.index+m[0].length,end=start,q=false,esc=false;const stack=[];for(;end<s.length;end++){const ch=s[end];if(q){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')q=false;continue;}if(ch==='"'){q=true;continue;}if(ch==="["||ch==="{")stack.push(ch);else if(ch==="]"||ch==="}"){const x=stack.pop();if((x==="[")!==(ch==="]"))throw Error("mismatched literal");if(!stack.length){end++;break;}}}const text=s.slice(start,end);return{start,end,text,value:parse(text)};}
function publicTypes(module,source){const out={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length,end=source.indexOf(":=",start);if(end<0)throw Error("missing theorem body");out[module+"."+m[1]]=source.slice(start,end);}return out;}
function auditTypes(endpoints,audit){const xs=[...audit.matchAll(/^example\b/gm)];if(xs.length!==endpoints.length)throw Error("wrong audit count");return Object.fromEntries(xs.map((m,i)=>{const start=m.index+m[0].length,end=audit.indexOf(":=",start);return[endpoints[i],audit.slice(start,end)];}));}
function ordered(v,names){return Array.isArray(v)?v:names.map(n=>v[n]);}
function nameCommands(s){return [...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);}
function normalizedArgs(v){return typeof v==="string"?v.trim().split(/\s+/):v;}
function forward(old,frames){let s=old;for(const f of frames){if(s.slice(f.start_utf16,f.start_utf16+f.old.length)!==f.old)throw Error("forward frame "+f.label);s=s.slice(0,f.start_utf16)+f.new+s.slice(f.start_utf16+f.old.length);}return s;}
function inverse(now,frames){let s=now;for(const f of frames.slice().reverse()){if(s.slice(f.start_utf16,f.start_utf16+f.new.length)!==f.new)throw Error("inverse frame "+f.label);s=s.slice(0,f.start_utf16)+f.old+s.slice(f.start_utf16+f.new.length);}return s;}
function verifyTargets(input,C){
 const F=input.files,scope=parse(F["scope.json"]),union=parse(input.baseline.union141),project=parse(F["PROJECT_CLOSURE.json"]),allow=parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),inventory=parse(F["FULL_TYPE_INVENTORY.json"]);
 const expected=["OneSixFourteenNineReturnFrontier","TwoEightHighThirdIncoming"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 C("scope exact ordered2/8/6",eq(scope.targets.map(t=>t.module),expected)&&scope.new_module_count===2&&scope.new_endpoint_count===8&&scope.new_native_stages===6&&scope.targets.reduce((s,t)=>s+t.endpoints.length,0)===8);
 C("literal141 selected context",scope.old_module_count===141&&scope.provider_union_count===141&&scope.portable_provider_ready_count===141&&F["PROVIDER_UNION141.json"]===input.baseline.union141);
 const accepted3=["TwoEightFourSixteenThirdLowerBounds","TenTwoSevenSixteenIncomingCover","NineTwelveFourThirteenIncomingCover","TenTwoSevenSixteenActualGrowingSelection","NineTwelveFourThirteenGrowingSelection","NineSevenSixteenLargeFourthReturnFrontier","NineFifteenOneTenIncoming","NineSevenTwelveSmallFourthObstruction","NineFifteenOneTenGrowingSelection"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 C("all separately accepted9 excluded from targets and imports",scope.targets.every(t=>!accepted3.includes(t.module)&&t.imports.every(m=>!accepted3.includes(m))));
 C("scope unarmed",scope.status==="PREPARED"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 C("helper schema stays literal next-six",allow.schema==="p196-next-six-source-review-schema-allowlist-v1"&&F["source_review_contract.py"]===input.baseline.source_review_helper);
 C("allowlist exactly2 current modules",["per_module","representation_per_module","reviewed_snapshot_commit_per_module","explicit_imported_types_representation_per_module"].every(k=>sameKeys(allow[k],Object.fromEntries(expected.map(m=>[m,true])))));
 C("complete endpoint inventory2/8",inventory.new_module_count===2&&inventory.new_endpoint_count===8&&inventory.modules.length===2);
 const seen=new Set(union.order),graph={};let sourceBytes=0,auditBytes=0;
 for(const [i,t]of scope.targets.entries()){
   const label="target"+i+"/"+t.module.split(".").at(-1),name=t.module.split(".").at(-1),source=F["sources/"+name+".lean.txt"],audit=F["sources/ImportedAudit-"+name+".lean.txt"],reviewText=F[t.original_source_review.local_file],r=parse(reviewText),api=parse(F["source-api/"+name+"/API_BINDINGS.json"]),ir=inventory.modules[i];
   const sh=H(source),ah=H(audit),rh=H(reviewText),publicRaw=publicTypes(t.module,source),auditRaw=auditTypes(t.endpoints,audit);
   sourceBytes+=sh.bytes;auditBytes+=ah.bytes;
   C(label+" complete source identity",sh.bytes===t.source_bytes&&sh.sha256===t.source_sha256&&sh.git_blob===t.source_git_blob&&pinEqual(sh,r.source)&&source===input.origins["target"+i+"/source"].content);
   C(label+" complete audit identity",ah.bytes===t.audit_bytes&&ah.sha256===t.audit_sha256&&ah.git_blob===t.audit_git_blob&&pinEqual(ah,r.audit)&&audit===input.origins["target"+i+"/audit"].content);
   C(label+" genuine identity",pinEqual(rh,t.original_source_review)&&reviewText===input.origins["target"+i+"/review"].content);
   C(label+" genuine current source status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&eq(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
   C(label+" exact endpoints and snapshot",r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.reviewed_commit===t.review_snapshot_commit&&r.reviewed_commit===t.source_origin_commit);
   for(const role of ["source","audit"]){const p=r[role],aliases=[r[role+"_origin_commit"],r[role+"_origin"],r[role+"_snapshot"],p.commit].filter(x=>x!==undefined);C(label+" "+role+" all origin aliases",aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"])&&p.path===t[role+"_origin_path"]&&input.origins["target"+i+"/"+role].origin.commit===t[role+"_origin_commit"]&&input.origins["target"+i+"/"+role].origin.path===t[role+"_origin_path"]);}
   C(label+" origin review address",input.origins["target"+i+"/review"].origin.commit===t.original_source_review.commit&&input.origins["target"+i+"/review"].origin.path===t.original_source_review.path);
   C(label+" full declared public coverage",eq(Object.keys(publicRaw),t.endpoints));
   C(label+" full source/audit types",t.endpoints.every(e=>publicRaw[e].trim()===auditRaw[e].trim()));
   for(const [key,raw,trim]of [["raw_public_types",publicRaw,false],["raw_expanded_types",auditRaw,false],["full_public_types",publicRaw,true],["full_expanded_types",auditRaw,true]])C(label+" "+key,eq(ordered(r[key],t.endpoints),t.endpoints.map(e=>trim?raw[e].trim():raw[e]))&&eq(api[key],r[key])&&eq(ir[key],r[key]));
   C(label+" caller vectors",t.endpoints.every(e=>eq(t.argument_order[e],normalizedArgs(r.argument_order[e]))&&t.explicit_argument_counts[e]===t.argument_order[e].length&&r.explicit_argument_counts[e]===t.explicit_argument_counts[e]));
   C(label+" exact audit applications",t.endpoints.every(e=>{const rx=new RegExp("\\b"+e.replace(/\./g,"\\.")+"\\s+"+t.argument_order[e].join("\\s+")+"\\b");return rx.test(audit);}));
   const sc=nameCommands(source),ac=nameCommands(audit);
   C(label+" complete axiom commands",eq(sc,t.source_axiom_commands)&&eq(ac,t.audit_axiom_commands)&&eq(sc.map(n=>t.endpoints.includes(n)?n:t.module+"."+n),t.endpoints)&&eq(ac,t.endpoints));
   const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);C(label+" exact imports and dependency order",eq(imports,t.imports)&&imports.filter(m=>m.startsWith("P196.")).every(m=>seen.has(m)));
   graph[t.module]=imports.filter(m=>m.startsWith("P196."));seen.add(t.module);
   C(label+" schema map and imported count",allow.per_module[t.module]===r.schema&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&allow.reviewed_snapshot_commit_per_module[t.module]===r.reviewed_commit&&t.explicit_imported_types===t.endpoints.length&&((r.explicit_imported_types===t.endpoints.length&&typeof r.explicit_imported_types==="number")||(r.explicit_imported_types===true&&r.full_type_count===t.endpoints.length)));
   C(label+" source API identity",api.module===t.module&&eq(api.endpoints,t.endpoints)&&pinEqual(api.source,sh)&&pinEqual(api.audit,ah)&&pinEqual(api.review,rh));
 }
 C("all source bytes80756 and audit bytes16214",sourceBytes===80756&&auditBytes===16214);
 C("project exact143 ordered modules",eq(project.project_order,union.order.concat(expected))&&seen.size===143);
 C("project exact new edges",Object.entries(graph).every(([m,es])=>eq(project.project_edges[m],es)));
 const before=parse(input.baseline.project);C("all old dependency edges literal",union.order.every(m=>eq(project.project_edges[m],before.project_edges[m])));
 C("all141 original provider rows literal",eq(project.old_modules,before.old_modules));
 return {module_count:2,endpoint_count:8,stages:6,source_bytes:sourceBytes,audit_bytes:auditBytes,new_edges:graph,project_edges:Object.values(project.project_edges).reduce((s,v)=>s+v.length,0)};
}

function functionBlocks(s){const matches=[...s.matchAll(/^(?:def|    def) ([A-Za-z0-9_]+)\([^\n]*\):/gm)],out={};for(let i=0;i<matches.length;i++){const m=matches[i],name=(m[0].startsWith("    ")?"NativeGate.":"")+m[1];if(name in out)throw Error("duplicate callable "+name);out[name]=s.slice(m.index,i+1<matches.length?matches[i+1].index:s.length);}return out;}
function verifyRuntime(input,C){
 const F=input.files,B=input.baseline,M=input.metadata,prefix=input.prefix,scope=parse(F["scope.json"]),contract=parse(F["CONTROL_REVIEW_CONTRACT.json"]),frames=input.frames,controller=F["prepare_next_history_gate.py"],workflow=F["research-serotine95-next-history.yml.txt"];
 C("actual source commit and parent",M.source.sha===input.source_commit&&eq(M.source.parents.map(p=>p.sha),[M.data.sha]));
 C("actual source tree and prefix",M.source.tree.sha===input.source_tree&&M.currentTree.sha===input.source_preparation_tree&&!M.currentTree.truncated);
 C("actual binding sole source parent",eq(M.binding.parents.map(p=>p.sha),[M.source.sha]));
 const leaves=Object.fromEntries(M.currentTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 const baseLeaves=Object.fromEntries(M.baselineTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 C("all supplied current whole texts match actual Git leaves",Object.entries(F).every(([p,s])=>{const h=H(s),e=leaves[p];return e&&e.mode==="100644"&&e.sha===h.git_blob&&e.size===h.bytes;}));
 C("controller exact22 reversible frames",frames.controller.length===22&&forward(B.controller,frames.controller)===controller&&inverse(controller,frames.controller)===B.controller);
 C("workflow exact3 reversible name frames",frames.workflow.length===3&&forward(B.workflow,frames.workflow)===workflow&&inverse(workflow,frames.workflow)===B.workflow);
 const permitted=["current description","constant/EXPECTED_MODULES","constant/EXPECTED_ENDPOINTS","constant/INPUT_PINS","constant/CONTROL_FILES","constant/EXECUTABLE_INPUT_FILES","complete target descriptor","scope schema","control schema","project schema","scope endpoints","scope stages","scope diagnostic","control endpoints","control stages","project modules","project endpoints and stages","inventory counts","target ordinal cap","accepted result counts","accepted endpoint counts","accepted process counts"];
 C("exact controller frame purpose set",eq(frames.controller.map(f=>f.label),permitted));
 const scalarPairs=[
 [
  "\"p196-next-eight-selected-history-fixed-scope-v1\"",
  "\"p196-next-two-remaining-return-fixed-scope-v1\""
 ],
 [
  "\"p196-next-eight-selected-history-control-review-v1\"",
  "\"p196-next-two-remaining-return-control-review-v1\""
 ],
 [
  "\"p196-next-eight-selected-history-project-closure-v1\"",
  "\"p196-next-two-remaining-return-project-closure-v1\""
 ],
 [
  "scope[\"new_module_count\"]==8 and scope[\"new_endpoint_count\"]==19",
  "scope[\"new_module_count\"]==2 and scope[\"new_endpoint_count\"]==8"
 ],
 [
  "scope[\"old_module_count\"]==scope[\"provider_union_count\"]==141 and scope[\"new_native_stages\"]==24",
  "scope[\"old_module_count\"]==scope[\"provider_union_count\"]==141 and scope[\"new_native_stages\"]==6"
 ],
 [
  "\"BLOCKED: fixed eight-module scope is not frozen\"",
  "\"BLOCKED: fixed two-module scope is not frozen\""
 ],
 [
  "review[\"new_module_count\"]==8 and review[\"new_endpoint_count\"]==19",
  "review[\"new_module_count\"]==2 and review[\"new_endpoint_count\"]==8"
 ],
 [
  "review[\"old_module_count\"]==141 and review[\"new_native_stages\"]==24",
  "review[\"old_module_count\"]==141 and review[\"new_native_stages\"]==6"
 ],
 [
  "project[\"old_module_count\"]==141 and project[\"new_module_count\"]==8",
  "project[\"old_module_count\"]==141 and project[\"new_module_count\"]==2"
 ],
 [
  "project[\"new_endpoint_count\"]==19 and project[\"new_native_stages\"]==24",
  "project[\"new_endpoint_count\"]==8 and project[\"new_native_stages\"]==6"
 ],
 [
  "full_inventory[\"new_module_count\"]==8 and full_inventory[\"new_endpoint_count\"]==19",
  "full_inventory[\"new_module_count\"]==2 and full_inventory[\"new_endpoint_count\"]==8"
 ],
 [
  "0<=index<len(EXPECTED_MODULES)==8",
  "0<=index<len(EXPECTED_MODULES)==2"
 ],
 [
  "len(self.receipts)==24 and len(self.accepted)==8",
  "len(self.receipts)==6 and len(self.accepted)==2"
 ],
 [
  "\"modules\":self.accepted,\"endpoint_count\":19,\"explicit_imported_types\":19",
  "\"modules\":self.accepted,\"endpoint_count\":8,\"explicit_imported_types\":8"
 ],
 [
  "\"strict_compilations\":8,\"official_same_object_replays\":8,\"native_processes\":24",
  "\"strict_compilations\":2,\"official_same_object_replays\":2,\"native_processes\":6"
 ]
];
 C("exact15 scalar/schema/count substitutions",frames.controller.slice(7).every((f,i)=>f.old===scalarPairs[i][0]&&f.new===scalarPairs[i][1]));
 C("exact description substitution",frames.controller[0].old==='"""Eight selected actual196 history modules over the unchanged141 accepted providers."""'&&frames.controller[0].new==='"""Two remaining return modules over the unchanged141 accepted providers."""');
 let positioned=B.controller;
 for(const f of frames.controller){if(f.label.startsWith("constant/")){const name=f.label.slice(9),a=assignment(positioned,name);C("exact literal frame/"+name,f.start_utf16===a.start&&f.old===a.text&&f.new===JSON.stringify(assignment(controller,name).value,null,1));}positioned=forward(positioned,[f]);}
 const descriptorFrame=frames.controller[6];C("descriptor frame is only its literal assignment",/^TARGET_DESCRIPTOR_SHA="[a-f0-9]{64}"$/.test(descriptorFrame.old)&&/^TARGET_DESCRIPTOR_SHA="[a-f0-9]{64}"$/.test(descriptorFrame.new));
 const names=[
 [
  "Verify eight selected actual196 history modules against 141 restored accepted providers",
  "Verify two remaining return modules against 141 restored accepted providers"
 ],
 [
  "Check eight modules, nineteen endpoints and 141 accepted providers",
  "Check two modules, eight endpoints and 141 accepted providers"
 ],
 [
  "Eight strict compiles, official same-object replays and nineteen full-type imported audits",
  "Two strict compiles, official same-object replays and eight full-type imported audits"
 ]
];
 C("workflow only exact display names",frames.workflow.every((f,i)=>f.old===names[i][0]&&f.new===names[i][1]));

 C("module constant2 and all8 endpoints",eq(assignment(controller,"EXPECTED_MODULES").value,scope.targets.map(t=>t.module))&&eq(assignment(controller,"EXPECTED_ENDPOINTS").value,scope.targets.flatMap(t=>t.endpoints)));
 const pins=assignment(controller,"INPUT_PINS").value,oldPins=assignment(B.controller,"INPUT_PINS").value,changedPins=Object.keys(pins).filter(k=>!eq(pins[k],oldPins[k]));
 const six=["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","git_origin_cache.py"];
 C("exact6 input-pin substitutions; all99 keys retained",Object.keys(pins).length===99&&sameKeys(pins,oldPins)&&eq(changedPins.slice().sort(),six.slice().sort()));
 C("all current new input pins",six.every(p=>pinEqual(H(F[p]),pins[p])));
 C("all historical input pin leaves retained",Object.keys(pins).filter(p=>!six.includes(p)).every(p=>eq(pins[p],oldPins[p])&&leaves[p]?.sha===baseLeaves[p]?.sha&&leaves[p]?.size===baseLeaves[p]?.size));
 const oldScope=parse(B.scope),oldFiles=new Set(oldScope.targets.flatMap(t=>[t.source_path.slice(prefix.length+1),t.audit_path.slice(prefix.length+1),t.original_source_review.local_file])),newFiles=scope.targets.flatMap(t=>[t.source_path.slice(prefix.length+1),t.audit_path.slice(prefix.length+1),t.original_source_review.local_file]);
 for(const [key,count]of [["CONTROL_FILES",120],["EXECUTABLE_INPUT_FILES",111]]){const was=assignment(B.controller,key).value,now=assignment(controller,key).value,at=was.findIndex(p=>oldFiles.has(p)),retained=was.filter(p=>!oldFiles.has(p)),insert=was.slice(0,at).filter(p=>!oldFiles.has(p)).length,wanted=retained.slice(0,insert).concat(newFiles,retained.slice(insert));C(key+" exact target-triplet substitution",eq(now,wanted)&&now.length===count&&new Set(now).size===count);}
 const descriptor=H(ascii(scope.targets)).sha256;
 C("complete descriptor canonical ASCII binding",controller.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"')&&contract.target_descriptor_sha256===descriptor);
 const oldBlocks=functionBlocks(B.controller),newBlocks=functionBlocks(controller),changed=Object.keys(oldBlocks).filter(k=>oldBlocks[k]!==newBlocks[k]);
 C("only4 callable blocks changed",sameKeys(oldBlocks,newBlocks)&&eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute"]));
 C("literal NativeGate.stage",newBlocks["NativeGate.stage"]===oldBlocks["NativeGate.stage"]);
 C("literal restoration, process limits and all remaining callable blocks",Object.keys(oldBlocks).filter(k=>!changed.includes(k)).every(k=>oldBlocks[k]===newBlocks[k]));
 C("cache reader single count line",frames.cache.old==="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 757, 203, 63"&&frames.cache.new==="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 759, 205, 63"&&B.cache_program.replace(frames.cache.old,frames.cache.new)===F["git_origin_cache.py"]&&F["git_origin_cache.py"].replace(frames.cache.new,frames.cache.old)===B.cache_program);

 const oldManifest=parse(B.cache_manifest),manifest=parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),binding=parse(F["ORIGIN_CACHE_BINDING.json"]);
 C("cache keeps literal first757 records",manifest.entries.length===759&&eq(manifest.entries.slice(0,757),oldManifest.entries));
 C("all63 opaque records retained",manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===63&&manifest.entries.slice(757).every(e=>e.content_kind==="utf8"));
 C("cache count and original commit domains",Object.keys(manifest.original_api_commits).length===205&&new Set(manifest.entries.map(e=>e.original_commit+":"+e.original_path)).size===759&&new Set(manifest.entries.map(e=>e.original_commit)).size===205);
 C("all historical commit metadata literal",Object.keys(oldManifest.original_api_commits).every(k=>eq(manifest.original_api_commits[k],oldManifest.original_api_commits[k])));
 for(const [sha,meta]of Object.entries(M.newOriginalCommits))C("new actual origin commit/"+sha,eq(manifest.original_api_commits[sha],meta));
 const originRows=Object.values(input.origins),wantedNew=new Set(originRows.map(r=>r.origin.commit+":"+r.origin.path).filter(k=>!oldManifest.entries.some(e=>e.original_commit+":"+e.original_path===k))),newRows=manifest.entries.slice(757);
 C("exact2 selected new ordinary addresses",newRows.length===2&&eq(newRows.map(e=>e.original_commit+":"+e.original_path).sort(),[...wantedNew].sort()));
 for(const e of newRows){const key=e.original_commit+":"+e.original_path,o=originRows.find(r=>r.origin.commit+":"+r.origin.path===key),h=H(o.content),parts=e.original_path.split("/"),chain=e.original_path_chain;let tree=M.newOriginalCommits[e.original_commit].tree.sha;let valid=chain.length===parts.length;for(let i=0;i<chain.length;i++){const q=chain[i];valid=valid&&q.parent_tree_sha===tree&&q.path===parts[i]&&(i+1<chain.length?q.type==="tree"&&q.mode==="040000":q.type==="blob"&&q.mode==="100644"&&q.sha===h.git_blob&&q.size===h.bytes);tree=q.sha;}C("new ordinary address/"+key,pinEqual(h,e.expected)&&e.original_root_tree===M.newOriginalCommits[e.original_commit].tree.sha&&valid&&e.cache_path===prefix+"/origin-cache/"+key.replace(":","/"));}
 C("all759 actual source cache leaves",manifest.entries.every(e=>{const r=leaves[e.cache_path.slice(prefix.length+1)];return r&&r.type==="blob"&&r.mode==="100644"&&r.sha===e.expected.git_blob_sha1&&r.size===e.expected.bytes;}));
 C("actual DATA cache binding",binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&binding.snapshot_commit===M.data.sha&&binding.snapshot_tree===M.data.tree.sha&&binding.cache_prefix===prefix+"/origin-cache"&&binding.address_count===759&&binding.original_api_commit_count===205&&binding.opaque_member_count===63&&binding.manifest_origin.commit===M.data.sha&&pinEqual(H(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),binding.manifest_origin));
 C("cache subtree exactly bound",M.currentTree.tree.find(e=>e.path==="origin-cache")?.sha===binding.snapshot_cache_tree);
 const oldContract=parse(B.review_contract),oldControl=parse(B.root_control);
 C("current report contract2/8/6/141",contract.required_report_schema==="p196-next-two-remaining-return-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===2&&contract.new_endpoint_count===8&&contract.new_native_stages===6&&contract.old_module_count===141&&contract.legacy_module_count===6&&contract.legacy_graft_count===111);
 C("all historical required literal conditions retained",eq(contract.required_literals,oldContract.required_literals));
 C("all102 operational role names retained",Object.keys(contract.roles).length===102&&sameKeys(contract.roles,oldContract.roles));
 const changedRoles=[];
 for(const [role,r]of Object.entries(contract.roles)){const rel=r.path.slice(prefix.length+1),e=leaves[rel],old=oldContract.roles[role];C("role/"+role,e&&r.path===prefix+"/"+rel&&e.mode==="100644"&&e.sha===r.git_blob&&e.size===r.bytes);if(!eq(r,old)){changedRoles.push(role);C("changed role full content/"+role,typeof F[rel]==="string"&&pinEqual(H(F[rel]),r));}else C("retained role authority/"+role,eq(oldControl[role],old)&&baseLeaves[rel]?.sha===e.sha&&baseLeaves[rel]?.size===e.size);}
 C("exact8 changed operational roles",eq(changedRoles.slice().sort(),["controller","workflow","project_closure","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist","full_type_inventory"].sort()));
 return{descriptor,controller_frames:22,workflow_frames:3,cache_frames:1,role_count:102,changed_roles:changedRoles,callable_blocks:Object.keys(oldBlocks).length,changed_callables:changed,native_stage:H(newBlocks["NativeGate.stage"]),cache_addresses:759,cache_origins:205,opaque_retained:63,baseline_controls_reused:true};
}

function verifyBinding(input,C){
 const F=input.files,B=input.bindingFiles,M=input.metadata,source=parse(B["binding/ACTUAL_SOURCE_BINDING.json"]),bound=parse(B["CONTROL_REVIEW_CONTRACT.json"]),contract=parse(F["CONTROL_REVIEW_CONTRACT.json"]),evidence=parse(B["binding/ACTUAL_GIT_EVIDENCE.json"]);
 const coreLeaves=Object.fromEntries(M.currentTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),bindingLeaves=Object.fromEntries(M.bindingTree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 C("four exact binding file changes",eq(Object.keys(bindingLeaves).filter(p=>bindingLeaves[p].sha!==coreLeaves[p]?.sha).sort(),Object.keys(B).filter(p=>p!=="binding/check_binding.cjs").sort()));
 C("binding observer already literal in source core",coreLeaves["binding/check_binding.cjs"].sha===bindingLeaves["binding/check_binding.cjs"].sha&&coreLeaves["binding/check_binding.cjs"].size===bindingLeaves["binding/check_binding.cjs"].size);
 C("all five complete binding texts",Object.entries(B).every(([p,s])=>{const h=H(s),e=bindingLeaves[p];return e&&e.sha===h.git_blob&&e.size===h.bytes&&e.mode==="100644";}));
 C("binding exact source and prefix",source.reviewed_commit===input.source_commit&&source.source_commit===input.source_commit&&source.source_tree===input.source_tree&&source.preparation_prefix===input.prefix&&source.preparation_tree===input.source_preparation_tree&&eq(source.source_actual_metadata,M.source));
 C("binding complete scope and controller",source.source_scope.commit===input.source_commit&&pinEqual(H(F["scope.json"]),source.source_scope)&&pinEqual(H(F["prepare_next_history_gate.py"]),source.controller));
 const changed=Object.keys(bound).filter(k=>!eq(bound[k],contract[k]));
 C("only actual identity contract fields change",eq(changed,["reviewed_commit","source_identity_binding_pending","actual_installer_core","status","actual_source_tree","actual_preparation_tree"])&&bound.reviewed_commit===input.source_commit&&bound.source_identity_binding_pending===false&&bound.actual_installer_core===input.source_commit&&bound.status==="ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING"&&bound.actual_source_tree===input.source_tree&&bound.actual_preparation_tree===input.source_preparation_tree);
 C("bound contract and Git evidence full pins",pinEqual(H(B["CONTROL_REVIEW_CONTRACT.json"]),source.current_control_contract_pin)&&pinEqual(H(B["binding/ACTUAL_GIT_EVIDENCE.json"]),source.actual_git_evidence_pin));
 C("bound operational roles and input pins",eq(source.roles,contract.roles)&&eq(source.input_pins,assignment(F["prepare_next_history_gate.py"],"INPUT_PINS").value));
 C("future identity and controls unspent",source.future_execution_identity===null&&source.current_control_reviews===null&&eq(source.allowed_scope_freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("literal native stage matches binding",pinEqual(H(functionBlocks(F["prepare_next_history_gate.py"])["NativeGate.stage"]),source.strict_native_stage)&&source.strict_native_stage.bytes===5290);
 C("actual Git evidence core and metadata",evidence.core_commit===input.source_commit&&eq(evidence.actual_commit_metadata,M.source)&&evidence.actual_preparation_tree===input.source_preparation_tree);
 for(const [field,key]of [["control_copy_leaves","CONTROL_FILES"],["executable_copy_leaves","EXECUTABLE_INPUT_FILES"]])C("actual complete "+field,eq(evidence[field],assignment(F["prepare_next_history_gate.py"],key).value.map(p=>coreLeaves[p])));
 const roles=Object.entries(evidence.roles);C("actual102 bound role leaves",roles.length===102&&roles.every(([k,v])=>eq(v,coreLeaves[contract.roles[k].path.slice(input.prefix.length+1)])));
 const inputs=Object.entries(evidence.inputs);C("actual99 bound input leaves",inputs.length===99&&inputs.every(([k,v])=>eq(v,coreLeaves[k])));
}

function verifyCurrentDifferences(input,C){
 const F=input.files,B=input.baseline,M=input.metadata,scope=parse(F["scope.json"]),types=parse(F["FULL_TYPE_INVENTORY.json"]),oldTypes=parse(B.inventory),oldScope=parse(B.scope),source=F["sources/OneSixFourteenNineReturnFrontier.lean.txt"];
 const before="    simp only [hg,ha0,hb0,hc0]",after="    simp only [show carry q (W-1) = 1 from hg,ha0,hb0,hc0]";
 C("only measured28-byte OneSix source repair",B.old_one_six_source.split(before).length===2&&B.old_one_six_source.replace(before,after)===source&&H(source).bytes===H(B.old_one_six_source).bytes+28);
 C("all eight complete endpoint interfaces unchanged",types.modules.every(t=>{const old=oldTypes.modules.find(x=>x.module===t.module);return old&&canonical(old)===canonical(t);}));
 C("unchanged suffix source and audit original pins",["source","audit"].every(k=>scope.targets[1][k+"_bytes"]===oldScope.targets[7][k+"_bytes"]&&scope.targets[1][k+"_sha256"]===oldScope.targets[7][k+"_sha256"]&&scope.targets[1][k+"_git_blob"]===oldScope.targets[7][k+"_git_blob"]));
 C("exact143 nodes and282 project edges",parse(F["PROJECT_CLOSURE.json"]).project_order.length===143&&Object.values(parse(F["PROJECT_CLOSURE.json"]).project_edges).reduce((n,a)=>n+a.length,0)===282);
 const entries=parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]).entries.slice(757);
 for(const e of entries){for(const [i,q]of e.original_path_chain.entries()){const tree=M.newOriginalTrees[q.parent_tree_sha],actual=tree&&tree.tree.find(x=>x.path===q.path),{parent_tree_sha,...row}=q;C("actual new-origin tree edge/"+e.original_commit+"/"+i,tree&&tree.sha===q.parent_tree_sha&&!tree.truncated&&actual&&canonical(actual)===canonical(row));}}
 const current=parse(F["source-reviews/OneSixFourteenNineReturnFrontier/COMBINED_REVIEW.json"]);
 C("current corrected OneSix genuine API identity",current.schema==="p196-independent-source-api-review-v1"&&current.reviewed_commit==="1505b96899079d86411640bb56572d61689a81e9"&&current.source_author_final==="bc0a9a68aa6be66fd3e2de2da23ab4d19da85978"&&H(F["source-reviews/OneSixFourteenNineReturnFrontier/COMBINED_REVIEW.json"]).git_blob==="d84e1fa7e78e8f45a285fbe58c6f71f1eda39d2c");
}

function verify(input){const checks=[];function C(name,ok){checks.push({name,pass:!!ok});}const targets=verifyTargets(input,C),runtime=verifyRuntime(input,C);verifyBinding(input,C);verifyCurrentDifferences(input,C);return{schema:"p196-current-runtime-independent-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,targets,runtime,checks,operations:{native:0,old_suites:0,original_requests:0,parser_invocations:0,archive_requests:0,ref_mutations:0}};}
module.exports={verify,H};
