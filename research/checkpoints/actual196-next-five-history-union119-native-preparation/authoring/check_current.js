'use strict';

function lineFrames(before,after){
 const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[],w=b.length+1,dp=new Uint16Array((a.length+1)*w);
 for(let i=a.length-1;i>=0;i--)for(let j=b.length-1;j>=0;j--)dp[i*w+j]=a[i]===b[j]?1+dp[(i+1)*w+j+1]:Math.max(dp[(i+1)*w+j],dp[i*w+j+1]);
 let i=0,j=0,frames=[],f=null;
 const flush=()=>{if(f){f.before=f.before.join("");f.after=f.after.join("");frames.push(f);f=null;}};
 while(i<a.length||j<b.length){if(i<a.length&&j<b.length&&a[i]===b[j]){flush();i++;j++;}else{if(!f)f={before_line:i,after_line:j,before:[],after:[]};if(j>=b.length||(i<a.length&&dp[(i+1)*w+j]>=dp[i*w+j+1]))f.before.push(a[i++]);else f.after.push(b[j++]);}}
 flush();return frames;
}
function applyLineFrames(text,frames,inverse=false){
 const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[];
 for(const f of [...frames].reverse()){const at=inverse?f.after_line:f.before_line,old=inverse?f.after:f.before,value=inverse?f.before:f.after,n=(old.match(/[^\n]*\n|[^\n]+$/g)||[]).length;
 if(lines.slice(at,at+n).join("")!==old)throw Error("Reversible frame before mismatch");lines.splice(at,n,value);}
 return lines.join("");
}


function stable(v){if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";return JSON.stringify(v);}
function jsonFrames(before,after,path=[]){
 if(stable(before)===stable(after))return [];
 if(Array.isArray(before)&&Array.isArray(after)){
  const frames=[],cur=JSON.parse(JSON.stringify(before)),keyed=before.every(x=>x&&typeof x==="object"&&typeof x.module==="string")&&after.every(x=>x&&typeof x==="object"&&typeof x.module==="string");
  if(keyed){const wanted=new Set(after.map(x=>x.module));for(let i=cur.length-1;i>=0;i--)if(!wanted.has(cur[i].module)){frames.push({op:"splice",path,index:i,before:[cur[i]],after:[]});cur.splice(i,1);}}
  const common=Math.min(cur.length,after.length);
  for(let i=0;i<common;i++)frames.push(...jsonFrames(cur[i],after[i],[...path,i]));
  if(cur.length!==after.length)frames.push({op:"splice",path,index:common,before:cur.slice(common),after:after.slice(common)});
  return frames;
 }
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  const out=[];for(const k of [...new Set([...Object.keys(before),...Object.keys(after)])]){const bp=Object.prototype.hasOwnProperty.call(before,k),ap=Object.prototype.hasOwnProperty.call(after,k);if(!bp||!ap)out.push({op:"property",path:[...path,k],before_present:bp,after_present:ap,...(bp?{before:before[k]}:{}),...(ap?{after:after[k]}:{})});else out.push(...jsonFrames(before[k],after[k],[...path,k]));}return out;
 }
 return [{op:"value",path,before,after}];
}
function applyJsonFrames(value,frames,inverse=false){
 let root=JSON.parse(JSON.stringify(value));for(const raw of inverse?[...frames].reverse():frames){const f=raw,old=inverse?f.after:f.before,now=inverse?f.before:f.after;
  if(f.op==="splice"){let at=root;for(const p of f.path)at=at[p];if(stable(at.slice(f.index,f.index+old.length))!==stable(old))throw Error("JSON splice before");at.splice(f.index,old.length,...JSON.parse(JSON.stringify(now)));}
  else {let at=root;for(const p of f.path.slice(0,-1))at=at[p];const key=f.path.at(-1);if(f.op==="property"){const bp=inverse?f.after_present:f.before_present,ap=inverse?f.before_present:f.after_present;if(Object.prototype.hasOwnProperty.call(at,key)!==bp||(bp&&stable(at[key])!==stable(old)))throw Error("JSON property before");if(ap)at[key]=JSON.parse(JSON.stringify(now));else delete at[key];}else{if(f.path.length===0){if(stable(root)!==stable(old))throw Error("JSON root before");root=JSON.parse(JSON.stringify(now));}else{if(stable(at[key])!==stable(old))throw Error("JSON value before");at[key]=JSON.parse(JSON.stringify(now));}}}
 }return root;
}

function receiverBlocks(s){const ds=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],o={};for(let i=0;i<ds.length;i++)o[ds[i][1]]=s.slice(ds[i].index,i+1<ds.length?ds[i+1].index:s.length);return o;}
function methods(s){const body=receiverBlocks(s).NativeGate,ms=[...body.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],body.slice(m.index,ms[i+1]?.index??body.length)]));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^#print/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
function sfSorted(x){return Array.isArray(x)?x.map(sfSorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sfSorted(x[k])])):x;}
function sfPythonJson(x){return (JSON.stringify(sfSorted(x),null,2)+"\n").replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}

function run(input,H){
 const checks=[],check=(id,value)=>checks.push({id,passed:!!value}),same=(a,b)=>stable(a)===stable(b);
 const F=id=>{if(typeof input.files[id]!=="string")throw Error("Missing complete text "+id);return input.files[id];},P=id=>JSON.parse(F(id));
 const manifest=input.manifest,meta=manifest.metadata,prefix=manifest.source_prefix,baseprefix=manifest.baseline_prefix;
 for(const [role,r]of Object.entries(manifest.references))check("whole-reference/"+role,same(H(F(role)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 check("reference-boundary",Object.keys(manifest.references).length===manifest.ordinary_reference_count&&manifest.opaque_reference_bodies===0&&manifest.original_endpoint_references===0);
 check("reference-complete-byte-count",Object.values(manifest.references).reduce((n,r)=>n+r.bytes,0)===manifest.complete_text_bytes);
 check("no-original-log-or-archive-input",Object.values(manifest.references).every(r=>!/\.(?:olean|tar|gz|zip)$|ORIGINAL_(?:JOB_)?LOG\.txt|ORIGINAL_RECEIVER_LOG\.txt/i.test(r.path)));
 const scope=P("current/scope.json"),targets=scope.targets,inv=P("current/FULL_TYPE_INVENTORY.json"),schemas=P("current/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),project=P("current/PROJECT_CLOSURE.json");
 const ctl=F("current/prepare_next_history_gate.py"),oldctl=F("baseline/prepare_next_history_gate.py"),oldScope=P("baseline/scope.json"),oldTargets=P("baseline/RUNTIME_TARGETS.json").targets;
 function constant(source,name,object=false){const a=object?["\\{","\\}"]:["\\[","\\]"],m=source.match(new RegExp("^"+name+"=("+a[0]+"[\\s\\S]*?^"+a[1]+")","m"));if(!m)throw Error("Missing constant "+name);return JSON.parse(m[1]);}
 const expectedModules=constant(ctl,"EXPECTED_MODULES"),expectedEndpoints=constant(ctl,"EXPECTED_ENDPOINTS"),pins=constant(ctl,"INPUT_PINS",true),oldPins=constant(oldctl,"INPUT_PINS",true);
 const controls=constant(ctl,"CONTROL_FILES"),execs=constant(ctl,"EXECUTABLE_INPUT_FILES"),contract=P("current/CONTROL_REVIEW_CONTRACT.json");
 const row=P("current/PROVIDER_UNION119.json").providers.at(-1),small=row.module;
 check("counts-five-seven-fifteen-119",scope.new_module_count===5&&scope.new_endpoint_count===7&&scope.new_native_stages===15&&scope.old_module_count===119&&scope.provider_union_count===119);
 check("exact-five-target-order",same(targets.map(t=>t.module),oldTargets.slice(1).map(t=>t.module))&&same(expectedModules,targets.map(t=>t.module)));
 check("exact-seven-endpoint-order",expectedEndpoints.length===7&&same(expectedEndpoints,targets.flatMap(t=>t.endpoints)));
 check("accepted-SmallFourth-import-only",!expectedModules.includes(small)&&targets[0].imports.includes(small));
 check("accepted-WidthEleven-import-only",!expectedModules.includes("P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile"));
 check("inactive-scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("same-five-freeze-fields",same(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 const canonical=stable(targets).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 check("target-descriptor-pin",H(canonical).sha256===contract.target_descriptor_sha256&&ctl.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 check("five-target-runtime-json",same(P("current/RUNTIME_TARGETS.json").targets,targets));
 for(const t of targets){
  const rel=p=>p.slice(prefix.length+1),source=F("current/"+rel(t.source_path)),audit=F("current/"+rel(t.audit_path)),review=P("current/"+t.original_source_review.local_file),api=extractNative119(source,audit,t.module),inventory=inv.modules.find(r=>r.module===t.module);
  check("source-origin-bytes/"+t.module,same(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  check("audit-origin-bytes/"+t.module,same(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  check("genuine-report-bytes/"+t.module,same(H(F("current/"+t.original_source_review.local_file)),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  check("complete-public-set/"+t.module,same(api.public_names,t.endpoints)&&api.example_count===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("complete-type-map/"+t.module+"/"+key,same(api[key],inventory[key]));
  check("full-public-imported-equality/"+t.module,same(api.full_public_types,api.full_expanded_types));
  for(const ep of t.endpoints)check("explicit-caller/"+ep,api.calls[ep].endpoint===ep&&same(api.calls[ep].args,t.argument_order[ep])&&api.calls[ep].args.length===t.explicit_argument_counts[ep]);
  check("source-imports/"+t.module,same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),t.imports));
  check("audit-import/"+t.module,same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),[t.module]));
  check("review-status/"+t.module,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false&&review.module===t.module&&same(review.endpoints,t.endpoints));
  check("review-schema/"+t.module,review.schema===t.source_review_schema&&schemas.per_module[t.module]===review.schema&&schemas.representation_per_module[t.module]===t.source_review_representation);
  check("review-snapshot/"+t.module,schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&(t.review_snapshot_commit===null?!Object.hasOwn(review,"reviewed_commit"):review.reviewed_commit===t.review_snapshot_commit));
  for(const role of ["source","audit"]){
   const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],r=review[role],values=aliases.filter(k=>Object.hasOwn(review,k)).map(k=>review[k]);if(Object.hasOwn(r,"commit"))values.push(r.commit);
   const gitValues=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);
   check("review-origin-aliases/"+t.module+"/"+role,values.length>0&&values.every(v=>v===t[role+"_origin_commit"]));
   check("review-file-identity/"+t.module+"/"+role,r.path===t[role+"_origin_path"]&&r.bytes===t[role+"_bytes"]&&r.sha256===t[role+"_sha256"]&&gitValues.length>0&&gitValues.every(v=>v===t[role+"_git_blob"]));
  }
  const ordered=v=>Array.isArray(v)?v:t.endpoints.map(ep=>v[ep]),rawPub=t.endpoints.map(ep=>api.raw_public_types[ep]),rawAud=t.endpoints.map(ep=>api.raw_expanded_types[ep]);
  if(t.source_review_representation==="standard-endpoint-maps-trimmed"){
   check("review-standard-complete-types/"+t.module,!Array.isArray(review.full_public_types)&&!Array.isArray(review.full_expanded_types)&&same(review.full_public_types,api.full_public_types)&&same(review.full_expanded_types,api.full_expanded_types));
   check("review-standard-flags/"+t.module,same(review.blockers,[])&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  }else check("review-custom-complete-types/"+t.module,t.source_review_representation==="root95-ordered-raw-arrays"&&same(review.raw_public_types,rawPub)&&same(review.raw_expanded_types,rawAud)&&review.full_type_count===1&&review.checks_passed===100);
  for(const [key,values]of [["raw_public_types",rawPub],["raw_expanded_types",rawAud]])if(Object.hasOwn(review,key))check("review-raw-alias/"+t.module+"/"+key,same(ordered(review[key]),values));
  const imported=schemas.explicit_imported_types_representation_per_module[t.module];
  check("review-explicit-imported-type-form/"+t.module,imported==="exact-count"?Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===t.endpoints.length:imported==="true-flag-with-explicit-full-count"?review.explicit_imported_types===true&&review.full_type_count===t.endpoints.length:imported==="absent-with-full-type-count"&&!Object.hasOwn(review,"explicit_imported_types"));
  if(review.explicit_argument_counts)check("review-explicit-call-counts/"+t.module,same(ordered(review.explicit_argument_counts),t.endpoints.map(ep=>t.explicit_argument_counts[ep])));
  if(review.argument_order)check("review-caller-order/"+t.module,same(ordered(review.argument_order).map(x=>typeof x==="string"?x.split(/\s+/):x),t.endpoints.map(ep=>t.argument_order[ep])));
  if(t!==targets[0]){
   const old=oldTargets.find(x=>x.module===t.module),copy=JSON.parse(JSON.stringify(t));copy.source_path=old.source_path;copy.audit_path=old.audit_path;
   check("other-four-descriptor-literal/"+t.module,same(copy,old));
  }
 }
 check("current-zero-source",targets[0].source_origin_commit==="408cdb157f607d8c222765eefc1ee0ba525d915c");
 check("original-zero-audit",targets[0].audit_origin_commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479");
 check("current-zero-genuine",targets[0].original_source_review.commit==="6a2b2d20b60d7065834f53ba11f2998d8775ddb1"&&targets[0].source_review_representation==="standard-endpoint-maps-trimmed");
 check("seven-full-type-inventory",inv.new_module_count===5&&inv.new_endpoint_count===7&&same(inv.modules,P("baseline/FULL_TYPE_INVENTORY.json").modules.slice(1)));
 const oldU=P("baseline/PROVIDER_UNION118.json"),union=P("current/PROVIDER_UNION119.json");
 check("base118-exact-body",F("current/PROVIDER_UNION118.json")===F("baseline/PROVIDER_UNION118.json"));
 check("all118-provider-rows-literal",same(union.providers.slice(0,118),oldU.providers)&&same(union.order.slice(0,118),oldU.order));
 check("119-unique-providers",union.provider_count===119&&union.source_object_files===238&&union.providers.length===119&&new Set(union.order).size===119&&same(union.order,union.providers.map(p=>p.module)));
 check("provider119-SmallFourth",union.order.at(-1)===small&&row.restoration==="received_small_fourth"&&row.accepted_key===null&&row.accepted_proof_replay_allowed===false);
 check("project124-order-literal",same(project.project_order,P("baseline/PROJECT_CLOSURE.json").project_order)&&project.project_order.length===124);
 check("project124-edges-literal",same(project.project_edges,P("baseline/PROJECT_CLOSURE.json").project_edges));
 check("project-old119-plus-five",same(project.project_order,[...union.order,...expectedModules])&&project.old_modules.length===119&&project.new_modules.length===5);
 check("legacy-six-and111-grafts",scope.legacy_module_count===6&&scope.legacy_graft_count===111&&project.legacy_graft_count===111);
 const oldBlocks=receiverBlocks(oldctl),blocks=receiverBlocks(ctl),om=methods(oldctl),nm=methods(ctl);
 check("28-top-level-blocks",Object.keys(blocks).length===28&&same(Object.keys(blocks),Object.keys(oldBlocks)));
 check("exact-five-changed-blocks",same(Object.keys(blocks).filter(k=>blocks[k]!==oldBlocks[k]),["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 for(const name of Object.keys(blocks).filter(k=>blocks[k]===oldBlocks[k]))check("literal-controller/"+name,H(blocks[name]).git_blob===H(oldBlocks[name]).git_blob);
 check("seven-native-methods",Object.keys(nm).length===7&&same(Object.keys(nm),Object.keys(om)));
 check("two-changed-native-methods",same(Object.keys(nm).filter(k=>nm[k]!==om[k]),["__init__","execute"]));
 for(const name of Object.keys(nm).filter(k=>nm[k]===om[k]))check("literal-native/"+name,H(nm[name]).git_blob===H(om[name]).git_blob);
 check("literal-stage5290",H(nm.stage).bytes===5290&&H(nm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 check("strict-native-flags",ctl.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("native-8GiB1200oneCPU",ctl.includes("CAP=8*1024**3\nBUDGET=1200")&&blocks.native_limits===oldBlocks.native_limits&&blocks.child_limits===oldBlocks.child_limits);
 const oldPrep=oldBlocks.prepare.slice(0,oldBlocks.prepare.indexOf('    assert len(old)==118 and len(old)*2==236 and set(old)==set(EXPECTED_OLD_MODULES)'));
 const newPrep=blocks.prepare.slice(0,blocks.prepare.indexOf('    assert len(old)==118 and len(old)*2==236 and set(old)==set(EXPECTED_UNION118_MODULES)'));
 check("entire118-prepare-prefix-literal",newPrep===oldPrep.replace('len(by118)==118 and union118["order"]==EXPECTED_OLD_MODULES','len(by118)==118 and union118["order"]==EXPECTED_UNION118_MODULES'));
 check("explicit118-snapshot-conservation",ctl.includes('old118_snapshot=canonical_json(old)')&&ctl.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION118_MODULES})==old118_snapshot'));
 check("new119-final-context",ctl.includes('assert len(old)==119 and len(old)*2==238 and set(old)==set(EXPECTED_OLD_MODULES)')&&ctl.includes('assert len(dependencies)==119'));
 check("15-stage-five-acceptance-boundary",nm.execute.includes('len(self.receipts)==15 and len(self.accepted)==5')&&nm.execute.includes('"endpoint_count":7,"explicit_imported_types":7'));
 const adapter=F("current/git_origin_cache.py"),oldAdapter=F("baseline/git_origin_cache.py");
 check("cache-reader-only-prefix-and-counts",adapter===oldAdapter.replaceAll(baseprefix,prefix).replace("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 401, 75, 40","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 414, 79, 41"));
 const sr=F("current/source_review_contract.py"),oldSR=F("baseline/source_review_contract.py");
 check("source-review-helper-only-schema-label",sr===oldSR.replace("fixed six-module gate","fixed five-module gate").replace("p196-next-six-source-review-schema-allowlist-v1","p196-next-five-source-review-schema-allowlist-v1"));
 check("schema-coupling",schemas.schema==="p196-next-five-source-review-schema-allowlist-v1"&&sr.includes('schemas["schema"] == "'+schemas.schema+'"')&&blocks.preflight.includes('schemas["schema"]=="'+schemas.schema+'"'));
 const rst=F("current/restore_received_small_fourth.py"),oldRst=F("baseline/restore_received_width_eleven.py"),rd=P("current/RESTORATION_DELTA.json");
 check("restorer-nine-utility-functions-literal",rst.slice(rst.indexOf("def require("),rst.indexOf("def restore("))===oldRst.slice(oldRst.indexOf("def require("),oldRst.indexOf("def restore(")));
 check("restorer-21-reversible-frames",rd.frames.length===21&&applyLineFrames(oldRst,rd.frames)===rst&&applyLineFrames(rst,rd.frames,true)===oldRst);
 check("restorer-no-subprocess-network-tool",!/^import .*subprocess|^from (?:subprocess|requests|urllib)|^import (?:requests|urllib)|subprocess\.|urlopen\(/m.test(rst));
 check("new-restorer-exact-cap",rst.includes("MAX_OBJECT_BYTES = 10447616")&&rst.includes("MAX_METADATA_BYTES = 1048576")&&rst.includes("MAX_TOTAL_BYTES = 16777216"));
 const plan=P("current/EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json"),caseFile=P("received/CASE.json"),desc=P("received/VERIFIED_ORIGINALS.json"),provider=caseFile.providers[0],accept=P("authority/formal_acceptance"),dc=P("received/dependency_context"),ab=P("received/artifact_bindings"),id=P("received/run_identity");
 check("received-plan-ready",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.provider_count_before===118&&plan.provider_count_after===119&&plan.source_object_files_after===238);
 check("received-one-provider-ten-members",same(plan.module_order,[small])&&plan.groups.length===1&&plan.groups[0].selected_member_count===10&&Object.keys(desc.carrier.members).length===10);
 check("received-case-body-literal",F("received/CASE.json")===F("current/received-small-fourth-groups/run-52201256345/CASE.json"));
 check("received-case-pin",same(H(F("received/CASE.json")),plan.groups[0].case_pin));
 check("received-descriptor-origin",same(plan.groups[0].descriptor_origin,row.descriptor_origin)&&same(H(F("received/VERIFIED_ORIGINALS.json")),{bytes:row.descriptor_origin.bytes,sha256:row.descriptor_origin.sha256,git_blob:row.descriptor_origin.git_blob}));
 check("received-case-origin",same(plan.groups[0].case_origin,desc.case_origin)&&desc.case_origin.commit===desc.carrier.commit);
 check("received-carrier-and-receiver",same(plan.groups[0].carrier,desc.carrier)&&same(plan.groups[0].receiver_identity,desc.receiver)&&desc.carrier.commit==="59f1266b9445321899e1e5277f9ab9632c5b77c8"&&desc.receiver.run_id===52204575089);
 check("received-original-authority",same(plan.groups[0].original,caseFile.original)&&same(desc.original,caseFile.original)&&caseFile.original.run_id===52201256345&&caseFile.original.artifact_id===18012741391);
 check("received-original-partition",same(desc.original_partition,caseFile.original_partition)&&same(desc.original_partition.accepted,[small])&&desc.original_partition.failed.length===1&&desc.original_partition.unattempted.length===4);
 check("received-original-scope",same(caseFile.original_scope,P("authority/original_scope"))&&same(H(F("authority/original_scope")),caseFile.original_scope_pin));
 check("received-original-scope-six-targets",same(caseFile.original_scope.targets.map(t=>t.module),oldTargets.map(t=>t.module))&&caseFile.original_scope.old_module_count===118);
 check("received-two-full-types",provider.endpoints.length===2&&same(provider.full_type,accept.full_type)&&same(desc.full_public_types,{[small]:provider.full_type}));
 check("received-accepted-record",same(provider.accepted_record,accept.accepted_record)&&same(desc.accepted_records,[provider.accepted_record])&&same(P("received/accepted_record"),provider.accepted_record));
 check("received-provider-authority",desc.status==="VERIFIED"&&desc.received_original_requests===1&&desc.native_processes===0&&desc.accepted_proof_processes===0&&desc.ref_mutations===0&&same(desc.canonical_keys,{[small]:null}));
 check("received-exact-object",row.object.bytes===10447616&&row.object.sha256==="2035db4520cef13af4ad5301f907de6d6260dff47b794e8b8ce2abb61091181e"&&row.object.git_blob==="454dbda48ec51c000f0848759355682b136b418a");
 check("received-source-original-authority",provider.source_authority.commit==="350e701b0f14404b3275bed0c73ba41f12299bb6"&&same(H(F("received/source")),{bytes:provider.source_authority.bytes,sha256:provider.source_authority.sha256,git_blob:provider.source_authority.git_blob}));
 check("received-audit-original-authority",provider.audit_authority.commit==="91a31565a10614483cc172fed56048e60f19eb6e"&&same(H(F("received/audit")),{bytes:provider.audit_authority.bytes,sha256:provider.audit_authority.sha256,git_blob:provider.audit_authority.git_blob}));
 check("received118-context-count",dc.old_module_count===118&&dc.provider_union_count===118&&dc.source_object_files===236&&Object.keys(dc.dependencies).length===118&&caseFile.original_old_module_count===118);
 check("received118-context-pin",H(F("received/dependency_context")).sha256===caseFile.dependency_context_sha256&&desc.dependency_context_sha256===caseFile.dependency_context_sha256);
 for(const p of oldU.providers)check("received-original-context/"+p.module,same(dc.dependencies[p.module].source,{bytes:p.source.bytes,sha256:p.source.sha256})&&same(dc.dependencies[p.module].object,{bytes:p.object.bytes,sha256:p.object.sha256})&&same(caseFile.expected_old_objects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
 for(const dep of provider.imports)check("received-direct-import/"+dep,same(provider.direct_dependency_pins[dep].source,dc.dependencies[dep].source)&&same(provider.direct_dependency_pins[dep].object,dc.dependencies[dep].object));
 for(const kind of ["compile","replay","audit"]){const body=F("received/"+kind+"_receipt"),actual=JSON.parse(body),saved=provider.saved_stage_records.find(s=>s.kind===kind),pin=desc.carrier.members[small+"/"+kind+"_receipt"];
  check("received-original-stage/"+kind,same(actual,saved)&&actual.status==="PASS"&&actual.returncode===0&&!actual.warning_seen&&!actual.timed_out&&!actual.interrupted&&actual.failure===null);
  check("received-stage-serialization/"+kind,body===sfPythonJson(saved)&&same(H(body),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
 }
 check("received-run-identity",id.github_run_id==="52201256345"&&id.github_run_attempt==="1"&&id.source_commit===caseFile.original.head&&!id.full_cohort_acceptance_present&&!id.canonical_verifier_invoked&&!id.canonical_ledger_written);
 for(const [key,o]of Object.entries(desc.carrier.members)){if(key==="artifact_bindings")continue;check("received-artifact-member/"+key,same(ab.files[o.original_member],{bytes:o.bytes,sha256:o.sha256}));}
 check("received-member-aggregate",plan.measured_selected_and_descriptor_bytes===H(F("received/VERIFIED_ORIGINALS.json")).bytes+Object.values(desc.carrier.members).reduce((n,r)=>n+r.bytes,0)&&plan.measured_selected_and_descriptor_bytes===10953741&&plan.measured_selected_and_descriptor_bytes<16777216);
 check("received-fixed-caps",same(plan.limits,{max_object_bytes:10447616,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 const cache=P("current/GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=P("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"),leaves=Object.fromEntries(meta.actual_source_subtree.tree.map(e=>[e.path,e]));
 check("cache414-79-41",cache.entries.length===414&&Object.keys(cache.original_api_commits).length===79&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===41);
 for(let i=0;i<401;i++){const a={...oldCache.entries[i]},b={...cache.entries[i]};delete a.cache_path;delete b.cache_path;check("inherited-origin-address/"+i,same(a,b));}
 check("inherited75-origin-commits",Object.entries(oldCache.original_api_commits).every(([k,v])=>same(v,cache.original_api_commits[k])));
 for(const e of cache.entries){
  const rel=e.cache_path.slice(prefix.length+1),leaf=leaves[rel];let tree=cache.original_api_commits[e.original_commit].tree.sha,valid=e.original_root_tree===tree;
  const parts=e.original_path.split("/");valid=valid&&e.original_path_chain.length===parts.length;
  for(let i=0;i<parts.length;i++){const item=e.original_path_chain[i];valid=valid&&item.parent_tree_sha===tree&&item.path===parts[i];if(i+1<parts.length){valid=valid&&item.type==="tree"&&item.mode==="040000";tree=item.sha;}else valid=valid&&item.type==="blob"&&item.mode==="100644"&&item.sha===e.expected.git_blob_sha1&&item.size===e.expected.bytes;}
  check("authenticated-cache-leaf/"+e.original_commit+"/"+e.original_path,valid&&leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode==="100644"&&e.cache_path===prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);
 }
 check("cache-only13-new-addresses",cache.entries.slice(401).length===13&&cache.entries.slice(401).filter(e=>e.content_kind==="opaque_binary").length===1);
 check("no-new-opaque-body-read",cache.entries.slice(401).filter(e=>e.content_kind==="opaque_binary").every(e=>e.snapshot_author_payload_reads===0));
 check("53-old-plus4-input-pins",Object.keys(pins).length===57&&Object.keys(oldPins).length===53);
 for(const [p,pin]of Object.entries(pins)){const current=input.files["current/"+p],leaf=leaves[p];check("current-input-pin/"+p,(current===undefined?same(pin,oldPins[p]):same(H(current),pin))&&leaf&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes);}
 check("60-current-control-roles",Object.keys(contract.roles).length===60);
 for(const [role,r]of Object.entries(contract.roles)){const p=r.path.slice(prefix.length+1),leaf=leaves[p];check("actual-current-role/"+role,r.path.startsWith(prefix+"/")&&leaf&&leaf.sha===r.git_blob&&leaf.size===r.bytes&&leaf.mode==="100644");}
 check("77-control68-executable-files",controls.length===77&&execs.length===68&&controls.every(p=>leaves[p])&&execs.every(p=>leaves[p]));
 const delta=P("current/CONTROL_DELTA.json");
 check("17-current-reversible-pairs",delta.file_pairs.length===17);
 for(const p of delta.file_pairs){const before=F("baseline/"+p.path),after=F("current/"+p.path);check("delta-before-pin/"+p.path,same(H(before),p.before_pin));check("delta-after-pin/"+p.path,same(H(after),p.after_pin));check("delta-forward/"+p.path,p.format==="text"?applyLineFrames(before,p.frames)===after:same(applyJsonFrames(JSON.parse(before),p.frames),JSON.parse(after)));check("delta-inverse/"+p.path,p.format==="text"?applyLineFrames(after,p.frames,true)===before:same(applyJsonFrames(JSON.parse(after),p.frames,true),JSON.parse(before)));}
 const binding=P("bound/binding/ACTUAL_SOURCE_BINDING.json"),boundContract=P("bound/CONTROL_REVIEW_CONTRACT.json"),ready=P("bound/READINESS.json");
 check("actual-source-data-parent",meta.actual_source_commit.sha===manifest.source_commit&&meta.actual_source_commit.parents.length===1&&meta.actual_source_commit.parents[0].sha===meta.actual_data_commit.sha);
 check("actual-binding-source-parent",meta.actual_binding_commit.sha===manifest.binding_commit&&meta.actual_binding_commit.parents.length===1&&meta.actual_binding_commit.parents[0].sha===manifest.source_commit);
 check("actual-bound-source-identity",binding.source_commit===manifest.source_commit&&binding.source_tree===meta.actual_source_commit.tree.sha&&binding.source_subtree===meta.actual_source_subtree.sha&&boundContract.reviewed_commit===manifest.source_commit&&!boundContract.source_identity_binding_pending&&ready.source_core===manifest.source_commit&&ready.current_source_identity_bound);
 for(const f of binding.documentary_binding_frames){const x=P("current/"+f.path);for(const ch of f.changes){check("documentary-before/"+f.path+"/"+ch.field,x[ch.field]===ch.before);x[ch.field]=ch.after;}check("documentary-only-declared-fields/"+f.path,same(x,P("bound/"+f.path)));}
 check("bound-current-control-contract",boundContract.required_report_schema==="p196-next-five-union119-control-review-v1"&&boundContract.required_literals.base118_restoration_preserved===true&&boundContract.required_literals.received_small_fourth_ready===true);
 check("author-zero-operational-actions",meta.source_author_original_requests===0&&meta.source_author_opaque_body_reads===0&&meta.source_author_native_processes===0&&meta.source_author_accepted_proof_replays===0&&meta.source_author_ref_mutations===0);
 return {schema:"p196-native119-reproduced-author-checks-v1",checks_passed:checks.filter(c=>c.passed).length,checks_failed:checks.filter(c=>!c.passed).length,checks,qualification:"Source, metadata, complete type/API, original receipt and actual Git-leaf checks only. No Python/Lean/native execution, original request, archive/object body read, accepted-proof replay or ref mutation."};
}
module.exports={run};
