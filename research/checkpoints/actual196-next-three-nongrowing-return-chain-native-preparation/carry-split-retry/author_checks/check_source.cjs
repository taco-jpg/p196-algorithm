"use strict";
function checkCarryRetry(packet,H,U){
 const {manifest,texts,support}=packet,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pretty=v=>JSON.stringify(v,null,2)+"\n";
 const check=(name,pass,detail)=>{const r={name,pass:pass===true};if(!r.pass&&detail!==undefined)r.detail=detail;checks.push(r);};
 const groups=Object.fromEntries(Object.entries(manifest.groups).map(([name,g])=>[name,Object.fromEntries(Object.entries(g).map(([k,id])=>[k,texts[id]]))]));
 for(const r of manifest.references)check("whole reference "+r.id,typeof texts[r.id]==="string"&&eq(H(texts[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 check("reference count",manifest.references.length===manifest.complete_reference_count);
 check("reference byte total",manifest.references.reduce((n,r)=>n+r.bytes,0)===manifest.complete_reference_bytes);
 for(const [name,p]of Object.entries(manifest.support_files))check("whole support "+name,typeof support[name]==="string"&&eq(H(support[name]),p));
 const F=groups.core,B=groups.before,D=groups.binding,A=JSON.parse(groups.authority.bindings),delta=JSON.parse(F["CONTROL_DELTA.json"]),
  bound=JSON.parse(D["binding/ACTUAL_SOURCE_BINDING.json"]),contract=JSON.parse(D["CONTROL_REVIEW_CONTRACT.json"]),
  metadata=JSON.parse(D["binding/ACTUAL_GIT_METADATA.json"]),ready=JSON.parse(D["READINESS.json"]),
  parent=JSON.parse(support["ACTUAL_PARENT_GIT_METADATA.json"]),sc=JSON.parse(F["scope.json"]),types=JSON.parse(F["FULL_TYPE_INVENTORY.json"]);
 const actual=Object.fromEntries(metadata.core_recursive_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),
  oldActual=Object.fromEntries(parent.preparation_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 check("actual source core",bound.source_commit==="d228a14fbc07cd71a9f4c1fc372935c48759ceb6"&&metadata.core.sha===bound.source_commit&&metadata.core.tree.sha===bound.source_tree);
 check("actual sole DATA parent",metadata.core.parents.length===1&&metadata.core.parents[0].sha===bound.parent_data&&metadata.data.sha===bound.parent_data);
 check("actual inactive DATA parent",metadata.data.parents.length===1&&metadata.data.parents[0].sha===parent.commit.sha&&parent.commit.sha===bound.actual_inactive_parent);
 check("current source identity contract",contract.reviewed_commit===bound.source_commit&&contract.actual_installer_core===bound.source_commit&&contract.source_identity_binding_pending===false);
 check("current readiness source",ready.source_commit===bound.source_commit&&ready.source_identity_binding_pending===false&&ready.activation_allowed===false&&ready.current_control_reviews_complete===false);
 check("fixed3/14/9/124",sc.new_module_count===3&&sc.new_endpoint_count===14&&sc.new_native_stages===9&&sc.old_module_count===124);
 check("exact14 endpoint order",eq(sc.targets.map(t=>t.endpoints.length),[5,1,8])&&types.new_module_count===3&&types.new_endpoint_count===14);
 check("Task33 excluded",!sc.targets.some(t=>t.module.endsWith(".OneSixFourteenEightReturnObstruction"))&&bound.task33_excluded===true);
 for(const p of delta.pairs){
  check("before actual pin "+p.path,typeof B[p.path]==="string"&&eq(H(B[p.path]),p.before)&&oldActual[p.path]?.sha===p.before.git_blob&&oldActual[p.path]?.size===p.before.bytes);
  check("after actual pin "+p.path,typeof F[p.path]==="string"&&eq(H(F[p.path]),p.after)&&actual[p.path]?.sha===p.after.git_blob&&actual[p.path]?.size===p.after.bytes);
  if(p.kind==="json"){
   const a=JSON.parse(B[p.path]),b=JSON.parse(F[p.path]);
   check("full JSON forward "+p.path,pretty(U.restoreOrders(U.applyFrames(a,p.frames),p.key_order_frames))===F[p.path]);
   check("full JSON inverse "+p.path,pretty(U.restoreOrders(U.applyFrames(b,p.frames,true),p.key_order_frames,true))===B[p.path]);
  }else{
   const a=B[p.path],b=F[p.path],f=p.frame;
   check("full text forward "+p.path,a.slice(0,f.offset)+f.after+a.slice(a.length-f.common_suffix_chars)===b);
   check("full text inverse "+p.path,b.slice(0,f.offset)+f.before+b.slice(b.length-f.common_suffix_chars)===a);
  }
 }
 check("exact22 parent pairs",delta.pairs.length===22);
 const cache=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldCache=JSON.parse(B["GIT_ORIGIN_CACHE_MANIFEST.json"]),append=delta.cache_append,
  strip=m=>Object.fromEntries(Object.entries(m).filter(([k])=>!["entries","original_api_commits"].includes(k)));
 let fwd=JSON.parse(B["GIT_ORIGIN_CACHE_MANIFEST.json"]);fwd.entries.push(...append.appended_entries);Object.assign(fwd.original_api_commits,append.appended_origin_records);
 for(const [k,v]of Object.entries(U.applyFrames(strip(fwd),append.metadata_frames)))fwd[k]=v;
 check("whole496 manifest forward",pretty(fwd)===F["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 let inv=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]);inv.entries=inv.entries.slice(0,490);for(const k of Object.keys(append.appended_origin_records))delete inv.original_api_commits[k];
 for(const [k,v]of Object.entries(U.applyFrames(strip(inv),append.metadata_frames,true)))inv[k]=v;
 check("whole490 manifest inverse",pretty(inv)===B["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 check("old490 mappings literal",eq(cache.entries.slice(0,490),oldCache.entries));
 check("old109 origin records literal",Object.keys(oldCache.original_api_commits).length===109&&Object.entries(oldCache.original_api_commits).every(([k,v])=>eq(v,cache.original_api_commits[k])));
 check("exact six ordinary additions",append.appended_entries.length===6&&append.appended_entries.every(e=>e.content_kind==="utf8")&&Object.keys(append.appended_origin_records).length===2);
 check("exact496/111/46 cache",cache.entries.length===496&&Object.keys(cache.original_api_commits).length===111&&cache.entries.filter(e=>e.content_kind!=="utf8").length===46);
 const cacheBy=Object.fromEntries(metadata.data_cache_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),P=bound.prefix;
 for(const [i,e]of cache.entries.entries()){const leaf=cacheBy[e.cache_path.slice((P+"/origin-cache/").length)];check("actual cache leaf "+i,leaf?.sha===e.expected.git_blob_sha1&&leaf?.size===e.expected.bytes&&leaf?.mode===e.expected.mode);}
 const oldCtrl=B["prepare_next_history_gate.py"],ctrl=F["prepare_next_history_gate.py"],program=JSON.parse(F["carry-split-retry/PROGRAM_DELTA.json"]);
 for(const [which,path]of [["controller","prepare_next_history_gate.py"],["reader","git_origin_cache.py"]]){
  let f=B[path],r=F[path];for(const frame of program.programs[which]){check(which+" frame count "+frame.id,f.split(frame.before).length-1===frame.count);f=f.split(frame.before).join(frame.after);}
  for(const frame of [...program.programs[which]].reverse())r=r.split(frame.after).join(frame.before);
  check(which+" complete forward",f===F[path]);check(which+" complete inverse",r===B[path]);
 }
 const oldBlocks=U.receiverBlocks(oldCtrl),newBlocks=U.receiverBlocks(ctrl),oldMethods=U.methods(oldCtrl),newMethods=U.methods(ctrl);
 check("28 controller body inventory",Object.keys(oldBlocks).length===28&&Object.keys(newBlocks).length===28);
 for(const k of Object.keys(oldBlocks))check("literal controller body "+k,oldBlocks[k]===newBlocks[k]);
 check("7 native method inventory",Object.keys(oldMethods).length===7&&Object.keys(newMethods).length===7);
 for(const k of Object.keys(oldMethods))check("literal native method "+k,oldMethods[k]===newMethods[k]);
 check("strict5290 stage pin",H(newMethods.stage).bytes===5290&&H(newMethods.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 const pins=U.pyJSON(U.pyAssignment(ctrl,"INPUT_PINS").raw),oldPins=U.pyJSON(U.pyAssignment(oldCtrl,"INPUT_PINS").raw),
  changed=Object.keys(pins).filter(k=>!eq(pins[k],oldPins[k]));
 check("exact69 pins",Object.keys(pins).length===69&&Object.keys(oldPins).length===69);
 check("exact4 changed pins",eq(changed,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 for(const [name,p]of Object.entries(pins))check("actual current input "+name,eq(H(F[name]),p)&&actual[name]?.sha===p.git_blob&&actual[name]?.size===p.bytes);
 for(const [role,o]of Object.entries(contract.roles)){const path=o.path.slice(P.length+1);check("actual72 role "+role,eq(H(F[path]),{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob})&&actual[path]?.sha===o.git_blob&&actual[path]?.size===o.bytes&&bound.roles[role].commit===bound.source_commit);}
 check("72 role count",Object.keys(contract.roles).length===72);
 const targetHash=H(U.canonical(sc.targets)).sha256;
 check("all target descriptor couplings",JSON.parse(U.pyAssignment(ctrl,"TARGET_DESCRIPTOR_SHA").raw)===targetHash&&contract.target_descriptor_sha256===targetHash&&bound.current_target_descriptor_sha256===targetHash);
 const cb=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]),allow=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 check("literal binding schema/status",cb.schema==="p196-git-origin-cache-binding-v1"&&cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 check("reader cardinality matches actual metadata",F["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 496, 111, 46")&&cb.address_count===496&&cb.original_api_commit_count===111&&cb.opaque_member_count===46);
 check("actual cache commit/tree identity",cb.snapshot_commit===metadata.data.sha&&cb.snapshot_tree===metadata.data.tree.sha&&cb.snapshot_cache_tree===metadata.data_cache_tree.sha&&cb.snapshot_commit===bound.cache.snapshot);
 check("actual cache manifest identity",eq({bytes:cb.manifest_origin.bytes,sha256:cb.manifest_origin.sha256,git_blob:cb.manifest_origin.git_blob},H(F["GIT_ORIGIN_CACHE_MANIFEST.json"])));
 check("unchanged adapter schema triple",allow.schema==="p196-next-three-source-review-schema-allowlist-v1"&&ctrl.includes(allow.schema)&&F["source_review_contract.py"].includes(allow.schema));
 const norm=JSON.parse(F["carry-split-retry/ACTUAL_PARENT_NORMALIZATION.json"]),nframes=norm.frames;
 check("exact five frozen-field normalization",eq(nframes.map(f=>f.path.join(".")),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 check("actual frozen parent scope pin",eq(H(B["scope.json"]),norm.actual_scope_pin));
 const prepared=U.applyFrames(JSON.parse(B["scope.json"]),nframes);
 check("exact normalization prepared pin",eq(H(pretty(prepared)),norm.prepared_baseline_scope_pin));
 const sourceKeys=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
 for(let i=0;i<3;i++){
  const t=sc.targets[i],a=A.modules[i],source=F[t.source_path.slice(P.length+1)],audit=F[t.audit_path.slice(P.length+1)],review=JSON.parse(F[t.original_source_review.local_file]),api=U.extractNative119(source,audit,t.module),beforeAPI=U.extractNative119(B[t.source_path.slice(P.length+1)],audit,t.module);
  check("current repaired authority "+i,t.source_origin_commit===A.source_commit&&A.source_commit==="a4f09476a9f76f606b7750b5ff665245da360efa"&&t.source_origin_path===a.source.path&&eq(H(source),{bytes:a.source.bytes,sha256:a.source.sha256,git_blob:a.source.git_blob}));
  check("current genuine authority "+i,t.original_source_review.commit==="2f06833592152daba555b64aef546c2b7177cf0f"&&t.source_review_final==="54a04a471ec82fda2c18b860c601d1c7900bb677"&&eq(H(F[t.original_source_review.local_file]),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  check("original audit authority "+i,t.audit_origin_commit===a.audit.commit&&t.audit_origin_path===a.audit.path&&eq(H(audit),{bytes:a.audit.bytes,sha256:a.audit.sha256,git_blob:a.audit.git_blob}));
  check("source snapshot allowlist "+i,allow.reviewed_snapshot_commit_per_module[t.module]===A.source_commit&&t.review_snapshot_commit===A.source_commit&&eq(t.review_snapshot_files,{}));
  check("standard strict current review "+i,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===A.source_commit&&review.source_origin===A.source_commit&&review.audit_origin===a.audit.commit&&review.checks_failed===0);
  check("numeric full endpoint count "+i,review.explicit_imported_types===t.endpoints.length&&typeof review.explicit_imported_types==="number");
  for(const key of sourceKeys)check("all current exact "+key+" "+i,eq(api[key],beforeAPI[key])&&eq(api[key],a[key])&&eq(api[key],review[key])&&eq(api[key],types.modules[i][key]));
  const frame=program.source_frames[i],old=B[frame.local_file];
  check("one exact87-byte measured source frame "+i,old.slice(0,frame.offset)+frame.after+old.slice(old.length-frame.common_suffix_chars)===source&&H(source).bytes-H(old).bytes===87);
  for(const endpoint of t.endpoints)check("current imported caller "+endpoint,api.calls[endpoint].endpoint===endpoint&&eq(api.calls[endpoint].args,api.argument_order[endpoint]));
 }
 check("unchanged all14 full types",eq(H(F["FULL_TYPE_INVENTORY.json"]),oldPins["FULL_TYPE_INVENTORY.json"]));
 check("unchanged complete project graph",eq(H(F["PROJECT_CLOSURE.json"]),oldPins["PROJECT_CLOSURE.json"]));
 check("unchanged complete124 union",eq(H(F["PROVIDER_UNION124.json"]),oldPins["PROVIDER_UNION124.json"]));
 const historical=bound.retained_scope_provenance;
 for(const [k,v]of Object.entries(historical.historical_fields))check("qualified retained scope provenance "+k,eq(sc[k],v));
 check("operative current scope provenance separated",historical.current_source===bound.source_commit&&historical.current_authority.actual_cache_snapshot===cb.snapshot_commit);
 check("current per-module review origins in contract",eq(contract.current_source_genuine_reports,sc.targets.map(t=>t.original_source_review)));
 check("current per-module review finals in contract",eq(contract.current_source_genuine_finals,sc.targets.map(t=>t.source_review_final)));
 check("no current acceptance or activation",bound.activation_ready===false&&bound.current_controls===null&&ready.activation_allowed===false&&Object.values(bound.operations).every(v=>v===0));
 return {schema:"p196-next-three-carry-retry-author-checks-v1",source_only:true,old_mathematical_suites_replayed:false,old_native_control_suites_replayed:false,old_412_parser_suite_replayed:false,original_calls:0,checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks};
}
module.exports={checkCarryRetry};
