function checkRuntime(I,H){
 const checks=[],sort=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(sort):Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)), ck=(name,passed)=>{checks.push({name,passed:!!passed});if(!passed)throw Error(name)};
 const blocks=(s,indent="")=>{const re=new RegExp("^"+indent+"(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\\b","gm"),ms=[...s.matchAll(re)],out={};for(let i=0;i<ms.length;i++)out[ms[i][1]]=s.slice(ms[i].index,ms[i+1]?.index??s.length);return out};
 const pyjson=(s,key)=>{let p=s.indexOf(key+"=");if(p<0)throw Error(key);p+=key.length+1;const opening=s[p],closing=opening==="["?"]":"}";let depth=0,inString=false,escape=false;for(let n=p;n<s.length;n++){const c=s[n];if(inString){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')inString=false;continue}if(c==='"'){inString=true;continue}if(c===opening)depth++;if(c===closing&&!--depth)return JSON.parse(s.slice(p,n+1));}throw Error(key+" unclosed")};
 const replace=(s,f,inverse)=>{const a=inverse?f.after:f.before,b=inverse?f.before:f.after;ck((inverse?"inverse ":"forward ")+f.id+" occurrences",s.split(a).length-1===f.count);return s.split(a).join(b)};
 for(const key of ["controller","reader","workflow","source_review_contract"]){const d=I.delta[key];ck(key+" exact before pins",eq(H(I.baseline[key]),d.before));ck(key+" exact after pins",eq(H(I.current[key]),d.after));let s=I.baseline[key];for(const f of d.frames)s=replace(s,f,false);ck(key+" full forward",s===I.current[key]);for(const f of [...d.frames].reverse())s=replace(s,f,true);ck(key+" full inverse",s===I.baseline[key])}
 const old=blocks(I.baseline.controller),now=blocks(I.current.controller),changed=Object.keys(now).filter(k=>now[k]!==old[k]);
 ck("five changed whole blocks",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 ck("28 whole top-level blocks",Object.keys(old).length===28&&eq(Object.keys(old),Object.keys(now)));
 for(const k of Object.keys(old).filter(k=>!changed.includes(k)))ck("literal top-level "+k,old[k]===now[k]);
 const om=blocks(old.NativeGate,"    "),nm=blocks(now.NativeGate,"    ");for(const k of ["sources","objects","require_integrity","direct_dependencies","stage"])ck("literal native method "+k,om[k]===nm[k]);
 ck("complete strict stage pin",eq(H(nm.stage),I.function_bindings.native_stage.after)&&H(nm.stage).bytes===5290);
 for(const name of ["FLAGS"])ck("literal resource "+name,eq(pyjson(I.baseline.controller,name),pyjson(I.current.controller,name)));
 ck("literal workflow permissions",I.baseline.workflow.match(/permissions:[\s\S]*?\n(?=\S)/)[0]===I.current.workflow.match(/permissions:[\s\S]*?\n(?=\S)/)[0]);
 ck("literal workflow time budget",I.baseline.workflow.match(/timeout-minutes: [^\n]+/g).join("\n")===I.current.workflow.match(/timeout-minutes: [^\n]+/g).join("\n"));
 const s=I.scope,c=I.contract;
 ck("fixed scope counts",s.new_module_count===7&&s.new_endpoint_count===11&&s.new_native_stages===21&&s.old_module_count===117&&s.provider_union_count===117);
 ck("inactive five freeze fields",s.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 ck("fixed freeze field set",eq([...c.freeze_fields].sort(),["status","source_commit","activation_base","root_control_review","independent_control_review"].sort()));
 ck("unbound current control",c.reviewed_commit===null&&c.source_identity_binding_pending===true&&c.current_approval===null);
 ck("contract exact counts",c.new_module_count===7&&c.new_endpoint_count===11&&c.new_native_stages===21&&c.old_module_count===117);
 ck("exact seven modules",eq(pyjson(I.current.controller,"EXPECTED_MODULES"),s.targets.map(t=>t.module)));
 ck("exact eleven endpoints",eq(pyjson(I.current.controller,"EXPECTED_ENDPOINTS"),s.targets.flatMap(t=>t.endpoints)));
 ck("target canonical hash",H(JSON.stringify(sort(s.targets))).sha256===c.target_descriptor_sha256&&I.current.controller.includes('TARGET_DESCRIPTOR_SHA="'+c.target_descriptor_sha256+'"'));
 ck("117 ordered providers",I.union.providers.length===117&&I.union.source_object_files===234&&eq(I.union.order,pyjson(I.current.controller,"EXPECTED_OLD_MODULES")));
 ck("literal114 ordered prefix",eq(I.union.providers.slice(0,114),I.base_union.providers)&&eq(I.union.order.slice(0,114),pyjson(I.current.controller,"EXPECTED_UNION114_MODULES")));
 ck("selected three ordered extras",eq(I.union.order.slice(114),pyjson(I.current.controller,"EXPECTED_NATIVE8_THREE_MODULES")));
 const pins=pyjson(I.current.controller,"INPUT_PINS");ck("49 pinned input files",Object.keys(pins).length===49);
 for(const [p,h]of Object.entries(pins))ck("whole input pin "+p,eq(h,I.file_pins[p]));
 ck("52 role paths",Object.keys(c.roles).length===52&&eq(Object.keys(c.roles),Object.keys(I.roles)));
 for(const [role,p]of Object.entries(I.roles)){const r=c.roles[role];ck("current role "+role,r.path===I.prefix+"/"+p&&eq({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},I.file_pins[p]))}
 for(const key of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const list=pyjson(I.current.controller,key);ck(key+" distinct",list.length===new Set(list).size);for(const p of list)ck("present "+key+" "+p,I.existing_files.includes(p))}
 ck("current cache counts",I.cache.entries.length===384&&Object.keys(I.cache.original_api_commits).length===67&&I.cache.entries.filter(e=>e.content_kind==="opaque_binary").length===39);
 ck("reader exact counts",I.current.reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 384, 67, 39"));
 ck("derived manifest prefix guard",I.current.reader.includes('str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")'));
 ck("actual DATA binding",I.binding.snapshot_commit===I.data_metadata.sha&&I.binding.snapshot_tree===I.data_metadata.tree.sha&&I.binding.address_count===384&&I.binding.original_api_commit_count===67&&I.binding.opaque_member_count===39);
 ck("manifest whole pins",eq({bytes:I.binding.manifest_origin.bytes,sha256:I.binding.manifest_origin.sha256,git_blob:I.binding.manifest_origin.git_blob},H(I.cache_text)));
 ck("coupled cache prefix",I.binding.cache_prefix===I.prefix+"/origin-cache"&&I.binding.manifest_origin.path===I.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&I.cache.entries.every(e=>e.cache_path.startsWith(I.binding.cache_prefix+"/")));

 for(const name of ["CAP","BUDGET","ALLOWED","CLOSURE_SHA","PROVIDER_SHA","VERIFIER_SHA"]){const re=new RegExp("^"+name+"=.*$","m");ck("literal bound "+name,I.current.controller.match(re)[0]===I.baseline.controller.match(re)[0])}
 ck("new merge exact interface",now.prepare.includes("native8_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration114)")&&now.prepare.includes('native8_result["source_object_files"]==6')&&now.prepare.includes('len(old)==117 and len(old)*2==234'));
 ck("114 map retained",now.prepare.includes('old114_snapshot=canonical_json(old)')&&now.prepare.includes('canonical_json({m:old[m] for m in EXPECTED_UNION114_MODULES})==old114_snapshot'));
 ck("native verifies actual result",now.NativeGate.includes('native8_result["status"]=="VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"')&&now.NativeGate.includes('self.bound["source_object_files"]==234')&&now.NativeGate.includes('len(self.receipts)==21 and len(self.accepted)==7'));
 ck("same stored receipt stage producer",nm.stage.includes('R95_HEAD117_STAGE')&&nm.stage.indexOf('record(')<nm.stage.indexOf('R95_HEAD117_STAGE'));
 ck("source aliases remain strict",I.current.source_review_contract.includes('aliases = ("source_origin_commit", "source_snapshot", "source_origin")')&&I.current.source_review_contract.includes('reviewed.get("reviewed_commit") == expected_snapshot'));
 ck("separate whole snapshot reads",now.preflight.includes('target["review_snapshot_commit"]==target["source_author_final"]')&&now.preflight.includes('cache.read(origin,target[role+"_bytes"])==(ROOT/target[role+"_path"]).read_bytes()'));
 const snapTargets=s.targets.filter(t=>t.review_snapshot_commit!==null&&t.review_snapshot_commit!==t.source_origin_commit);ck("two distinct snapshots four whole files",snapTargets.length===2&&snapTargets.reduce((n,t)=>n+Object.keys(t.review_snapshot_files).length,0)===4);
 for(const t of snapTargets)for(const role of ["source","audit"]){const o=t.review_snapshot_files[role],e=I.cache.entries.find(e=>e.original_commit===o.commit&&e.original_path===o.path);ck("exact snapshot "+t.module+" "+role,!!e&&o.commit===t.source_author_final&&e.expected.bytes===t[role+"_bytes"]&&e.expected.sha256===t[role+"_sha256"]&&e.expected.git_blob_sha1===t[role+"_git_blob"])}
 ck("no accepted providers selected for new build",s.targets.every(t=>!I.union.order.includes(t.module)));
 for(const [role,p] of Object.entries(I.roles)){const e=I.current_leaf_bindings[p],h=I.file_pins[p];ck("actual source tree leaf "+role,e&&e.path===p&&e.mode==="100644"&&e.type==="blob"&&e.sha===h.git_blob&&e.size===h.bytes)}
 ck("all preparation acquisition counters zero",I.binding.original_endpoint_requests===0&&I.binding.opaque_payloads_read_during_preparation===0&&I.binding.original_log_body_reads===0);
 return {schema:"p196-next7-runtime-author-checks-v1",passed:checks.length,failed:0,checks,new_module_count:7,new_endpoint_count:11,new_native_stages:21,old_module_count:117,role_count:52,cross_file_frames:19,native_processes:0,original_requests:0,opaque_payload_reads:0,ref_mutations:0};
}
