"use strict";
module.exports=function(I,H){
const checks=[],C=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
const canon=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(y=>[y,x[y]])):x);
const eq=(a,b)=>canon(a)===canon(b),pin=(x,p)=>["bytes","sha256","git_blob"].every(k=>x[k]===p[k]);
const T=k=>{if(!I.refs[k])throw Error("Missing ref "+k);return I.refs[k].content;},J=k=>JSON.parse(T(k));
for(const [k,r] of Object.entries(I.refs))C("whole immutable input:"+k,pin(H(r.content),r.pin)&&r.sha===r.pin.git_blob);
const contract=J("current:CONTROL_REVIEW_CONTRACT.json"),binding=J("current:binding/ACTUAL_SOURCE_BINDING.json"),manifest=J("current:CORE_MANIFEST.json"),oldReview=J("baseline:root-control"),scope=J("current:scope.json");
C("actual source core and parent",I.git.core.sha==="fb3da5520d9d97bf9b6c118e121e19a103a9b8e8"&&I.git.core.tree.sha==="688582cc4b59c4679e57de4e78ad835d00bc4342"&&eq(I.git.core.parents.map(x=>x.sha),["10bf0d8a0dd1b85472801b4a7e12f6fcf8b9ffc7"]));
C("actual additive binding",I.git.binding.sha==="0c14a6225fc20341a32af64c152111c1b0acbbbb"&&eq(I.git.binding.parents.map(x=>x.sha),[I.git.core.sha])&&contract.reviewed_commit===I.git.core.sha&&contract.source_identity_binding_pending===false);
C("current source binding agrees",binding.source_commit===I.git.core.sha&&binding.source_tree===I.git.core.tree.sha&&eq(binding.source_roles,contract.roles)&&eq(manifest.roles,contract.roles));
let inherited=0;
for(const [role,p] of Object.entries(contract.roles)){
const proof=I.git.roles[role];C("actual source role:"+role,proof.chain[0].tree===I.git.core.tree.sha&&proof.chain.map(x=>x.path).join("/")===p.path&&proof.leaf.sha===p.git_blob&&proof.leaf.size===p.bytes&&proof.leaf.mode==="100644"&&proof.leaf.type==="blob");
C("complete linked tree chain:"+role,proof.chain.every((x,i)=>i===0||proof.chain[i-1].leaf.sha===x.tree));
if(oldReview[role]&&pin(oldReview[role],p))inherited++;
}
C("79 inherited current roles",inherited===79&&Object.keys(contract.roles).length===93);
const code=T("current:prepare_next_history_gate.py"),program=J("current:PROGRAM_DELTA.json");
function applyText(text,frames,reverse,label){for(const f of reverse?[...frames].reverse():frames){const from=reverse?f.after:f.before,to=reverse?f.before:f.after;C(label+":"+String(f.id||from)+":"+String(reverse),text.split(from).length-1===f.count);text=text.split(from).join(to);}return text;}
let programFrames=0;
for(const pair of program.complete_text_pairs){const before=T("baseline:"+pair.baseline_path),after=T("current:"+pair.path);C("program before pin:"+pair.path,pin(H(before),pair.before_pin));C("program after pin:"+pair.path,pin(H(after),pair.after_pin));C("complete forward program:"+pair.path,applyText(before,pair.frames,false,pair.path)===after);C("complete inverse program:"+pair.path,applyText(after,pair.frames,true,pair.path)===before);programFrames+=pair.frames.length;}
C("97 bounded program frames",programFrames===97);
function blocks(text,pattern){const matches=[...text.matchAll(pattern)];return Object.fromEntries(matches.map((m,i)=>[m[0],text.slice(m.index,i+1<matches.length?matches[i+1].index:text.length)]));}
const prior=T("baseline:prepare_next_history_gate.py"),curTop=blocks(code,/^(?:def [A-Za-z_]\w*\(|class [A-Za-z_]\w*:)/gm),oldTop=blocks(prior,/^(?:def [A-Za-z_]\w*\(|class [A-Za-z_]\w*:)/gm);
const curMethods=blocks(curTop["class NativeGate:"].slice(0,-1),/^    def [A-Za-z_]\w*\(/gm),oldMethods=blocks(oldTop["class NativeGate:"].slice(0,-1),/^    def [A-Za-z_]\w*\(/gm),fb=J("current:FUNCTION_BINDINGS.json");
for(const r of fb.controller_blocks){C("whole current top-level body:"+r.name,pin(H(curTop[r.name]),r.after));C("whole prior top-level body:"+r.name,pin(H(oldTop[r.name]),r.before));C("literal body declaration:"+r.name,(curTop[r.name]===oldTop[r.name])===r.literal);}
for(const r of fb.native_methods){C("whole current native method:"+r.name,pin(H(curMethods[r.name]),r.after));C("whole prior native method:"+r.name,pin(H(oldMethods[r.name]),r.before));C("literal native declaration:"+r.name,(curMethods[r.name]===oldMethods[r.name])===r.literal);}
C("23/28 and5/7 literal bodies",fb.controller_blocks.length===28&&fb.controller_blocks.filter(x=>x.literal).length===23&&fb.native_methods.length===7&&fb.native_methods.filter(x=>x.literal).length===5);
C("exact strict stage",pin(H(curMethods["    def stage("]),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
function patch(root,f,reverse,label){let p=root;for(const k of f.path.slice(0,-1))p=p[k];const k=f.path[f.path.length-1];if(f.op==="append"){C(label+":"+f.path.join("/")+":"+reverse,Array.isArray(p[k])&&p[k].length===(reverse?f.after_length:f.before_length)&&f.after_length===f.before_length+f.items.length&&(!reverse||eq(p[k].slice(f.before_length),f.items)));if(reverse)p[k].length=f.before_length;else p[k].push(...JSON.parse(JSON.stringify(f.items)));return;}const normalized=f.op==="delete"?"remove":f.op,op=reverse?(normalized==="add"?"remove":normalized==="remove"?"add":"replace"):normalized,expect=reverse?f.after:f.before,value=reverse?f.before:f.after,has=Object.prototype.hasOwnProperty.call(p,k);C(label+":"+f.path.join("/")+":"+reverse,op==="add"?!has:has&&eq(p[k],expect));if(op==="remove"){if(Array.isArray(p))p.splice(Number(k),1);else delete p[k];}else p[k]=JSON.parse(JSON.stringify(value));}
const md=J("current:METADATA_DELTA.json");let semanticFrames=0;
for(const pair of md.pairs){const btext=T("baseline:"+pair.baseline_path),akey=pair.name==="CONTROL_REVIEW_CONTRACT.json"?"core:"+pair.name:"current:"+pair.name,atext=T(akey),before=JSON.parse(btext),after=JSON.parse(atext);C("metadata before pin:"+pair.name,pin(H(btext),pair.before_pin));C("metadata after pin:"+pair.name,pin(H(atext),pair.after_pin));for(const f of pair.frames)patch(before,f,false,"metadata forward "+pair.name);C("whole metadata forward:"+pair.name,eq(before,after));for(const f of [...pair.frames].reverse())patch(after,f,true,"metadata inverse "+pair.name);C("whole metadata inverse:"+pair.name,eq(after,JSON.parse(btext)));semanticFrames+=pair.frames.length;}
C("nine complete metadata pairs/374frames",md.pairs.length===9&&semanticFrames===374);
const cc=J("core:CONTROL_REVIEW_CONTRACT.json"),changed=[...new Set([...Object.keys(cc),...Object.keys(contract)])].filter(k=>!eq(cc[k],contract[k])).sort();
C("only five actual source binding fields",eq(changed,["actual_preparation_tree","actual_source_tree","reviewed_commit","source_identity_binding_pending","status"].sort()));
const cache=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json");C("baseline complete cache pin",pin(H(T("baseline:GIT_ORIGIN_CACHE_MANIFEST.json")),md.cache.before_pin));
for(const f of md.cache.header_frames)patch(cache,f,false,"cache header");
for(const f of md.cache.original_commit_frames)patch(cache.original_api_commits,f,false,"cache original commit");
cache.entries=cache.entries.map(e=>({...e,cache_path:e.cache_path.replace(md.cache.cache_path_replacement.before,md.cache.cache_path_replacement.after)})).concat(md.cache.added_entries);
const reconstructed=JSON.stringify(cache,null,2)+"\n";
C("complete reconstructed current cache matches actual Git leaf",pin(H(reconstructed),md.cache.after_pin)&&contract.roles.origin_cache_manifest.git_blob===md.cache.after_pin.git_blob);
C("641+42 cache/168 original commits/60 opaque",cache.entries.length===683&&Object.keys(cache.original_api_commits).length===168&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===60&&md.cache.added_entries.length===42);
const union=J("current:PROVIDER_UNION138.json"),old=J("baseline:PROVIDER_UNION133.json"),admitted=J("admission:ADMITTED_PROVIDERS.json");
C("literal133 provider rows and order",eq(union.providers.slice(0,133),old.providers)&&eq(union.order.slice(0,133),old.order));
C("exact138 current counts",union.provider_count===138&&union.ready_provider_count===138&&union.source_object_files===276&&union.providers.length===138&&new Set(union.order).size===138&&eq(union.order,union.providers.map(r=>r.module)));
C("exact admitted five order",eq(union.order.slice(133),admitted.providers.map(r=>r.module)));
for(const a of admitted.providers){const u=union.providers.find(x=>x.module===a.module);C("admitted provider authority:"+a.module,eq(u.imports,a.imports)&&u.acceptance_kind===a.acceptance_kind&&u.accepted_key===null);for(const role of ["source","object"])C("admitted source/object:"+a.module+":"+role,u[role].bytes===a[role].bytes&&u[role].sha256===a[role].sha256&&u[role].git_blob===a[role+"_origin"].git_blob&&(role==="source"?u[role].received_commit:u[role].commit)===a[role+"_origin"].commit&&(role==="source"?u[role].received_path:u[role].path)===a[role+"_origin"].path);}
const project=J("current:PROJECT_CLOSURE.json"),fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"],projected=union.providers.map(r=>Object.fromEntries(fields.map(k=>[k,r[k]])));
C("complete seven-field old-provider projection",eq(project.old_modules,projected));
const all=[...union.providers,...project.new_modules],edges=Object.fromEntries(all.map(r=>[r.module,r.imports.filter(d=>!project.standard_modules.includes(d))]));
C("exact140nodes/274edges",project.project_order.length===140&&new Set(project.project_order).size===140&&eq(project.project_order,all.map(x=>x.module))&&eq(project.project_edges,edges)&&Object.values(edges).reduce((n,a)=>n+a.length,0)===274);
const index=Object.fromEntries(project.project_order.map((m,i)=>[m,i]));C("complete topological order",Object.entries(edges).every(([m,deps])=>deps.every(d=>index[d]<index[m])));
C("fixed2/3/6 scope",scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.new_native_stages===6&&scope.old_module_count===138&&scope.provider_union_count===138&&scope.targets.length===2&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===3);
C("prepared five activation fields",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
const ascii=canon(scope.targets).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));C("exact target descriptor",H(ascii).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="c0b57629ea3502834ee949ded07cc12ca73181284c6676d372060f0a027c2427");
const inventory=J("current:FULL_TYPE_INVENTORY.json"),allow=J("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),rawSizes=[];
for(const target of scope.targets){const name=target.module.split(".").pop(),api=J("current:source-api/"+name+"/API_BINDINGS.json"),review=J("current:source-reviews/"+name+"/COMBINED_REVIEW.json"),inv=inventory.modules.find(x=>x.module===target.module);
for(const k of ["module","endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("complete selected API:"+name+":"+k,eq(api[k],inv[k])&&eq(review[k],inv[k]));
C("current genuine source and audit origins:"+name,review.source_origin===target.source_origin_commit&&review.audit_origin===target.audit_origin_commit&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0);
C("current genuine immutable pin:"+name,pin(H(T("current:source-reviews/"+name+"/COMBINED_REVIEW.json")),target.original_source_review));
for(const role of ["source","audit"]){const key="current:"+target[role+"_path"].slice(I.prefix.length+1);C("current selected "+role+":"+name,pin(H(T(key)),{bytes:target[role+"_bytes"],sha256:target[role+"_sha256"],git_blob:target[role+"_git_blob"]}));}
for(const endpoint of target.endpoints){rawSizes.push(H(inv.raw_public_types[endpoint]).bytes);C("nine ordered caller arguments:"+endpoint,inv.argument_order[endpoint].length===9&&inv.explicit_argument_counts[endpoint]===9&&inv.raw_public_types[endpoint]===inv.raw_expanded_types[endpoint]);}
C("strict selected schema:"+name,allow.per_module[target.module]===review.schema);
}
C("three complete raw type sizes",eq(rawSizes,[1168,3326,3338]));
const plan=J("current:EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json"),case0=J("current:received-return-frontier-five-groups/run-52400079200/CASE.json");
C("five received-only restoration boundary",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.provider_count_before===133&&plan.provider_count_after===138&&plan.source_object_files_added===10&&plan.groups.length===1&&plan.groups[0].selected_member_count===38&&case0.providers.length===5&&plan.groups[0].descriptor_origin.commit==="c6e06ba7e42701e2573d83b6455e666ff6644b4e");
C("zero old/native preparation operations",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0);
C("strict flags and limits literal",code.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&code.includes('CAP=8*1024**3')&&code.includes('BUDGET=1200')&&code.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
C("current runtime has no proof promotion",scope.targets.every(t=>t.native_status==="SOURCE_REVIEWED_NATIVE_PENDING")&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);
return{schema:"p196-root95-next-two-current-control-checks-v1",checks_passed:checks.length,checks_failed:0,checks,source_commit:I.git.core.sha,current_roles:93,inherited_literal_roles:inherited,program_frames:programFrames,semantic_frames:semanticFrames,cache_counts:{addresses:683,original_commits:168,opaque:60},scope:{modules:2,endpoints:3,stages:6,providers:138},full_raw_type_bytes:rawSizes,source_review_only:true,native_executed:false,original196_status:"UNDECIDED"};
};
