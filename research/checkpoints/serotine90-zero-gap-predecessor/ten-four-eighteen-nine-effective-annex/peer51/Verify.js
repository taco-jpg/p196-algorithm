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



function independentAnnexReview(input){
 const checks=[];const check=(name,pass,detail=null)=>{if(!pass)throw Error("FAIL "+name);checks.push({name,status:"PASS",detail});};
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),count=(s,t)=>s.split(t).length-1;
 const ix=input.index,inv=input.inverse,author=input.author_input,original=JSON.parse(author.frozen_nine.text);
 const docs=Object.fromEntries(inv.files.map(f=>[f.key,f.target.content])),parse=k=>JSON.parse(docs[k]),prior=k=>JSON.parse(inv.files.find(f=>f.key===k).baseline.content);
 const sources=parse("sources"),audits=parse("audits"),types=parse("types"),api=parse("api"),closure=parse("closure"),dep=parse("dependencySources"),runtime=parse("runtimeInputs"),status=parse("dependencyStatus"),inventory=parse("inventory");
 check("exact frozen six and nine identities",gitBlob(author.frozen_six.text)==="97dbbaf44f15cea83573823b72a61c05b926714e"&&gitBlob(author.frozen_nine.text)==="20d4e1f58b8c74b5feab5a76947c2d11c93065ab");
 check("ten complete document derivations",inv.files.length===10&&new Set(inv.files.map(f=>f.key)).size===10);
 const originalPaths={},state={};
 for(const f of inv.files){
  check("selected document identity "+f.key,gitBlob(f.target.content)===f.target.git_blob&&utf8(f.target.content).length===f.target.utf8_bytes&&ix.records[f.key].git_blob===f.target.git_blob);
  if(f.baseline){if(gitBlob(f.baseline.content)!==f.baseline.git_blob||f.baseline.git_blob!==original.records[f.key].git_blob)throw Error("baseline identity "+f.key);originalPaths[f.baseline.path]=f.baseline.content;state[f.baseline.path]=f.baseline.content;}
 }
 for(const f of inv.files){if(f.destination_before!==null||Object.hasOwn(state,f.target.path)||!f.target.path.startsWith(ix.packet+"/"))throw Error("fresh destination "+f.key);state[f.target.path]=f.target.content;}
 check("all ten creations preserve original baseline paths",Object.entries(originalPaths).every(([p,s])=>state[p]===s)&&Object.keys(state).length===18);
 for(const f of [...inv.files].reverse()){if(gitBlob(state[f.target.path])!==f.target.git_blob)throw Error("delete exact only");delete state[f.target.path];}
 check("all ten inverses restore the full original path map",eq(state,originalPaths)&&Object.keys(originalPaths).length===8);
 check("frozen directories never selected for output",inv.files.every(f=>!f.target.path.includes("/ten-four-eighteen-nine-pending-six/")&&!f.target.path.includes("/ten-four-eighteen-nine-pending-nine-annex/")));
 check("all first eight target records unchanged",eq(sources.files.slice(0,8),prior("sources").files.slice(0,8))&&sources.files.length===9);
 check("only ninth target changes to reviewed exact source",sources.files[8].git_blob==="1bfc482b98aa88b317dd38761bd20362504486f0"&&sources.files[8].source===author.supplier_records.source.text);
 check("all nine imported audit files byte-exact",docs.audits===inv.files.find(f=>f.key==="audits").baseline.content&&gitBlob(docs.audits)==="c1dc56a232cf23f58d462340ecc2c9a31b6c38e0");
 const normalize=e=>Object.fromEntries(Object.entries(e).filter(([k])=>k!=="source_git_blob"));
 check("all eleven full endpoint statements unchanged",eq(types.endpoints.map(normalize),prior("types").endpoints.map(normalize))&&types.endpoints.length===11);
 check("all thirty complete support literals unchanged",types.full_support_literals.length===30&&eq(types.full_support_literals,prior("types").full_support_literals));
 const all=[...sources.files,...dep.files],byModule=new Map(all.map(r=>[r.module,r])),imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 check("exact21-source partition",byModule.size===21&&sources.files.length===9&&dep.files.length===12);
 for(const row of all)if(!row.source||gitBlob(row.source)!==row.git_blob||utf8(row.source).length!==row.utf8_bytes)throw Error("literal source bytes "+row.module);
 check("all21 literal source bodies authenticate",true);
 const previous=JSON.parse(author.baseline_input.text).source_closure;
 const preserved=all.filter(f=>previous.some(p=>p.module===f.module&&p.source_git_blob===f.git_blob&&p.text===f.source));
 check("exactly18 of21 graph source bodies unchanged",preserved.length===18);
 check("changed graph sources are exactly reviewed consumer raw repair and supplier",eq(all.filter(f=>!preserved.includes(f)).map(f=>f.git_blob).sort(),["1bfc482b98aa88b317dd38761bd20362504486f0","d9d1b930c997cff1b16d0fdfd2bed1e2713266f6","4fb5a951d5ebac9f3d102a3ed1e0a7f67d4c4940"].sort()));
 const active=new Set(),visited=new Set(),order=[];
 function visit(m){if(visited.has(m))return;if(active.has(m))throw Error("cycle");const row=byModule.get(m);if(!row)throw Error("missing "+m);active.add(m);for(const n of imports(row.source).filter(s=>s.startsWith("P196.")))visit(n);active.delete(m);visited.add(m);order.push(m);}
 sources.files.forEach(r=>visit(r.module));
 check("exact complete source-derived topological order",visited.size===21&&eq(order,closure.topological_project_order)&&eq(order,ix.exact_project_topological_order));
 check("all graph imports are literal",closure.source_nodes.length===21&&closure.source_nodes.every(n=>n.source_git_blob===byModule.get(n.module).git_blob&&eq(n.direct_imports,imports(byModule.get(n.module).source))));
 check("standard import boundary preserved",eq(closure.standard_imports,["Std"]));


 const arities=[8,0,10,10,23,9,9,9,9,24,9];
 check("exact11 endpoints and120 explicit arguments",eq(types.endpoints.map(e=>e.explicit_argument_count),arities)&&arities.reduce((n,x)=>n+x,0)===120&&ix.scope.explicit_arguments===120);
 const parseHeader=h=>{let s=h.replace(/^(?:theorem\s+\S+|example)\b/,"").trimStart(),names=[];while(s.startsWith("(")){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")"&&--depth===0){end=i;break;}}if(end<0)throw Error("binder");const bind=s.slice(1,end),colon=bind.indexOf(":");if(colon<0)throw Error("binder type");names.push(...bind.slice(0,colon).trim().split(/\s+/));s=s.slice(end+1).trimStart();}if(!s.startsWith(":"))throw Error("result boundary");return{names,result:s.slice(1).trim()};};
 const auditMap=new Map(audits.files.map(a=>[a.module,a]));
 for(const e of types.endpoints){
  const source=byModule.get(e.module).source,audit=auditMap.get(e.module),h=parseHeader(e.full_public_type),ah=parseHeader(e.full_imported_example_header);
  if(count(source,e.full_public_type+" := by")!==1||count(audit.source,e.full_imported_example_header+" := by")!==1)throw Error("full declaration "+e.name);
  if(!eq(h.names,e.argument_order)||h.names.length!==e.explicit_argument_count||!eq(h,ah)||(Object.hasOwn(e,"result_type")&&h.result!==e.result_type)||!h.result)throw Error("full header parse "+e.name);
 }
 check("all11 complete headers names counts and results independently parse",true);
 check("all nine imported audit identities and11 examples exact",audits.files.length===9&&audits.files.every(a=>gitBlob(a.source)===a.git_blob&&utf8(a.source).length===a.utf8_bytes)&&audits.files.reduce((n,a)=>n+(a.source.match(/^example\b/gm)||[]).length,0)===11);
 check("all30 support definitions are nonempty actual source literals",types.full_support_literals.every(s=>s.full_literal.length>0&&s.matching_source_modules.length>0&&s.matching_source_modules.every(m=>byModule.get(m)?.source.includes(s.full_literal))));
 check("API first eight descriptors and source review mappings untouched",eq(api.modules.slice(0,8),prior("api").modules.slice(0,8)));
 check("new consumer uses completed37 peer and retains old peer as history",api.modules[8].independent_source_peer_index==="5d4f4d6c6da057f53318dd75734f0bd4ad356e78"&&api.modules[8].prior_source_peer_index==="ba0704e6a4753874bdb25183d57172836331408e");
 check("every API module binds exact source and full audit",api.modules.length===9&&api.modules.every(m=>m.source_git_blob===byModule.get(m.module).git_blob&&m.audit.git_blob===auditMap.get(m.module).git_blob&&m.endpoints.every(e=>types.endpoints.some(t=>t.name===e.name&&t.full_public_type===e.full_public_type&&eq(t.argument_order,e.argument_order)))));
 check("historical full API and type snapshots remain literal",eq(api.original_six_api_snapshots,prior("api").original_six_api_snapshots)&&eq(api.added_api_snapshots.slice(0,2),prior("api").added_api_snapshots.slice(0,2))&&eq(types.preserved_original_type_snapshots,prior("types").preserved_original_type_snapshots)&&eq(types.added_original_type_snapshots.slice(0,2),prior("types").added_original_type_snapshots.slice(0,2)));
 check("new selected API and type snapshots bind only reviewed replacements",api.added_api_snapshots[2].git_blob==="b378329e4e813bd3e5443f816e412f6b23ad3065"&&types.added_original_type_snapshots[2].git_blob==="a7b63c1dbfee135b90befd4208ab98d149185ec7");
 check("canonical serialized historical snapshots and raw new snapshots match exact pins",[...api.original_six_api_snapshots,...api.added_api_snapshots,...types.preserved_original_type_snapshots,...types.added_original_type_snapshots].every(r=>gitBlob(typeof r.source==="string"?r.source:JSON.stringify(r.snapshot,null,2)+"\n")===r.git_blob));


 check("effective315 absent and explicit423 selected",!byModule.has("P196.Agent315Orbit196Residues.Orbit196Mod3")&&byModule.get("P196.Agent119EightFamilies.TemporalResidues").git_blob==="4fb5a951d5ebac9f3d102a3ed1e0a7f67d4c4940"&&status.unavailable315.selected===false);
 check("d9 source repair explicit and pending native",closure.explicit_changes.dependency_source.new_four_return==="d9d1b930c997cff1b16d0fdfd2bed1e2713266f6"&&closure.explicit_changes.dependency_source.review==="98569e9f175196f0e3b82da0774d24a45c002d23"&&closure.explicit_changes.dependency_source.native_status==="PENDING_REPAIRED18");
 const peer=JSON.parse(author.independent_supplier_peer.text);
 check("existing37 supplier peer reused without new proof claim",gitBlob(author.independent_supplier_peer.text)==="5d4f4d6c6da057f53318dd75734f0bd4ad356e78"&&peer.peer.checks===37&&peer.peer.correction_required===false&&peer.selected_source===sources.files[8].git_blob&&peer.scope.current_runtime_admission===null);
 const targetSet=new Set(sources.files.map(s=>s.module)),needed=closure.source_nodes.filter(n=>n.historical_six_category==="SELECTED_TARGET"&&!targetSet.has(n.module)).map(n=>({module:n.module,source_git_blob:n.source_git_blob}));
 check("nine native18 dependency bindings without assumed acceptance",eq(runtime.pending_native18_parent.required_modules,needed)&&needed.length===9&&runtime.pending_native18_parent.status==="PENDING_NO_ACCEPTANCE_ASSUMED"&&Object.entries(runtime.pending_native18_parent).filter(([k])=>!["status","required_modules"].includes(k)).every(([,v])=>v===null));
 const compat=JSON.parse(author.supplier_records.compatibility.text),deps=JSON.parse(author.supplier_records.originalDependencies.text);
 check("seven supplier records copied from completed37 evidence",runtime.existing423.seven_original_products.length===7&&runtime.existing423.seven_original_products.every(r=>{const original=compat.complete_original_products.find(x=>x.name===r.path);return original&&r.bytes===original.bytes&&r.sha256===original.raw_identity.sha256&&r.computed_git_blob===original.raw_identity.computed_git_blob&&r.current_runtime_measurement===null;}));
 check("full required Foundation record preserved",eq(runtime.required_foundation_match.original_dependency_record,deps.records["P196.Foundations.LychrelDigitSums"])&&runtime.required_foundation_match.expected_products.length===7);
 check("Foundation comparison is product-bound before installation",runtime.required_foundation_match.compare_every_restored_product_before_supplier_install===true&&runtime.required_foundation_match.source_match_alone_is_sufficient===false&&runtime.required_foundation_match.current_match_receipt===null&&runtime.required_foundation_match.expected_products.every(r=>r.current_runtime_measurement===null));
 check("accepted supplier is neither rebuilt nor replayed",runtime.existing423.rebuild_allowed===false&&runtime.existing423.new_kernel_replay_allowed===false&&runtime.existing423.current_runtime_admission===null&&runtime.existing423.current_product_fingerprints===null);
 check("all current graph object authority fields remain NULL",closure.source_nodes.every(n=>Object.values(n.current_native_authority).every(v=>v===null)));
 check("all future runtime maps remain exact NULL objects",[runtime.future_runtime,inventory.future_runtime,api.future_runtime,closure.current_runtime,status.current_runtime,ix.future_runtime].every(r=>eq(r,author.runtime)&&Object.values(r).every(v=>v===null)));
 check("historical423 metadata never becomes current authority",runtime.existing423.historical_authority.compatibility==="8e2dcbcf8fd5bb58b534176788df3f7231b99993"&&runtime.existing423.current_receipt===null&&status.selected423.current_runtime_admission===null&&runtime.existing423.historical_audit_scope.includes("Incoming1000PredecessorControls"));
 const linkPairs=[[inventory.full_api,"api"],[inventory.full_types,"types"],[inventory.full_imported_audits,"audits"],[inventory.exact_source_copies,"sources"],[inventory.dependency_source_copies,"dependencySources"],[inventory.import_closure,"closure"],[inventory.runtime_input_requirements,"runtimeInputs"],[inventory.dependency_status,"dependencyStatus"],[api.full_public_types,"types"],[api.full_imported_audits,"audits"],[api.exact_source_copies,"sources"],[api.exact_import_closure,"closure"]];
 check("every whole-document cross-link binds actual bytes",linkPairs.every(([d,k])=>d.git_blob===gitBlob(docs[k])&&d.path===ix.records[k].path&&d.utf8_bytes===utf8(docs[k]).length));
 check("author190 reproduction byte-exact and all ten documents reproduced",input.author_reproduction.check_count===190&&input.author_reproduction.git_blob==="123e3e77892edad74bc885f96c1c622aa1a349af"&&input.author_reproduction.byte_exact===true&&input.author_reproduction.documents===10);
 check("source assembly only with no native provider archive or refs",Object.values(ix.actions).every(v=>v===0)&&Object.values(runtime.actions).every(v=>v===0)&&runtime.executed===false&&ix.original_six_mutations===0&&ix.frozen_nine_mutations===0);
 return {schema:"p196-effective-nine-independent-cg-result-v1",status:"PASS_SOURCE_ONLY_RUNTIME_UNBOUND",check_count:checks.length,checks,scope:{targets:9,endpoints:11,args:120,audit_files:9,support_literals:30,project_closure:21,non_targets:12,unchanged_target_sources:8,unchanged_graph_sources:18},complete_document_inverse:{documents:10,forward:10,inverse:10,baseline_documents_preserved:8},reused_supplier_peer:"5d4f4d6c6da057f53318dd75734f0bd4ad356e78",current_runtime_authority:null,limitations:["No mathematical proof or completed supplier peer was repeated.","The author pure-JS metadata builder/verifier were reproduced; no native/controller process ran.","Historical423 source/product metadata do not supply a current runtime admission.","Frozen original6 and original9 inventories remain immutable."]};
}
return independentAnnexReview(input);
