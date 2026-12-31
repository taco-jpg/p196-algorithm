return function verifyFixed51Closure(H,sourceRaw,external){
 const S=JSON.parse(sourceRaw),C={},ok=(v,k)=>{if(!v)throw Error(k);C[k]=(C[k]||0)+1;},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=x=>JSON.stringify(x,null,2)+"\n",R={},pins={};
 for(const s of S.records){const raw=s.complete_utf8===undefined?external[s.role]:s.complete_utf8;ok(typeof raw==="string","complete-role");ok(eq(H.pin(raw),s.identity),"whole-role-pin");ok(!Object.prototype.hasOwnProperty.call(R,s.role),"unique-role");R[s.role]=raw;pins[s.role]=s.identity;}
 const Q=JSON.parse(R.query),V=JSON.parse(R.versions),M=JSON.parse(R.matrix),P=JSON.parse(R.projections),SS=JSON.parse(R.status),AL=JSON.parse(R.aliases),EP=JSON.parse(R["English-pairs"]),OPS=JSON.parse(R.operations),AD=JSON.parse(R.adoption),EX=JSON.parse(R.extension);
 const scan=new Function(R.scanner)(),route=new Function(R["route-builder"])(),codec=new Function(R["matrix-codec"])(),statusBuilder=new Function(R["status-builder"])(),pairBuilder=new Function(R["English-builder"])(),tableBuilder=new Function(R["table-builder"])();
 const invs=[JSON.parse(R["content/COMPLETE-SOURCE-TEXT-INVENTORY.json"]),JSON.parse(R["content/COMPLETE-NAMED-SOURCE-INVENTORY.json"])],bodyMap=new Map(),projections=[],queriesByBlob=new Map(Q.tuples.map(q=>[q.tuple[2],q]));
 for(let n=0;n<invs.length;n++){
  const inv=invs[n];ok(eq(inv.scanner,pins.scanner),"literal-scanner-pin");
  for(const p of inv.packs){
   const role=(n===0?"content/source-pack-":"content/source-text-pack-")+String(p.sequence).padStart(3,"0")+".json",pack=JSON.parse(R[role]);ok(eq(H.pin(R[role]),p.identity)&&eq(pack.scanner,pins.scanner),"whole-source-pack");
   ok(pack.records.length===p.count,"source-pack-row-count");
   for(const b of pack.records){
    ok(eq(H.pin(b.complete_utf8),b.identity),"whole-original-source");
    ok(!bodyMap.has(b.identity.git_blob),"distinct-named-source");
    const q=queriesByBlob.get(b.identity.git_blob);ok(q&&q.tuple[3]===b.identity.bytes,"source-in-original-query");
    ok(b.selector.identity.git_blob===b.identity.git_blob&&b.selector.identity.bytes===b.identity.bytes,"source-selector-identity");
    for(const ix of b.selector.indexes)ok(V.versions[ix].tuple[2]===b.identity.git_blob&&b.selector.paths.includes(V.versions[ix].path),"source-version-selector");
    const got=scan(H,b.complete_utf8,b.selector.paths);ok(eq(got,b.projection),"complete-text-projection");
    ok(got.han_count===0&&!got.json_payload,"selected-source-format");
    bodyMap.set(b.identity.git_blob,{pin:b.identity,raw:b.complete_utf8});projections.push(got);
   }
  }
 }
 ok(projections.length===315&&projections.reduce((n,p)=>n+p.identity.bytes,0)===2319189,"315-whole-sources");
 const MD=JSON.parse(R["content/WHOLE-MARKDOWN-DOCUMENTS.json"]);ok(MD.documents.length===14,"fourteen-whole-documents");
 for(const d of MD.documents){ok(eq(H.pin(d.complete_utf8),d.identity),"whole-document");ok(!bodyMap.has(d.identity.git_blob),"distinct-document");for(const v of d.versions)ok(V.versions[v.index].path===v.path&&V.versions[v.index].tuple[2]===d.identity.git_blob,"document-original-version");ok(([...d.complete_utf8.matchAll(/[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff]/g)].length)===d.han_count,"document-language-census");bodyMap.set(d.identity.git_blob,{pin:d.identity,raw:d.complete_utf8});}
 const statusPacks=["content/NATIVE-SYMBOLIC-STATUS-INPUTS.json","content/ORIGINAL-LEFT-TAIL-STATUS-INPUTS.json","content/ORIGINAL-DIRECT-OVERFLOW-STATUS-INPUTS.json"].map(role=>JSON.parse(R[role]).records.map(b=>{ok(eq(H.pin(b.complete_utf8),b.identity),"whole-original-status");ok(V.versions[b.index].path===b.path&&V.versions[b.index].tuple[2]===b.identity.git_blob,"status-version-join");ok(!bodyMap.has(b.identity.git_blob),"distinct-status-body");bodyMap.set(b.identity.git_blob,{pin:b.identity,raw:b.complete_utf8});return{...b,value:JSON.parse(b.complete_utf8)};}));
 const G=SS.guard_classification.complete_classification,GR={};ok(eq(H.pin(J(G)),SS.guard_classification.identity),"guard-summary-exact");
 for(const g of G.inputs){const raw=R["guard-original/"+g.role];ok(eq(H.pin(raw),g.identity),"guard-original-input");GR[g.role]=raw;ok(!bodyMap.has(g.identity.git_blob),"distinct-guard-record");bodyMap.set(g.identity.git_blob,{pin:g.identity,raw});}
 const ge=new Function(R["guard-builder"])()(H,GR);ok(eq(H.pin(J(ge)),G.evidence),"exact474-guard-status-replay");
 for(const g of G.source_version_rows){const d=ge.classifications.find(x=>x.guard===g.guard&&x.module===g.module&&eq(x.source,g.source));ok(d&&d.status===g.status&&d.record_role===g.record_role&&d.record_pointer===g.record_pointer&&eq(d.object===undefined?null:d.object,g.object)&&eq(d.original_run===undefined?null:d.original_run,g.original_run),"guard-summary-source-disposition");}
 ok(bodyMap.size===353,"353-complete-original-bodies");
 const selected=Object.fromEntries(AL.selected.map(x=>[x.query_index,x])),F=JSON.parse(R["fixed-manifests"]).rows;
 const ROUTE=route(H,Q,V,selected,projections,[...bodyMap.values()].map(x=>x.pin),F),matrix=codec(H,{routes:ROUTE,versions:V},"encode");
 ok(JSON.stringify(matrix)+"\n"===R.matrix,"exact-complete-route-matrix");
 const inverse=codec(H,M,"decode");ok(J(inverse.original_ledger)===R.versions,"whole-original-ledger-inverse");
 ok(ROUTE.counts.versions===4751&&ROUTE.counts.distinct_tuples===2969&&ROUTE.counts.existing_aliases===969&&ROUTE.counts.new_original_payloads===2000,"route-count-domain");
 const byPath=new Map(ROUTE.contents.map(x=>[x.path,x])),byBlob=new Map(ROUTE.contents.map(x=>[x.tuple[2],x]));
 const projected=projections.map(p=>({...p,current_path:byBlob.get(p.identity.git_blob).path}));
 ok(eq(projected,P.records)&&P.counts.distinct_bodies===315,"all-projection-current-paths");
 for(const c of ROUTE.contents){
  if(c.whole_authenticated_identity)ok(bodyMap.has(c.tuple[2])&&eq(bodyMap.get(c.tuple[2]).pin,c.whole_authenticated_identity),"whole-digest-only-on-read-body");
  else ok(!bodyMap.has(c.tuple[2]),"unread-content-no-added-digest");
  if(c.disposition==="new-literal-content"){ok(!c.path.startsWith("lean/")&&!c.path.startsWith(".github/")&&!/(?:^|\/|[-_])(?:root[0-9]+|agent[0-9]+)(?:\/|[-_.]|$)/i.test(c.path),"historical-subject-path");}
  for(const i of c.version_indexes)ok(V.versions[i].tuple[2]===c.tuple[2]&&inverse.versions[i].current_path===c.path,"all-version-current-path");
 }
 for(const f of F){const c=byBlob.get(f.tuple[2]);ok(c&&c.path===f.path&&eq(c.tuple,f.tuple),"four-new-guard-destinations");for(const v of f.original_versions)ok(eq(v,V.versions[v.index]),"guard-original-occurrence");}
 const generatedStatus=statusBuilder(H,ROUTE,G,...statusPacks);ok(JSON.stringify(generatedStatus)+"\n"===R.status,"complete-original-status-reproduction");
 let spanCount=0;ok(EP.pairs.length===6,"six-English");
 for(const p of EP.pairs){const body=bodyMap.get(p.source.git_blob);ok(body&&body.raw===p.whole_before,"English-whole-source");const got=pairBuilder(H,{identity:body.pin,complete_utf8:body.raw},byBlob.get(p.source.git_blob).path);ok(eq(got,p),"whole-English-pair-reproduction");spanCount+=p.translation_spans.length;}
 ok(spanCount===128,"128-English-spans");
 const oldLanguage=JSON.parse(R["prior-language"]);for(const d of MD.documents.filter(x=>x.han_count)){const c=byBlob.get(d.identity.git_blob);if(!EP.pairs.some(p=>p.source.git_blob===d.identity.git_blob)){const e=oldLanguage.exceptions.find(x=>x.path===c.path);ok(d.identity.git_blob==="ec7522f63009a4a92189063cea8c507259baabe8"&&e&&e.sha256===d.identity.sha256&&typeof e.english_companion==="string","one-earlier-language-exception-retained");}}
 const opByPath=new Map(OPS.map(o=>[o.path,o]));
 ok(OPS.length===2014&&opByPath.size===2014&&OPS.every(o=>o.op==="A"),"unique2014A-only");
 for(const c of ROUTE.contents){const o=opByPath.get(c.path);if(c.disposition==="new-literal-content")ok(o&&eq([o.mode,o.type,o.after.git_blob,o.after.bytes],c.tuple),"every-new-original-operation");else ok(!o,"existing-alias-not-readded");}
 for(const p of EP.pairs){const o=opByPath.get(p.english_path);ok(o&&eq(o.after,p.english),"every-English-operation");}
 const supports=OPS.filter(o=>o.path.startsWith("docs/audit/migrations/fixed-through-7ef6c9c8/"));ok(supports.length===8,"eight-support-files");for(const o of supports){const role="support/"+o.path.split("/").pop();ok(eq(H.pin(R[role]),o.after),"every-complete-support-body");}
 const table=tableBuilder(H,OPS,M,AD,P,EP);ok(J(table)===R.table,"exact-preservation-table");
 const ar=JSON.parse(R["actual-result"]);ok(eq(H.pin(R["actual-result"]),AD.independent_Root_replay)&&eq(AD.author_actual,S.evidence_reuse.actual_input),"Root-exact-physical-replay");
 ok(ar.conditions===154460&&ar.raw_provider_conditions===3287&&ar.planner_conditions===2881&&ar.whole_inverse===true,"closed-actual-scope");
 ok(eq(AD.target,S.target)&&AD.delta.A===2014&&AD.delta.M===0&&AD.delta.D===0&&AD.delta.R===0,"genuine-physical-adoption");
 ok(EX.schema==="p196.public-manifest-binding-cli.v1.extension"&&eq(EX.physical_adoption,H.pin(R.adoption))&&EX.operations.length===OPS.length,"Root-public-extension");
 for(let i=0;i<OPS.length;i++){const o=OPS[i],e=EX.operations[i];ok(e.operation==="A"&&e.path===o.path&&e.before===null&&eq(e.after,{mode:o.mode,type:o.type,git_blob:o.after.git_blob,bytes:o.after.bytes}),"every-typed-public-A-row");}
 const hs=JSON.parse(R["history-SOURCE"]),hc=JSON.parse(R["history-carry"]),hh=JSON.parse(R["history-HANDOFF"]);ok(eq(H.pin(R["history-SOURCE"]),hc.SOURCE)&&eq(hh.source,H.pin(R["history-SOURCE"]))&&eq(hh.current_carry,H.pin(R["history-carry"])),"exact-history-source-carry");
 ok(eq(hh.versions,H.pin(R.versions))&&hh.before.commit===V.before&&hh.after.commit===V.after&&V.ordered_commit_count===51,"closed-fixed51-boundary");
 ok(hc.conditions===1350&&hc.phase==="carry"&&hh.original_Actions_requests===0&&Array.isArray(hh.ref_updates)&&hh.ref_updates.length===0,"history-reuse-scope");
 const rows=OPS.map(o=>({path:o.path,blob:o.after.git_blob,mode:o.mode,reason:"Preserved public addition."}));
 const legacy=rows.map(r=>"    "+JSON.stringify(r,null,2).replace(/\n/g,"\n    "));
 function compact(s){ok(s.startsWith("    {\n")&&s.endsWith("\n    }"),"row-envelope");let out="",quoted=false,escaped=false;for(const c of s.slice(6,-6)){if(quoted){out+=c;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(c==='"'){quoted=true;out+=c;}else if(!"\t\n\r ".includes(c))out+=c;}ok(!quoted&&!escaped,"row-token-state");return"    {\n      "+out+"\n    }";}
 const small=legacy.map(compact),lb=",\n"+legacy.join(",\n"),cb=",\n"+small.join(",\n"),measure=JSON.parse(R.measurement);
 for(let i=0;i<rows.length;i++){ok(/^[\x20-\x7e]*$/.test(rows[i].path)&&eq(JSON.parse(legacy[i]),rows[i])&&eq(JSON.parse(small[i]),rows[i]),"exact-decoded-row-inverse");}
 ok(eq(H.pin(lb),measure.legacy_insert)&&eq(H.pin(cb),measure.compact_insert)&&measure.rows===2014,"exact-complete-row-bytes");
 ok(measure.strict_manifest_cap===100663296&&!measure.cap_changed&&!measure.metadata_and_new_origin_deltas_included,"finite-capacity-scope");
 return{schema:"p196.fixed51.complete-source-routing-preservation-replay.v1",status:"PASS_CURRENT_SOURCE_ROUTING_TABLE_WITH_EXPLICIT_HISTORY_AND_ACTUAL_REUSE",SOURCE:H.pin(sourceRaw),conditions:Object.values(C).reduce((a,b)=>a+b,0),condition_categories:C,counts:{whole_original_bodies:bodyMap.size,named_Lean_source_or_audit_bodies:315,named_source_bytes:2319189,original_versions:4751,before_images:V.versions.filter(v=>v.occurrences.some(x=>x.side==="before")).length,original_tuples:2969,existing_aliases:969,new_original_payloads:2000,English_pairs:6,English_spans:128,physical_A:2014,physical_M:0,physical_R:0,physical_D:0,files:112008},exact_outputs:{matrix:H.pin(R.matrix),projections:H.pin(R.projections),status:H.pin(R.status),English:H.pin(R["English-pairs"]),table:H.pin(R.table),guard474:H.pin(J(ge)),Root_public_extension:H.pin(R.extension)},physical_reuse:{Root_adoption:H.pin(R.adoption),complete_replay:AD.independent_Root_replay,conditions:154460,raw_provider_conditions:3287,planner_conditions:2881,qualification:"Root independently executed and whole-closed the actual proof. This package authenticates and joins that exact result; it does not claim another execution of those unchanged actual predicates."},history_reuse:{SOURCE:H.pin(R["history-SOURCE"]),carry:H.pin(R["history-carry"]),HANDOFF:H.pin(R["history-HANDOFF"]),qualification:"The exact51-stage/endpoint/version closure is retained from the sealed history package. This current wrapper does not recollect or rerun the original histories."},capacity:{legacy_insert:H.pin(lb),compact_insert:H.pin(cb),strict_cap:100663296,full_map_fit:null,qualification:"Only exact2014 new rows are measured. Legacy full-map bytes cannot be combined with only later compact suffixes to decide the complete compact output."},current_native_acceptance:false,metadata_in_A_table:false,original_Actions_requests:false,ref_updates:false};
};
