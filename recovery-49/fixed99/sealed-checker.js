return function reproduceFixed99Source(H,T,SOURCEraw,rawByRole,phase){
 const S=JSON.parse(SOURCEraw),checks=[],readPins={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const check=(id,ok)=>{if(!ok)throw Error("FIXED99_SOURCE:"+id);checks.push(id);};
 const wire=o=>JSON.stringify(o,null,2)+"\n";
 check("schema",S.schema==="p196.fixed99.current-source.v1");
 check("fixed-interval",S.interval.before==="7ef6c9c8360672fd8058a93b540b408f06e7dc3a"&&S.interval.after==="54da205c5da1f573e5b4916d997c5ef56d7c4ddd"&&S.interval.stages===99);
 check("fixed-candidate",S.candidate.commit==="5bfedef44424a3cfc098b5a94b81f62d37957d7e"&&S.candidate.tree==="9571634cacfa6cbd40de84dc20d23670c0aa874b"&&S.candidate.files===116336&&S.base.commit==="9d2ea7767e50b3f4494d81e620ed6aeb817bf767"&&S.base.files===112010);
 check("phase-domain",Object.prototype.hasOwnProperty.call(S.phase_inputs,phase));
 const wanted=S.phase_inputs[phase],provided=Object.keys(rawByRole).sort();
 check("exact-phase-input-domain",eq(provided,wanted.slice().sort()));
 for(const role of wanted){const r=S.records[role];check("declared:"+role,!!r&&typeof rawByRole[role]==="string");const p=H.pin(rawByRole[role]);check("whole:"+role,pinEq(p,r.identity));readPins[role]=p;}
 const raw=role=>{check("selected-role:"+role,wanted.includes(role));return rawByRole[role];};
 const obj=role=>JSON.parse(raw(role));
 const helper=name=>{const x=S.helpers[name];check("helper-whole:"+name,!!x&&pinEq(H.pin(x.complete_utf8),x.identity));return new Function(x.complete_utf8)();};
 const output=(scope,counts,details={})=>({schema:"p196.fixed99.source-phase-result.v1",phase,status:"PASS",scope,base:S.base,candidate:S.candidate,inputs:readPins,helper_identities:Object.fromEntries(Object.entries(S.helpers).map(([k,v])=>[k,v.identity])),counts,...details,conditions:checks.length,checks,qualification:S.qualification});
 if(phase==="content"){
  const I=obj("inventory"),P=obj("projections"),E=obj("English"),selection=obj("selection"),additional=obj("additional_whole"),old=obj("existing_pair");
  check("inventory-projection-join",pinEq(P.inventory,S.records.inventory.identity)&&pinEq(I.selection,S.records.selection.identity));
  check("selected-counts",selection.count===415&&selection.selected.length===415&&I.records.length===415&&I.whole_bodies===415&&I.packs.length===11&&I.failures.length===0&&I.pending.length===0);
  const sm=new Map(selection.selected.map(r=>[r.query_index,r])),pm=new Map(P.projections.map(p=>[p.query_index,p])),seen=new Map(),documents=[];
  let originalBytes=0,sourceCount=0,imports=0,declarations=0;
  for(const pack of I.packs){
   const W=obj(pack.role);check("pack-selector:"+pack.role,pinEq(S.records[pack.role].identity,pack.identity)&&W.records.length===pack.records);
   for(let k=0;k<W.records.length;k++){
    const r=W.records[k],id="text:"+r.query_index,s=sm.get(r.query_index),listed=I.records.find(x=>x.query_index===r.query_index),t=r.complete_utf8;
    check(id+":unique",!!s&&!!listed&&!seen.has(r.query_index));seen.set(r.query_index,r);
    check(id+":whole",pinEq(H.pin(t),r.identity)&&s.tuple[2]===r.identity.git_blob&&s.tuple[3]===r.identity.bytes);
    check(id+":pack-index",listed.role===pack.role&&listed.entry===k&&pinEq(listed.identity,r.identity)&&eq(listed.original_paths,r.original_paths)&&eq(s.original_paths,r.original_paths)&&eq(listed.selection_reasons,r.selection_reasons)&&eq(s.selection_reasons,r.selection_reasons)&&listed.format===r.format);
    originalBytes+=r.identity.bytes;
    const isSource=r.selection_reasons.includes("named-Lean-or-audit-text")||r.selection_reasons.includes("named-complete-source-text");
    if(isSource){
     const p=pm.get(r.query_index),lines=t.split("\n"),im=[],ns=[],ds=[];
     check(id+":projection",!!p&&pinEq(p.identity,r.identity)&&eq(p.original_paths,r.original_paths)&&p.format===r.format);
     for(let n=0;n<lines.length;n++){
      const line=lines[n];let m=line.match(/^\s*import\s+(.+)$/);if(m)im.push({line:n+1,literal:line,names:m[1].trim().split(/\s+/)});
      m=line.match(/^\s*(namespace|end)\s+([^\s]+)/);if(m)ns.push({line:n+1,kind:m[1],name:m[2]});
      m=line.match(/^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|constant)\s+([^\s:(=]+)/);if(m)ds.push({line:n+1,kind:m[1],name:m[2],literal:line});
     }
     check(id+":complete-import-lines",eq(im,p.imports));check(id+":complete-namespace-lines",eq(ns,p.namespaces));check(id+":complete-declaration-lines",eq(ds,p.declarations));
     check(id+":line-and-text-metadata",p.line_count===lines.length&&p.ends_with_newline===t.endsWith("\n")&&p.han_count===[...t.matchAll(/\p{Script=Han}/gu)].length&&p.json_payload===false&&p.text_features.length===0);
     check(id+":lexical-only-qualification",p.qualification==="Whole bytes authenticated. Imports, declarations, names and status tokens are lexical features only; no parsing, compilation, theorem proof, axiom audit or official object replay is performed.");
     sourceCount++;imports+=im.length;declarations+=ds.length;
    }
    if(r.selection_reasons.includes("whole-readable-Markdown"))documents.push(r);
   }
  }
  check("whole-text-census",seen.size===415&&originalBytes===5914579&&sourceCount===356&&pm.size===356&&documents.length===43);
  check("English-complete-domain",E.pairs.length===20&&E.counts.new_pairs===20&&E.counts.translation_spans===443&&E.counts.original_documents===21&&pinEq(E.builder,S.helpers.English_builder.identity)&&pinEq(E.existing_pair,S.records.existing_pair.identity));
  const english=helper("English_builder"),EnglishOutputs=[],pairQueries=new Set();let spans=0;
  for(const p of E.pairs){
   const r=seen.get(p.query_index);check("English-source:"+p.query_index,!!r&&r.complete_utf8===p.whole_before&&pinEq(r.identity,p.source)&&!pairQueries.has(p.query_index));pairQueries.add(p.query_index);
   const got={...english(H,{identity:r.identity,complete_utf8:r.complete_utf8},p.source_path),query_index:p.query_index,original_paths:r.original_paths};
   check("English-whole-pair:"+p.query_index,eq(got,p));
   check("English-no-active-promotion:"+p.query_index,!p.english_path.startsWith("lean/")&&!p.english_path.startsWith(".github/")&&!/\p{Script=Han}/u.test(p.whole_after));
   spans+=p.translation_spans.length;EnglishOutputs.push({path:p.english_path,identity:p.english,source_path:p.source_path,source:p.source,spans:p.translation_spans.length});
  }
  const hanDocs=documents.filter(r=>/\p{Script=Han}/u.test(r.complete_utf8));
  check("English-no-missing-readable-original",hanDocs.length===21&&hanDocs.every(r=>pairQueries.has(r.query_index)||r.query_index===old.query_index));
  check("English-existing-exact",old.query_index===4304&&pinEq(old.source,seen.get(4304).identity)&&old.base.commit===S.base.commit&&old.base.tree===S.base.tree&&old.exception.path===old.source_path&&old.exception.sha256===old.source.sha256&&old.exception.english_companion===old.companion_path);
  const oldProvider=old.complete_parent_provider;check("English-existing-provider-wire",pinEq(H.pin(oldProvider.complete_provider_utf8),oldProvider.identity));
  const op=JSON.parse(oldProvider.complete_provider_utf8);check("English-existing-native-directory",op.sha===oldProvider.tree&&op.truncated===false&&T(H,op.tree).sha===op.sha&&op.tree.some(e=>e.path==="reservation.en.md"&&e.sha===old.companion.git_blob&&e.size===old.companion.bytes));
  check("English-span-count",spans===443);
  check("additional-whole-domain",additional.records.length===16);
  const additionalPins=[];for(const r of additional.records){check("additional-whole:"+r.identity.git_blob,pinEq(H.pin(r.complete_utf8),r.identity));additionalPins.push(r.identity);}
  return output("Whole selected text, exact lexical fields, twenty complete English pairs and sixteen additional manifest bodies. Empty textual-feature lists carry no theorem or absence-of-proof inference.",{whole_original_texts:415,whole_original_bytes:originalBytes,source_projections:356,imports,declarations,Markdown:43,English_new:20,English_existing:1,translation_spans:443,additional_manifest_bodies:16},{English_outputs:EnglishOutputs,additional_manifest_identities:additionalPins,projection_identity:S.records.projections.identity});
 }
 function routes(){
  const M=obj("matrix"),C=helper("matrixCodec")(H,M,"decode"),V=C.original_ledger,Q=helper("query_builder")(H,V,M.original_ledger_identity),I=obj("inventory"),P=obj("projections"),A=obj("aliases"),extra=obj("additional_whole"),G=obj("guardDestinations");
  check("query-whole-reproduction",pinEq(H.pin(wire(Q)),S.records.query.identity));
  check("alias-current-parent",A.base.commit===S.base.commit&&A.base.tree===S.base.tree&&A.selected.length===362&&A.unresolved.length===0&&A.rejected_candidates.length===0);
  const selected={};for(const a of A.selected){check("unique-selected-query:"+a.query_index,!selected[a.query_index]);selected[a.query_index]={exact:true,actual_tuple:a.tuple,path:a.path};}
  const pins=I.records.map(r=>r.identity).concat(extra.records.map(r=>r.identity));
  check("whole-known-pin-domain",pins.length===431);
  const R=helper("route_builder")(H,Q,V,selected,P.projections,pins,G.contents);
  check("complete-route-byte-reproduction",pinEq(H.pin(wire(R)),S.expected.routes));
  check("complete-matrix-byte-inverse",pinEq(H.pin(JSON.stringify(helper("matrixCodec")(H,{routes:R,versions:V},"encode"))+"\n"),S.records.matrix.identity));
  check("complete-version-counts",V.versions.length===6319&&Q.tuples.length===4660&&V.counts.beforeimage_versions===24&&R.counts.new_original_payloads===4298&&R.counts.existing_aliases===362);
  return{M,V,Q,R,P,I};
 }
 if(phase==="derivation"){
  const {M,V,Q,R,P}=routes(),nativeRecords={},boundary=obj("native_boundary");
  for(const role of S.native_pack_roles){const W=obj(role);for(const r of W.records){check("native-pack-whole:"+r.role,pinEq(H.pin(r.complete_utf8),r.identity)&&!Object.prototype.hasOwnProperty.call(nativeRecords,r.role));nativeRecords[r.role]=r.complete_utf8;}}
  const N=helper("native_checker")(H,raw("native_boundary"),nativeRecords,Q,R,P.projections);
  check("native-exact-complete-replay",pinEq(H.pin(wire(N)),S.records.native.identity)&&N.conditions===972&&N.events.length===52&&N.Root_admitted.length===20&&N.summary_only_passes.length===6);
  const F=helper("FFBA_checker")(H,raw("FFBA_input_pack"),Q,R,P.projections);
  check("FFBA-exact-complete-replay",pinEq(H.pin(wire(F)),S.records.FFBA.identity)&&F.counts.conditions===600);
  const supportIndex=obj("support_index"),guard=obj("guard"),history=obj("Root_complete_history_replay"),historyHandoff=obj("history_handoff");
  check("Root-history-reuse-binding",history.status==="PASS_EXACT99_STAGE_VERSION_JOIN"&&history.stages_whole_read===99&&history.conditions===25876&&pinEq(history.versions,M.original_ledger_identity)&&pinEq(history.handoff,S.records.history_handoff.identity)&&historyHandoff.before===S.interval.before&&historyHandoff.after===S.interval.after);
  const G=helper("support_builder")(H,{routes:R,versions:V,projections:P.projections,projectionsRaw:raw("projections"),guard,native:N,FFBA:F,guardDestinations:obj("guardDestinations"),additionalDestinations:obj("additionalDestinations"),EnglishRaw:raw("English"),archiveRaw:raw("archives"),matrixRaw:raw("matrix"),pins:supportIndex.inputs});
  const outPins={};for(const [name,body]of Object.entries(G.bodies)){const want=name==="INPUT_INDEX.json"?S.records.support_index.identity:supportIndex.support_bodies[name];check("support-whole:"+name,pinEq(H.pin(body),want));outPins[name]=H.pin(body);}
  check("support-domain",Object.keys(outPins).length===8);
  return output("Exact query, route, matrix inverse, Native135–138 and FFBA status reproduction plus all eight physical support bodies. Guard19–23 and complete99 history retain their independently closed original scopes.",{versions:6319,distinct_contents:4660,original_additions:4298,existing_aliases:362,beforeimages:24,native_conditions:972,FFBA_conditions:600,support_bodies:8,complete99_Root_conditions_reused:25876},{routes:S.expected.routes,original_ledger:M.original_ledger_identity,support_outputs:outPins,native:S.records.native.identity,FFBA:S.records.FFBA.identity,Guard_reuse:S.records.guard.identity,history_reuse:S.records.Root_complete_history_replay.identity});
 }
 if(phase==="table"){
  const I=obj("table_input"),U={};for(const role of Object.keys(I.inputs)){const sourceRole=S.table_role_map[role];check("table-input-role:"+role,!!sourceRole&&pinEq(I.inputs[role],S.records[sourceRole].identity));U[role]=raw(sourceRole);}
  const got=helper("table_builder")(H,raw("table_input"),U),tablePin=H.pin(wire(got.table)),derivationPin=H.pin(wire(got.derivation));
  check("table-complete-output",pinEq(tablePin,S.expected.table)&&pinEq(derivationPin,S.expected.table_derivation)&&got.derivation.conditions===9031);
  return output("Exact A-only table and complete derivation.",{table_conditions:9031,...got.table.counts},{table:tablePin,derivation:derivationPin});
 }
 if(phase==="carry"){
  const A=obj("actual_input"),C=obj("actual_summary"),G=obj("manifest_membership"),D=obj("actual_delivery"),HISTORY=obj("Root_complete_history_replay");
  check("actual-author-result-identity",pinEq(C.complete_result,S.expected.actual_result)&&pinEq(C.actual_input,S.records.actual_input.identity)&&pinEq(C.checker,S.helpers.actual_checker.identity)&&C.summary.counts.conditions===57198);
  check("actual-candidate-base",eq(C.summary.candidate,S.candidate)&&eq(C.summary.base,S.base)&&eq(A.target,S.candidate)&&eq(A.base,S.base));
  check("actual-inverse-counts",C.summary.complete_inverse_root===S.base.tree&&C.summary.counts.A===4326&&C.summary.counts.original_versions===6319&&C.summary.counts.retained_beforeimages===24&&C.summary.counts.changed_directories===303&&C.summary.counts.selected_existing_aliases===362);
  check("actual-input-identity-set",Object.keys(A.inputs).length===14&&A.actual_pack_roles.length===4&&A.alias_pack_roles.length===3);
  check("original-history-exact-carry",pinEq(A.original_history_reuse,S.records.Root_complete_history_replay.identity)&&HISTORY.conditions===25876&&HISTORY.stages_whole_read===99);
  check("actual-all-protected-roots",C.summary.protected_roots.length===11&&C.summary.protected_roots.find(r=>r.path==="lean").sha==="029e3ef7c974ed364520afa92b00bc7d40877398");
  check("actual-delivery-selector",pinEq(C.complete_result_delivery,S.records.actual_delivery.identity)&&JSON.stringify(D).includes(S.expected.actual_result.git_blob));
  check("manifest-membership-bound",JSON.stringify(G).includes(S.candidate.commit)&&JSON.stringify(G).includes(S.expected.actual_result.git_blob));
  return output("Explicit carry of the already executed complete57198 author actual proof and closed Root99 history. This phase authenticates their exact current joins; it does not claim another full directory or stage replay.",{actual_conditions_reused:57198,Root_history_conditions_reused:25876,actual_inputs:14,current_changed_directories:303,old_directories:171,protected_roots:11},{actual_result:S.expected.actual_result,actual_delivery:S.records.actual_delivery.identity,actual_input:S.records.actual_input.identity,full_actual_reproducer:S.helpers.actual_checker.identity,author_actual:C.summary,manifest_membership:S.records.manifest_membership.identity});
 }
 if(phase==="actual"){
  const A=obj("actual_input"),U={};for(const role of Object.keys(A.inputs)){const sourceRole=S.actual_role_map[role];check("actual-role:"+role,!!sourceRole&&pinEq(A.inputs[role],S.records[sourceRole].identity));U[role]=raw(sourceRole);}
  const got=helper("actual_checker")(H,T,raw("actual_input"),U),pin=H.pin(wire(got));
  check("full-actual-exact-reproduction",pinEq(pin,S.expected.actual_result)&&got.counts.conditions===57198);
  return output("Optional complete current actual re-execution against all exact fourteen roles.",{actual_conditions:57198},{complete_result:pin});
 }
 if(phase==="combine"){
  const results={};for(const p of ["content","derivation","table","carry"]){const x=obj("result/"+p);check("phase-result:"+p,x.phase===p&&x.status==="PASS"&&pinEq(S.records["result/"+p].identity,S.phase_results[p])&&eq(x.base,S.base)&&eq(x.candidate,S.candidate));results[p]={identity:S.phase_results[p],conditions:x.conditions,counts:x.counts,scope:x.scope};}
  return output("Complete finite SOURCE closure with exact qualified reuse of the prior actual57198 and Root99-stage25876 proofs.",{phases:4,conditions_in_phases:Object.values(results).reduce((n,x)=>n+x.conditions,0),actual_conditions_reused:57198,history_conditions_reused:25876},{SOURCE:H.pin(SOURCEraw),phase_results:results,table:S.expected.table,actual_result:S.expected.actual_result,Root_adoption:null,metadata_458_to_478:"separate pending modification",native_or_active_Lean_acceptance:false,ref_writes:0,original_endpoint_requests:0});
 }
 throw Error("PHASE_NOT_IMPLEMENTED");
};
