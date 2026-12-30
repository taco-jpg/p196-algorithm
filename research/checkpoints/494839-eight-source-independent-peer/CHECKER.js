function reviewSource67Eight(inputs, textPin, equal) {
"use strict";
const {api:A,index:I,inverse:V,registry:R,ledger:L,record:C,selection:S,parentPeer:P,raws}=inputs;
const rows=[];
const eq=(id,a,b)=>{const ok=equal(a,b);rows.push({id,ok,...(!ok?{actual:a,expected:b}:{})});return ok;};
const yes=(id,value)=>eq(id,!!value,true);
const corePin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const imports=s=>[...s.matchAll(/^import[ \t]+(.+)$/gm)].flatMap(x=>x[1].trim().split(/[ \t]+/));
const options=s=>[...s.matchAll(/^set_option[^\r\n]+/gm)].map(x=>x[0]);
const audits=s=>[...s.matchAll(/^#print axioms[^\r\n]+/gm)].map(x=>x[0]);
const sourceMap=new Map(A.whole_sources.map(x=>[x.module,x]));
const nodeMap=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
const regMap=new Map(R.map(x=>[x.module,x]));
const selMap=new Map(S.subjects.map(x=>[x.module,x]));
const consumed=new Set(L.consumed_source_ids);
const dispositions=new Map(C.dispositions.map(x=>[x.index,x]));
eq("whole-source module uniqueness",sourceMap.size,40);
eq("current-boundary module uniqueness",nodeMap.size,575);
eq("canonical registry count",R.length,1038);
eq("canonical ledger count",L.consumed_source_ids.length,710);
eq("canonical ledger unique",consumed.size,710);
eq("API ledger exact order",A.canonical_consumed_source_ids,L.consumed_source_ids);
eq("baseline registry pin",A.baseline.registry,textPin(raws.registry));
eq("baseline consumption pin",A.baseline.consumption,textPin(raws.ledger));
eq("baseline terminal record pin",A.baseline.record,textPin(raws.record));
eq("baseline adoption pin",A.baseline.adoption,textPin(raws.adoption));
eq("index subject identities",I.subjects.map(x=>[x.module,x.source]),A.subjects.map(x=>[x.module,x.source]));
eq("API complete subject count",A.subjects.length,2);
eq("author inverse whole body",A.whole_addition_body,V);
eq("inverse new-file operation count",V.operations.length,2);
eq("inverse old sources unchanged",V.existing_sources_changed,[]);
for (const w of A.whole_sources) {
 const k=w.module;
 eq(k+" full-source identity",textPin(w.full_source),w.source);
 eq(k+" literal imports",imports(w.full_source),w.imports);
 eq(k+" boundary identity",nodeMap.get(k)?.source,w.source);
 eq(k+" boundary imports",nodeMap.get(k)?.imports,w.imports);
}
for(let i=0;i<A.subjects.length;i++){
 const s=A.subjects[i],k=s.module,op=V.operations[i];
 eq(k+" direct-fetch exact source",raws[s.source.git_blob],s.full_source);
 eq(k+" whole-source duplicate",sourceMap.get(k)?.full_source,s.full_source);
 eq(k+" literal path",s.relative_source,k.replaceAll(".","/")+".lean");
 eq(k+" source identity",textPin(s.full_source),s.source);
 eq(k+" literal imports",imports(s.full_source),s.imports);
 eq(k+" options",options(s.full_source),s.options);
 eq(k+" literal ordered audits",audits(s.full_source),s.audits);
 eq(k+" duplicate audit lines",s.audit_lines,s.audits);
 const namespace=s.full_source.match(/^namespace (.+)$/m)?.[1];
 eq(k+" qualified ordered audits",s.audits.map(x=>namespace+"."+x.slice("#print axioms ".length)),s.qualified_audits);
 yes(k+" no proof bypass",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(s.full_source));
 yes(k+" absent consumed source",!consumed.has(s.source.git_blob));
 yes(k+" outside frozen Native60",!selMap.has(k));
 eq(k+" addition operation",op.operation,"add_new_file");
 eq(k+" addition path",op.path,s.relative_source);
 eq(k+" addition before",op.before,null);
 eq(k+" addition after",op.after,s.full_source);
 eq(k+" addition identity",op.after_identity,s.source);
 eq(k+" addition imports",op.imports,s.imports);
 eq(k+" addition audits",op.audits,s.audits);
 eq(k+" inverse deletion",op.reverse,{operation:"delete_exact_new_file",only_if_identity:s.source});
 const heads=[...s.full_source.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|structure|inductive|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm)].map(x=>({name:x[3],kind:x[2],offset:x.index}));
 const recorded=A.own_declarations.filter(x=>x.module===k);
 eq(k+" complete own declaration names",recorded.map(x=>x.name),heads.map(x=>x.name));
 eq(k+" complete own declaration kinds",recorded.map(x=>x.kind),heads.map(x=>x.kind));
 eq(k+" complete own declaration offsets",recorded.map(x=>x.source_start_utf16),heads.map(x=>x.offset));
}
eq("ordered audit total",A.subjects.reduce((n,s)=>n+s.audits.length,0),23);
function declaration(d,where){
 const id=where+" "+d.module+"."+d.name,w=sourceMap.get(d.module);
 yes(id+" whole source present",!!w);
 if(!w)return;
 eq(id+" current source identity",d.source,w.source);
 yes(id+" full declaration nonblank",typeof d.full_declaration==="string"&&d.full_declaration.trim().length>0);
 eq(id+" whole declaration virtual identity",corePin(d.declaration_identity),textPin(d.full_declaration));
 eq(id+" exact declaration offset",w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);
 yes(id+" exact type is declaration prefix",d.full_declaration.startsWith(d.full_type));
 yes(id+" named header",d.full_type.includes(d.name));
}
A.own_declarations.forEach(d=>declaration(d,"own"));
A.retained_defining_contracts.forEach(d=>declaration(d,"retained"));
A.selected_defining_contracts.forEach(d=>declaration(d,"selected"));
eq("own declaration count",A.own_declarations.length,39);
eq("retained declaration count",A.retained_defining_contracts.length,567);
eq("direct selected contract count",A.selected_defining_contracts.length,25);
for(const [i,b] of A.direct_private_helper_bindings.entries()){
 const id="private binding "+i;
 eq(id+" binding source",sourceMap.get(b.binding_module)?.source,b.binding_source);
 yes(id+" exact binding text",sourceMap.get(b.binding_module)?.full_source.includes(b.full_binding));
 yes(id+" exact elaborator name",b.full_binding.includes('elab "'+b.alias+'"'));
 yes(id+" exact private module",b.full_binding.includes("`"+b.target_module));
 yes(id+" exact private declaration name",b.full_binding.includes("`"+b.target_qualified_name));
 eq(id+" target source",sourceMap.get(b.target_module)?.source,b.target_source);
 eq(id+" use source",sourceMap.get(b.use_module)?.source,b.use_source);
 eq(id+" target declaration name",b.target_declaration.name,b.target_name);
 eq(id+" local declaration name",b.local_declaration.name,b.local_alias);
 yes(id+" local private alias body",b.local_declaration.full_declaration.includes(":= "+b.alias));
 declaration(b.target_declaration,id+" target");
 declaration(b.local_declaration,id+" local");
 for(const [label,route] of [["binding",b.import_route],["target",b.target_import_route]]){
  for(let j=0;j+1<route.length;j++)yes(id+" "+label+" import "+j,nodeMap.get(route[j])?.imports.includes(route[j+1]));
 }
}
eq("private binding count",A.direct_private_helper_bindings.length,3);
eq("original witness count",A.witnesses.prior.length,105);
eq("current witness count",A.witnesses.current.length,105);
eq("whole witness names/types/order retained",A.witnesses.current,A.witnesses.prior);
eq("conditional Nat witnesses",A.witnesses.conditional_new_nat,["t66","r66","m67","n68new","u66","z67","p68next","x69"]);
eq("conditional actual cuts",A.witnesses.conditional_new_bits,[
 {witness:"A66",row:66,cut:8},{witness:"D66",row:66,cut:9},{witness:"B67",row:67,cut:9},{witness:"C68",row:68,cut:9},
 {witness:"F66",row:66,cut:10},{witness:"F67",row:67,cut:10},{witness:"F68",row:68,cut:10},{witness:"F69",row:69,cut:9}
]);
const ownMain=A.own_declarations.find(x=>x.qualified_name===A.caller.public_main);
const parentMain=A.retained_defining_contracts.find(x=>x.module.endsWith("SeventeenFutureActual")&&x.name==="caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile");
yes("whole original caller present",!!ownMain&&!!parentMain);
if(ownMain&&parentMain){
 eq("whole original caller public type retained after theorem rename",ownMain.full_type.replace(ownMain.name,"CALLER"),parentMain.full_type.replace(parentMain.name,"CALLER"));
 eq("API caller whole body exact",A.caller.whole_main,ownMain);
 yes("unchanged original assumptions literal",ownMain.full_type.includes(A.caller.unchanged_assumptions));
}
const actual=A.subjects[1].full_source;
for(const b of A.witnesses.conditional_new_bits){
 yes("own actual cut "+b.witness+" row/cut literal",new RegExp(b.witness+"\\.val=H rows base "+b.row+" "+b.cut).test(actual));
}
const projection=new Map(A.canonical_registry_projection.map(x=>[x.module,x]));
eq("accepted projection uniqueness",projection.size,529);
for(const p of A.canonical_registry_projection)eq("accepted row literal "+p.module,p,regMap.get(p.module));
let project=0,sdk=0;const statuses={},edges=[];
for(const n of A.current_boundary.nodes){
 statuses[n.status]=(statuses[n.status]??0)+1;
 if(n.status==="ACCEPTED1038_RESTORE_ONLY"){
  eq("accepted boundary source "+n.module,n.source,regMap.get(n.module)?.source);
  eq("accepted boundary imports "+n.module,n.imports,regMap.get(n.module)?.imports);
  yes("accepted boundary projection "+n.module,projection.has(n.module));
 }else{
  yes("pending source not consumed "+n.module,!consumed.has(n.source.git_blob));
  yes("pending source not accepted "+n.module,!regMap.has(n.module));
  const selected=selMap.get(n.module);
  if(n.status.includes("OUTSIDE_NATIVE60"))yes("outside60 status exact "+n.module,!selected);
  else{
   yes("pending prerequisite selected60 "+n.module,!!selected);
   eq("pending prerequisite current60 source "+n.module,n.source,selected?.source);
   eq("pending prerequisite current60 imports "+n.module,n.imports,selected?.imports);
  }
  if(n.status==="ORIGINAL59_EXPLICIT_UNINVOKED_PENDING"){
   const d=dispositions.get(n.original59_index);
   eq("original59 explicit-uninvoked module "+n.module,d?.module,n.module);
   eq("original59 explicit-uninvoked source "+n.module,d?.source,n.source);
   eq("original59 explicit-uninvoked classification "+n.module,d?.classification,"EXPLICIT_UNINVOKED");
  }
 }
 for(const m of n.imports){
  if(m.startsWith("P196.")){project++;yes("project import present "+n.module+" -> "+m,nodeMap.has(m));edges.push({from:n.module,to:m,kind:"project"});}
  else{sdk++;yes("SDK import is Lean/Std "+n.module+" -> "+m,/^(Lean|Std|Init)(\.|$)/.test(m));edges.push({from:n.module,to:m,kind:"sdk"});}
 }
}
eq("complete edge table",A.current_boundary.edges.map(x=>JSON.stringify(x)).sort(),edges.map(x=>JSON.stringify(x)).sort());
eq("project edge total",project,1198);eq("SDK edge total",sdk,31);
eq("status partition",statuses,A.counts.statuses);
eq("boundary status counts",statuses,A.current_boundary.counts.statuses);
const seen=new Set(),active=new Set(),cycles=[];
function visit(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;seen.add(m);active.add(m);for(const i of nodeMap.get(m)?.imports??[])if(i.startsWith("P196."))visit(i);active.delete(m);}
A.subjects.forEach(s=>visit(s.module));
eq("complete own reachable cone",[...seen].sort(),A.current_boundary.reachable_from_own);
eq("no import cycles",cycles,[]);
eq("all nodes reachable",seen.size,nodeMap.size);
eq("author missing[]",A.current_boundary.missing,[]);eq("author cycles[]",A.current_boundary.cycles,[]);
for(const b of A.fresh_repair_bindings){
 const d=dispositions.get(b.original59_index),n=nodeMap.get(b.module),s=selMap.get(b.module);
 eq("repair original module "+b.original59_index,d?.module,b.module);
 eq("repair original source "+b.original59_index,d?.source,b.historical_source);
 eq("repair original rejected "+b.original59_index,d?.raw_status,"REJECTED");
 yes("repair historical consumed "+b.original59_index,consumed.has(b.historical_source.git_blob));
 yes("repair new source fresh "+b.original59_index,!consumed.has(b.current_source.git_blob));
 eq("repair graph current source "+b.original59_index,n?.source,b.current_source);
 eq("repair selection current source "+b.original59_index,s?.source,b.current_source);
 eq("repair complete source body "+b.original59_index,sourceMap.get(b.module)?.source,b.current_source);
 yes("repair exact peer identity present "+b.original59_index,!!b.closed_source_peer.git_blob);
}
eq("five repaired suppliers",A.fresh_repair_bindings.length,5);
eq("retained parent peer exact raw",A.parents.independent_peer_index_body,P);
eq("retained parent peer identity",A.parents.independent_peer_index,textPin(raws.parentPeer));
eq("retained parent review identity",A.parents.independent_peer_review,textPin(JSON.stringify(A.parents.independent_peer_review_body,null,2)+"\n"));
eq("no source execution declared",A.execution,{lean:false,native:false,source_evaluation:false,finite_classifier:false,numerical_query:false,provider_replay:false,ref_mutation:false});
return {schema:"P196_SOURCE67_EIGHT_EXCLUSION_INDEPENDENT_STATIC_CHECKS_V1",scope:"TEXT_HASH_JSON_AND_SOURCE_GRAPH_ONLY",rows,count:rows.length,passed:rows.filter(x=>x.ok).length,failed:rows.filter(x=>!x.ok).length,execution:{reviewed_source:false,lean:false,finite_evaluation:false,provider_replay:false,native:false}};
}

function reviewSource67EightAttachments(A,equal){
 const out=[];const check=(id,a,b)=>out.push({id,ok:equal(a,b),...(!equal(a,b)?{actual:a,expected:b}:{})});
 const decl=n=>A.own_declarations.find(x=>x.name===n);
 const profile=decl("OriginalProfile"),main=A.caller.whole_main;
 const header=profile.full_type.split(" : Prop where")[0];
 const binders=[...header.matchAll(/\(([^()]+) : (Fin \d+|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).filter(x=>!["width","base"].includes(x)).map(name=>({name,type:m[2]})));
 check("source-extracted 105 structure binders",binders,A.witnesses.current);
 const existential=[...main.full_type.matchAll(/∃ ([A-Za-z0-9_ ]+) : (Fin \d+|Nat),/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
 check("source-extracted 105 public witnesses",existential,A.witnesses.current);
 const names=A.witnesses.current.map(x=>x.name).join(" ");
 check("entire parent retained with identical105 arguments",profile.full_declaration.includes("prior : Terminal69EightSeventhSeventeenFuture.OriginalProfile width rows base "+names),true);
 check("same105 public profile application",main.full_type.includes("OriginalProfile width rows base "+names),true);
 const original=decl("profile_original").full_declaration;
 check("entire old profile assigned",original.includes("prior := old"),true);
 check("parent Future exact public supplier",main.full_declaration.includes("Terminal69EightSeventhSeventeenFuture.caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile"),true);
 const ninth=decl("NinthProfile").full_declaration,tenth=decl("TenthProfile").full_declaration;
 const expectedNinth=[
 "width_nine : 9≤width","width_ten : 10≤width","source66_values : p66=1 ∨ p66=10",
 "low_source67 : H rows base 67 8=0","high69eight : H rows base 69 8=1",
 "link66seven : H rows base 66 7=(t66+A66.val)/10","link66eight : A66.val=(r66+D66.val)/10",
 "link67eight : (m67+B67.val)/10=0","link68eight : H rows base 68 8=(n68+C68.val)/10",
 "selected : m67=7 ∧ B67.val=1 ∧ n68=15 ∧ (Q rows base 69).getD 7 0=14",
 "earlier66 : r66=0 ∨ (t66=16 ∧ r66=9 ∧ D66.val=1)"
 ];
 for(const x of expectedNinth)check("Ninth exact field "+x.split(" :")[0],ninth.includes(x),true);
 for(const x of [
 "prior : NinthProfile width rows base p66 t66 r66 m67 n68 A66 D66 B67 C68",
 "link66 : D66.val=(u66+F66.val)/10","link67 : (z67+F67.val)/10=1",
 "link68 : C68.val=(p68+F68.val)/10","link69 : (x69+F69.val)/10=1",
 "upper67 : z67≤10","values68 : p68=0 ∨ p68=1 ∨ p68=9","upper69 : x69≤7"
 ])check("Tenth exact field "+x.split(" :")[0],tenth.includes(x),true);
 for(const [name,body,t,r,k,bit] of [
 ["Ninth66eight",ninth,66,67,8,"A66"],["Ninth66nine",ninth,66,67,9,"D66"],
 ["Ninth67nine",ninth,67,68,9,"B67"],["Ninth68move",ninth,68,69,9,"C68"],
 ["Tenth66",tenth,66,67,10,"F66"],["Tenth67",tenth,67,68,10,"F67"],
 ["Tenth68move",tenth,68,69,10,"F68"],["Tenth69",tenth,69,70,9,"F69"]]){
  const crop=t===68?k-1:k;
  check("exact forward crop "+name,body.includes("(Q rows base "+r+").take "+crop+"=\n    (step "+t+" ((Q rows base "+t+").take "+k+") "+bit+".val).take "+crop),true);
 }
 const nproof=decl("profile_ninth_columns").full_declaration;
 check("width10 proved internally",nproof.includes("have hw10 : 10≤width"),true);
 check("width10 uses accepted scalar tail",nproof.includes("caps_scalar_tail"),true);
 check("width10 scalar67 disjoint supplier",nproof.includes("scalar67_seven_disjoint"),true);
 const finish=decl("actual_columns_impossible").full_declaration;
 check("actual contradiction consumes retained scalar theorem",finish.includes("tenth_columns_impossible"),true);
 check("final source endpoint no extra original caller assumption",profile.full_declaration.includes("source67_not_eight : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0≠8"),true);
 check("surviving source67 value",profile.full_declaration.includes("source67_three : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0=3"),true);
 check("surviving cut67 value",profile.full_declaration.includes("source67_cut_one : (Q rows base 69).getD 6 0=8 → H rows base 67 8=1"),true);
 check("surviving source68 value",profile.full_declaration.includes("source68_eight : (Q rows base 69).getD 6 0=8 → (Q rows base 68).getD 7 0=8"),true);
 check("surviving cut68 value",profile.full_declaration.includes("source68_cut_zero : (Q rows base 69).getD 6 0=8 → H rows base 68 7=0"),true);
 return {schema:"P196_SOURCE67_EIGHT_ATTACHMENT_STATIC_COMPARISONS_V1",rows:out,count:out.length,failed:out.filter(x=>!x.ok).length};
}
