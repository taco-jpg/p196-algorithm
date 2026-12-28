function review(args,U) {
"use strict";
const checks=[],details={},docs=args.documents;
const eq=(a,b)=>U.eq(a,b),norm=s=>s.replace(/\s+/g," ").trim();
const check=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
const identity=(pin,raw)=>typeof raw==="string"&&U.git(raw)===(pin.blob??pin.blob_sha)&&U.bytes(raw)===pin.bytes&&U.sha256(raw)===pin.sha256;
const samePin=(a,b)=>a&&b&&(a.blob??a.blob_sha)===(b.blob??b.blob_sha)&&a.bytes===b.bytes&&a.sha256===b.sha256;
const occurs=(s,t)=>t?s.split(t).length-1:0;
const imports=s=>[...s.matchAll(/^import ([\w.]+)\s*$/gm)].map(x=>x[1]);
const edgePair=e=>Array.isArray(e)?e:[e.from,e.to];
const sortedEdges=es=>es.map(edgePair).map(e=>e.join(" -> ")).sort();
const clone=x=>JSON.parse(JSON.stringify(x));
const G=JSON.parse(docs.generic_contract.raw),O=JSON.parse(docs.older_contract.raw),F=JSON.parse(docs.family_contract.raw);
const B=JSON.parse(docs.base_contract.raw),P=JSON.parse(docs.parent_contract.raw),peer=JSON.parse(docs.parent_peer.raw);
const ready=JSON.parse(docs.historical_ready.raw),saved=JSON.parse(docs.preservation.raw);
const subjects=[["generic",G],["older",O],["family",F]];
for(const[name,d]of Object.entries(docs))check("ordinary whole input identity: "+name,identity(d.pin,d.raw),d.pin);
const rawByBlob=new Map(),add=raw=>{if(typeof raw==="string")rawByBlob.set(U.git(raw),raw);};
for(const d of Object.values(docs))add(d.raw);
for(const[,D]of subjects){
 for(const r of D.complete_source_context)add(r.complete_text);
 add(D.complete_source);add(D.complete_audit);add(D.construction.complete_builder_source);
 add(U.canonical(D.conservation.complete));add(D.paper_argument.complete_text);
 for(const m of D.modules??[]){add(m.complete_source);add(m.complete_audit);}
}
add(G.conservation.complete.complete_R0_source);
add(F.conservation.complete.prepublication_author_correction.complete_R0);
const modules=[
 {label:"three-eleven-seventeen",module:G.module,source:G.source,audit:G.audit,text:G.complete_source,auditText:G.complete_audit,interfaces:G.public_interfaces},
 {label:"C0 older consumer",module:O.module,source:O.source,audit:O.audit,text:O.complete_source,auditText:O.complete_audit,interfaces:O.public_interfaces},
 ...F.modules.map(m=>({label:m.module,module:m.module,source:m.source,audit:m.audit,text:m.complete_source,auditText:m.complete_audit,interfaces:[m.public_interface]}))
];
function headerArgs(header){
 const body=header.replace(/^(?:theorem\s+\w+|example)\s*/,""),out=[];
 let depth=0,start=-1;
 for(let i=0;i<body.length;i++){const c=body[i];if(c===":"&&depth===0)break;
 if(c==="("){if(depth===0)start=i+1;depth++;}
 if(c===")"){depth--;if(depth===0){const seg=body.slice(start,i),j=seg.indexOf(":");if(j>=0)out.push(...seg.slice(0,j).trim().split(/\s+/));}}}
 return out;
}
for(const m of modules){
 check("complete source/audit identities: "+m.label,identity(m.source,m.text)&&identity(m.audit,m.auditText),{source:m.source,audit:m.audit});
 check("strict source surface: "+m.label,imports(m.auditText).length===1&&imports(m.auditText)[0]===m.module&&m.text.includes("set_option autoImplicit false")&&m.text.includes("set_option Elab.async false")&&m.auditText.includes("set_option autoImplicit false")&&m.auditText.includes("set_option Elab.async false")&&!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|maxHeartbeats|maxRecDepth)\b/.test(m.text),{imports:imports(m.text),public_theorems:[...m.text.matchAll(/^theorem (\w+)/gm)].map(x=>x[1])});
 check("exact endpoint inventory: "+m.label,eq([...m.text.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),m.interfaces.map(x=>x.name.split(".").pop()))&&m.interfaces.length===[...m.auditText.matchAll(/^example\b/gm)].length,m.interfaces.map(x=>({name:x.name,inputs:x.explicit_inputs})));
 for(const I of m.interfaces){
  const short=I.name.split(".").pop(),sType=I.complete_source_header.replace(new RegExp("^theorem "+short+"\\b"),"example"),app=I.name+(I.ordered_arguments.length?" "+I.ordered_arguments.join(" "):"");
  check("full typed interface and ordered application: "+short,occurs(m.text,I.complete_source_header+" := by")===1&&occurs(m.auditText,I.complete_audit_header+" := by")===1&&norm(sType)===norm(I.complete_audit_header)&&eq(headerArgs(I.complete_source_header),I.ordered_arguments)&&I.explicit_inputs===I.ordered_arguments.length&&occurs(norm(m.auditText),"exact "+app+" #check "+I.name)===1,{inputs:I.explicit_inputs,ordered_arguments:I.ordered_arguments,complete_source_header:I.complete_source_header});
  check("qualified check and axiom queries: "+short,m.auditText.split("\n").filter(x=>x.trim()==="#check "+I.name).length===1&&m.auditText.split("\n").filter(x=>x.trim()==="#print axioms "+I.name).length===1,I.name);
 }
}
for(const[label,D]of subjects){
 const records=D.complete_source_context,names=records.map(r=>r.module),nameSet=new Set(names),literal=[],external=[];
 for(const r of records)for(const imp of imports(r.complete_text))(nameSet.has(imp)?literal:external).push([r.module,imp]);
 check("all whole source records and direct imports: "+label,new Set(names).size===names.length&&records.every(r=>identity(r.pin,r.complete_text)&&eq(imports(r.complete_text),r.direct_imports)),{nodes:names.length});
 check("exact closed import graph and dependency order: "+label,eq(sortedEdges(literal),sortedEdges(D.literal_import_graph))&&eq(sortedEdges(external),sortedEdges(D.external_import_edges))&&external.every(e=>e[1]==="Std")&&eq([...D.dependency_first_order].sort(),[...names].sort())&&literal.every(([from,to])=>D.dependency_first_order.indexOf(to)<D.dependency_first_order.indexOf(from)),{nodes:names.length,project_edges:literal.length,external_edges:external,order:D.dependency_first_order});
 check("complete called public headers in exact selected sources: "+label,D.complete_called_public_interfaces.every(a=>{const raw=a.source?rawByBlob.get(a.source.blob??a.source.blob_sha):records.find(r=>r.module===a.module)?.complete_text;return typeof raw==="string"&&raw.includes(a.complete_header??a.header);}),D.complete_called_public_interfaces.map(a=>({name:a.name,source:a.source})));
 const defs=D.exact_imported_definitions??D.complete_imported_definitions;
 check("exact imported definitions in selected source context: "+label,defs.every(d=>records.some(r=>r.complete_text.includes(d.complete_definition))),defs.map(d=>d.name));
 const ownDefs=D.complete_public_definitions??D.new_definitions;
 check("complete new definitions remain literal: "+label,ownDefs.every(d=>{const t=typeof d==="string"?d:(d.complete_definition??d.definition??d.text);return modules.some(m=>m.text.includes(t));}),ownDefs.map(d=>typeof d==="string"?d.match(/^def (\w+)/)?.[1]:d.name));
 check("explicit source-only and zero-action boundary: "+label,D.native.status==="NOT_RUN"&&D.native.strict_compile===false&&D.native.official_replay===false&&D.native.imported_audit===false&&D.independent_review===null&&Object.values(D.actions).every(x=>x===0),{native:D.native,actions:D.actions});
 check("embedded construction support identities: "+label,identity(D.construction.builder,D.construction.complete_builder_source)&&identity(D.conservation.pin,U.canonical(D.conservation.complete))&&identity(D.paper_argument.pin,D.paper_argument.complete_text),{builder:D.construction.builder,conservation:D.conservation.pin,argument:D.paper_argument.pin});
}
check("generic minimal5/5 and full7+10+0 scope",G.complete_source_context.length===5&&G.literal_import_graph.length===5&&eq(G.public_interfaces.map(x=>x.explicit_inputs),[7,10,0]),G.scope);
check("older full19+22 scope",O.complete_source_context.length===20&&O.literal_import_graph.length===32&&eq(O.public_interfaces.map(x=>x.explicit_inputs),[19,22]),O.scope);
check("family full12+22 and generic4/4 scope",F.complete_source_context.length===22&&F.literal_import_graph.length===36&&F.generic_minimal_source_context.length===4&&F.generic_literal_import_graph.length===4&&eq(F.public_interfaces.map(x=>x.explicit_inputs),[12,22]),F.scope);
const gc=G.conservation.complete,oc=O.conservation.complete,fc=F.conservation.complete;
function replaceOne(text,before,after){if(occurs(text,before)!==1)throw Error("nonunique source span");return text.replace(before,after);}
function inverse(scaffold,ops,target){let s=scaffold;for(const op of ops)s=replaceOne(s,op.before,op.after);let r=target;for(const op of [...ops].reverse())r=replaceOne(r,op.after,op.before);return s===target&&r===scaffold;}
check("generic implication R1 unique forward/inverse and outside",inverse(gc.complete_R0_source,[gc.one_span],G.complete_source)&&U.bytes(G.complete_source.replace(gc.one_span.after,""))===gc.outside.bytes&&U.sha256(G.complete_source.replace(gc.one_span.after,""))===gc.outside.sha256&&gc.complete_R0_source.replace(gc.one_span.before,"")===G.complete_source.replace(gc.one_span.after,""),{operation:gc.one_span,outside:gc.outside});
check("generic complete R0/selected/audit identities",identity(gc.R0,gc.complete_R0_source)&&identity(gc.selected,G.complete_source)&&identity(gc.unchanged_audit,G.complete_audit),{R0:gc.R0,selected:gc.selected,audit:gc.unchanged_audit});
check("two accepted private scalar spans copied literally",gc.literal_private_scalar_provenance.length===2&&gc.literal_private_scalar_provenance.every(p=>G.complete_source.includes(p.complete_text)&&rawByBlob.get(p.source.blob).includes(p.complete_text)&&U.bytes(p.complete_text)===p.bytes&&U.sha256(p.complete_text)===p.sha256),gc.literal_private_scalar_provenance.map(p=>({name:p.name,source:p.source,bytes:p.bytes,sha256:p.sha256})));
check("generic old three records and two exact context additions invert",eq(G.complete_source_context.slice(0,3),gc.base_original_context)&&eq(G.complete_source_context.slice(3),gc.context_additions)&&eq(gc.base_original_context,B.complete_source_context.filter(r=>r.module!==B.module)),{retained:3,appended:2});
check("older four additive source operations and complete inverse",oc.source_construction.operations.length===4&&inverse(oc.source_construction.scaffold,oc.source_construction.operations,O.complete_source),{operations:4,scaffold_sha256:U.sha256(oc.source_construction.scaffold)});
check("older complete parent source/audit retained",oc.complete_parent_source===P.complete_source&&oc.complete_parent_audit===P.complete_audit&&identity(oc.parent_source,P.complete_source)&&identity(oc.parent_audit,P.complete_audit),{source:oc.parent_source,audit:oc.parent_audit});
check("older whole17 records plus3 additions and edges invert",eq(oc.complete_parent_context,P.complete_source_context)&&eq(O.complete_source_context.slice(0,17),P.complete_source_context)&&eq(O.complete_source_context.slice(17),oc.context_appends)&&eq(sortedEdges(oc.complete_parent_edges),sortedEdges(P.literal_import_graph))&&eq(sortedEdges(O.literal_import_graph),sortedEdges([...oc.complete_parent_edges,...oc.appended_edges])),{old_nodes:17,new_nodes:20,old_edges:P.literal_import_graph.length,new_edges:O.literal_import_graph.length});
check("older donor context joins without original-record replacement",G.complete_source_context.every(r=>eq(r,O.complete_source_context.find(s=>s.module===r.module))),{donor:docs.generic_contract.pin,overlaps:oc.overlapping_source_identities});
check("family additive5/2 source operations and whole inverses",fc.source_constructions.length===2&&fc.source_constructions.every((c,i)=>c.operations.length===[5,2][i]&&inverse(c.scaffold,c.operations,F.modules[i].complete_source)&&c.complete_source===F.modules[i].complete_source&&c.complete_audit===F.modules[i].complete_audit),fc.source_constructions.map(c=>({module:c.module,operations:c.operations.length,scaffold_sha256:U.sha256(c.scaffold)})));
const pc=fc.prepublication_author_correction;
check("family prepublication parity-projection correction exact",identity(pc.R0,pc.complete_R0)&&identity(pc.selected,pc.complete_selected)&&pc.complete_selected===F.modules[0].complete_source&&inverse(pc.complete_R0,[pc.operation],pc.complete_selected)&&pc.complete_R0.replace(pc.operation.before,"")===pc.complete_selected.replace(pc.operation.after,"")&&U.bytes(pc.complete_selected.replace(pc.operation.after,""))===pc.outside.bytes&&U.sha256(pc.complete_selected.replace(pc.operation.after,""))===pc.outside.sha256,{operation:pc.operation,outside:pc.outside,reason:pc.reason});
check("family whole20 parent records plus2 additions and edges invert",eq(fc.complete_parent_context,O.complete_source_context)&&eq(F.complete_source_context.slice(0,20),O.complete_source_context)&&eq(F.complete_source_context.slice(20),fc.context_appends)&&eq(sortedEdges(fc.complete_parent_edges),sortedEdges(O.literal_import_graph))&&eq(sortedEdges(F.literal_import_graph),sortedEdges([...fc.complete_parent_edges,...fc.appended_edges])),{old_nodes:20,new_nodes:22,old_edges:32,new_edges:36});
check("family generic basis exactly original3 plus new source",eq(F.generic_minimal_source_context.slice(0,3),gc.base_original_context)&&identity(F.generic_minimal_source_context[3].pin,F.modules[0].complete_source),F.generic_minimal_source_context.map(r=>({module:r.module,pin:r.pin})));
check("historical original230 basis and exact accepted head-one descriptor",ready.modules.length===230&&ready.selected_module_count===230&&ready.original_current_accepted_total===331&&eq(G.original_context.complete_original_descriptors.slice(0,3),B.original_context.complete_original_descriptors)&&eq(G.original_context.complete_original_descriptors[3],ready.modules.find(r=>r.module==="P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"))&&G.original_context.registered_pool===331&&G.original_context.new_original_rows.length===0&&G.original_context.new_original_admissions===0&&G.original_context.new_object_acquisitions===0,{historical_READY:docs.historical_ready.pin,original_count:4,registered_pool_historical:331,scope:"Reuse only; no current global admission claim or object acquisition."});
check("whole original context and unresolved extended911 custody retained",eq(O.original_context.whole_parent_context,P.original_context)&&eq(O.original_context.accepted_head_one_context,G.original_context)&&eq(F.original_context,O.original_context)&&eq(O.extended911_historical_native_boundary,P.extended911_historical_native_boundary)&&eq(F.extended911_historical_native_boundary,O.extended911_historical_native_boundary),{extended911:O.extended911_historical_native_boundary.extended_supplier_native_custody,no_current_promotion:true});
check("prior external PI61 authority joined without re-review",peer.genuine_independent===true&&peer.all_checks_pass===true&&samePin(O.authorities.completed_parent_PI61,docs.parent_peer.pin)&&samePin(O.logical_parent,docs.parent_contract.pin)&&samePin(O.generic_donor,docs.generic_contract.pin)&&samePin(F.logical_parent,docs.older_contract.pin),{peer:docs.parent_peer.pin,parent:docs.parent_contract.pin});
const g=norm(G.complete_source),o=norm(O.complete_source),f=norm(F.modules[0].complete_source),c=norm(F.modules[1].complete_source);
check("generic caller preservation and disjoint row constructors",g.includes("refine ⟨haT, ts, prefixS, haS, sourceFitFive, targetFitSix, ?_⟩")&&g.includes("exact Or.inl ⟨nongrowing, sameWidth, prefixT, lowOne, lowTwo, lowThree, first.2.1, second.2.1, third.2.1⟩")&&g.includes("exact Or.inr ⟨growing, nextWidthEq, prefixT, first.2, lowTwo, lowThree, highOneBit, highTwoBit, highThreeBit, third.2.2.1, third.2.2.2⟩")&&g.includes("exact ⟨haU, ut, data, growing⟩"),{incoming_fields:7,nongrowing_fields:9,growing_fields:11,only_older_NG_removed:true});
check("same-edge accepted head-one call excludes only [1,15,18]",g.includes("physical_step_admissible u t LU LT haU ut")&&g.includes("one_head_second_le_ten u LU haU fitU head")&&g.includes("(ut.2 1 (by omega)).symm.trans prefixT.2.2.1"),{same_edge:"u -> t",required_input_fit:2,head:1,second:15,bound:10});
check("older full19 exact parent projection and SAME t/s call",o.includes("refine ⟨haT, ts, data, ?_⟩")&&o.includes("((data.2 bitZero).2.2 zeroC).2")&&o.includes("exact physical_three_eleven_seventeen_incoming t s LT LS haT ts prefixS"),{guards:["carry u (LU - 2) = 0","carry q (LQ - 1) = 0"],retained_source_row_prefix_field:7});
check("older full22 exact preserved parent and SAME z/t/s call",o.includes("refine ⟨haZ, zt, older, ?_⟩")&&o.includes("physical_three_eleven_seventeen_with_older z t s LZ LT LS haZ zt ts incoming.2.2.1"),{whole_older_record_retained:true,added_canonical_choices:0});
check("family full12 retains all19 fields and all correlations",f.includes("exact ⟨haZ, zt, bitA, bitB, related, prefixT, haT, third.1, nongrowing, sameWidth, prefixZ, lowOne, lowTwo, lowThree, highOne, highTwo, third.2.2.2, fitZSix, by omega⟩")&&f.includes("thirdFacts.coefficient_le bitA bitB highThreeBit related thirdHigh emissionTwo"),{fields:19,related_condition:"A <= B",both_B_cases:true});
check("family consumer reuses exact same edge and inherited relation",c.includes("refine ⟨older, ?_⟩")&&c.includes("(older.2.2.2 bitZero zeroC).2.2.2")&&c.includes("bitA, bitB, _bitC, related, _zeroRelation")&&c.includes("physical_twelve_eight_nine_eighteen_incoming z t LZ LT (carry t (LT - 1)) (carry t (LT - 2)) haZ zt bitA bitB related prefixT")&&c.includes("exact ⟨refined, fixedPrefix, zeroA⟩"),{same_edge:"z -> t",whole_parent_retained:true,no_extra_premise:true});
check("generic and family fitted indices and coefficient projections",[G.complete_source,F.modules[0].complete_source].every(s=>s.includes(" - 1 - 1 = ")&&s.includes(" - 1 - 2 = ")&&!/carry_bounded[^\n]*ha[A-Za-z]*\.1/.test(s))&&f.includes("have fitZFive : 5 ≤ LZ")&&f.includes("have thirdZ := third.2.1"),{all_high_indices_defined_from_same_width:true,parity_projection_explicit:true});
const q=x=>Math.floor(x/10),mod=x=>x%10,bits=[0,1],ng1=[],ng2=[],ng3=[],gh=[],gs=[],gt=[],fs=[],ft=[];
for(let X=0;X<=18;X++)for(const H of bits){
 if(q(X+H)===0&&mod(X)+mod(X+H)===3)ng1.push([X,H,q(X)]);
 if(q(X+H)===1&&mod(X)+mod(X+H)===11)ng2.push([X,H,q(X)]);
 if(q(X+H)===1&&mod(X+1)+mod(X+H)===17)ng3.push([X,H,q(X+1)]);
 if(q(X+H)===1&&3+10*q(X)===X+1)gh.push([X,H,q(X)]);
 for(const A of bits){
  if(q(X+H)===A&&mod(X+1)+mod(12+A)===11)gs.push({X,A,B:H,low:q(X+1)});
  if(q(X+H)===0&&8+9*A===mod(X)+mod(X+H))fs.push({X,A,H,low:q(X)});
  for(const B of bits){
   if(q(X+H)===B&&17===mod(X+A)+mod(8+9*A+B))gt.push({X,A,B,C:H,low:q(X+A)});
   if(A<=B&&q(X+H)===A&&9+9*B===mod(X)+mod(X+H))ft.push({X,A,B,H,low:q(X)});
  }
 }
}
check("new nongrowing scalar consequences independently enumerated",eq(ng1,[[1,1,0]])&&eq(ng2,[[15,1,1]])&&eq(ng3,[[18,0,1]]),{first:ng1,second:ng2,third:ng3,scope:"Bounded scalar corroboration, not Lean execution."});
check("new growing head/second consequences independently enumerated",gh.length===2&&gh.every(([X,H,K])=>X===12&&K===1)&&gs.length===4&&gs.every(r=>r.X===8+9*r.A&&r.low===r.A),{head:gh,second:gs});
check("new growing third preserves all five correlated rows",gt.length===5&&gt.every(r=>r.X===9+9*r.B&&r.low===r.B&&r.A<=r.B&&(r.B!==0||r.C===0))&&eq(gt.map(r=>[r.X,r.A,r.B,r.C,r.low]).sort(),saved.complete_rows.G.third.map(r=>[r.X,r.A,r.B,r.C,r.low]).sort()),{rows:gt,unsupported_second8_restriction_rejected:saved.unsupported_second8_restriction_rejected});
check("new family head/second/third scalar consequences",Array.from({length:19},(_,X)=>X).every(X=>12+10*q(X)!==X+1)&&fs.length===2&&fs.every(r=>r.X===4+4*r.A&&r.low===0&&r.H===r.A)&&ft.length===2&&ft.every(r=>r.A===0&&r.X===4+5*r.B&&r.low===0&&r.H+r.B===1),{second:fs,third:ft});
const essential={X:14,A:1,B:0,H:1};
check("A<=B is necessary and explicitly retained",q(essential.X+essential.H)===essential.A&&9+9*essential.B===mod(essential.X)+mod(essential.X+essential.H)&&essential.A>essential.B&&F.modules[0].complete_source.includes("(_related : A ≤ B)")&&F.modules[0].complete_source.includes("(related : A ≤ B)"),{counterexample_without_relation:essential,claim:"Not a counterexample to the selected theorem."});
const p=[12,17,18,18,17,12],carries=[0];for(const x of p)carries.push(q(x+carries[carries.length-1]));
const digits=p.map((x,i)=>mod(x+carries[i])).concat([carries[p.length]]),target=digits.map((x,i)=>x+digits[digits.length-1-i]);
const admissible=word=>word.length>0&&word[0]>0&&word.every((x,i)=>x<=18&&x===word[word.length-1-i]&&(i!==word.length-1-i||x%2===0));
check("closed physical witness independently recomputed",admissible(p)&&admissible(target)&&eq(target,[3,11,17,18,17,11,3])&&eq(carries,[0,1,1,1,1,1,1])&&eq(saved.complete_rows.counterexample.source,p)&&eq(saved.complete_rows.counterexample.target,target)&&G.complete_source.includes("theorem second_seventeen_growing_witness"),{source:p,carries,extended_digits:digits,target,scope:"Closed finite definition evaluation only; no actual196 occurrence or native acceptance."});
check("width-five parity exclusions cover both family B cases",bits.every(B=>(B===0?9+9*B:4+5*B)===9)&&f.includes("haT.2.2.2.2 2 (by omega) (by omega)")&&f.includes("haZ.2.2.2.2 2 (by omega) (by omega)")&&g.includes("haS.2.2.2.2 2 (by omega) (by omega)"),{generic_target_width5_center:17,family_B0_target_center:9,family_B1_source_center:9});
details.scalars={ng1,ng2,ng3,gh,gs,gt,fs,ft,essential_relation:essential};details.counterexample={source:p,carries,extended_digits:digits,target};details.author_reproductions=[];
for(const[label,D]of subjects){
 const R=JSON.parse(docs[label+"_recipe"].raw),A={...clone(R.named_arguments),documents:{}};
 for(const[n,pin]of Object.entries(R.named_arguments.documents)){const raw=rawByBlob.get(pin.blob);if(raw===undefined)throw Error("missing construction input "+label+"/"+n);A.documents[n]={pin,raw};}
 A.builder_pin=D.construction.builder;A.recipe_pin=docs[label+"_recipe"].pin;A.builder_source=R.complete_builder_source;
 const output=eval("("+R.complete_builder_source+")")(A,U),files=output.files.map(x=>({name:x.name,pin:x.pin,exact:rawByBlob.get(x.pin.blob)===x.raw}));
 check("separate author constructor reproduction: "+label,output.checks.length==={generic:100,older:139,family:176}[label]&&output.checks.every(x=>x.pass)&&files.every(x=>x.exact)&&output.files.some(x=>x.raw===docs[label+"_contract"].raw),{author_checks:output.checks.length,files,credit:"Author construction only; not independent proof-review credit."});
 details.author_reproductions.push({subject:label,checks:output.checks.length,files});
}
return{schema:"p196.pi.c248.czero-three-contract-independent-review.execution.v1",reviewer:"proof_inventory",subject_author:"verification_route",checks,check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),blocking_findings:checks.filter(x=>!x.pass),details,scope:{contracts:3,new_modules:4,public_endpoints:7,full_inputs:[7,10,0,19,22,12,22],total_explicit_inputs:92,graphs:[[5,5],[20,32],[22,36]],generic_family_graph:[4,4]},native:{status:"NOT_RUN",compile:false,replay:false,axioms_executed:false},actions:{native_processes:0,original_endpoint_calls:0,opaque_payload_reads:0,ref_changes:0}};
}