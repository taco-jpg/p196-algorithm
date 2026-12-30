function construct(I,U){
const checks=[];function ck(id,v,d=null){checks.push({id,pass:!!v,detail:d});if(!v)throw Error("Z5 author check: "+id);}
const enc=x=>JSON.stringify(x,null,2)+"\n";
const pin=(raw,path)=>({path,blob:U.git(raw),bytes:U.bytes(raw),sha256:U.sha256(raw)});
for(const[k,b]of Object.entries(I)){ck(k+":blob",U.git(b.raw)===b.pin.blob);ck(k+":bytes",U.bytes(b.raw)===b.pin.bytes);ck(k+":sha256",U.sha256(b.raw)===b.pin.sha256);}
const P=JSON.parse(I.parent_context.raw),B=JSON.parse(I.parent_source_API.raw),R=JSON.parse(I.future3_recovery.raw);
ck("parent179",P.scope.project_modules===179&&P.scope.reused_originals===163&&P.scope.unresolved_sources===16);
ck("parent-root",P.root==="P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneActualFutureReduced");
function decls(raw){const a=[],re=/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm;let m;while((m=re.exec(raw))){let e=raw.indexOf(":=",re.lastIndex),i=re.lastIndex,count=0,bs=[];if(e<0)throw Error("body absent");while(i<e){while(/\s/.test(raw[i]))i++;if(raw[i]!=="("&&raw[i]!=="{")break;const o=raw[i],c=o==="("?")":"}";let d=1,j=i+1;while(d&&j<e){if(raw[j]===o)d++;else if(raw[j]===c)d--;j++;}const x=raw.slice(i+1,j-1),k=x.indexOf(":");if(k<0)throw Error("binder colon absent");const ns=x.slice(0,k).trim().split(/\s+/);bs.push({names:ns,type:x.slice(k+1).trim(),explicit:o==="("});if(o==="(")count+=ns.length;i=j;}a.push({name:m[3],kind:m[2],private:!!m[1],start:m.index,header_end:e,complete_header:raw.slice(m.index,e).trimEnd(),explicit_inputs:count,binders:bs});}return a;}
const specs=[
["fifth_scalar","fifth_scalar_audit","P196.Direct196Nongrowth.COneTenFifteenZeroNineFifthScalar","fifth_scalar_peer"],
["fifth_source","fifth_audit","P196.Direct196Nongrowth.COneTenFifteenZeroNineFifth","fifth_peer"],
["sixth_source","sixth_audit","P196.Direct196Nongrowth.COneNineFirstSixthScalar","sixth_peer"],
["seventh_source","seventh_audit","P196.Direct196Nongrowth.COneNineFirstSeventhScalar","seventh_peer"],
["source","audit","P196.Direct196Nongrowth.COneNineFirstProfileExclusion",null]];
const modules=specs.map(([s,a,module,peer])=>{const ds=decls(I[s].raw),imports=[...I[s].raw.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]),qs=[...I[a].raw.matchAll(/^#print axioms ([^\s]+)/gm)].map(x=>({exact:x[0],name:x[1],source_declaration:x[1].split(".").at(-1)}));ck(module+":namespace",I[s].raw.includes("namespace "+module.slice(5)));ck(module+":query-owners",qs.every(q=>ds.some(d=>d.name===q.source_declaration&&!d.private&&d.kind==="theorem")));ck(module+":query-count",qs.length===ds.filter(d=>!d.private&&d.kind==="theorem").length);return{module,source:{pin:I[s].pin,raw:I[s].raw},audit:{pin:I[a].pin,raw:I[a].raw},imports,complete_declarations:ds,axiom_queries:qs,prior_source_review:peer?I[peer].pin:null,native_status:"SOURCE_ONLY_NATIVE_NOT_RUN",object:null};});
const selected=modules.at(-1),pub=selected.complete_declarations.filter(d=>!d.private&&d.kind==="theorem");
ck("full33-full28",U.eq(pub.map(x=>[x.name,x.explicit_inputs]),[["actual_c_one_nine_first_profile_impossible",33],["actual_c_one_nine_without_first_same_history",28]]));
ck("predicate27",selected.complete_declarations.find(d=>d.name==="COneActualNineWithoutFirstData").explicit_inputs===27);
ck("new-private-count",selected.complete_declarations.filter(d=>d.private).length===9);
ck("new-audit-examples",[...I.audit.raw.matchAll(/^example /gm)].length===2);
ck("new-audit-applications",pub.every(d=>I.audit.raw.includes("Direct196Nongrowth.COneNineFirstProfileExclusion."+d.name)));
ck("no-proof-shortcuts",!/(^|\n)\s*(axiom|sorry|admit)\b|native_decide|set_option\s+maxHeartbeats/.test(I.source.raw));
ck("same-parent-first-conjunct",I.source.raw.includes("COneActualNineFifthData\n    t LZ LW LV LU LS D E z w v u s r q p n m k h LR LQ LP LN LM LK LH ∧"));
ck("single-e-choice",I.source.raw.split("actual_ten_fifteen_zero_nine_eighteen_incoming (t - 2)").length===2);
ck("single-f-choice",I.source.raw.split("actual_five_seven_ten_nine_eight_incoming ((t - 2) - 1)").length===2);
ck("same-e-and-f-edges",I.source.raw.includes("⟨nextE.symm, fun i hi => (mapsE i hi).symm⟩")&&I.source.raw.includes("⟨nextF.symm, fun i hi => (mapsF i hi).symm⟩"));
ck("two-growing-scalar-calls",I.source.raw.split(":= growing_one_residue_two_four").length===3);
ck("sixth-scalar-single-call",I.source.raw.split(":= c_one_nine_first_sixth_scalar").length===2);
ck("seventh-scalar-single-call",I.source.raw.split("exact first_profile_seventh_impossible").length===2);
ck("public-future-port-helper",I.source.raw.includes("exact fifth_chain_reflected_one"));
ck("no-private-macro-access",!I.source.raw.includes("_private.")&&!I.source.raw.includes("macro "));
const supplierNames=["actual_ten_fifteen_zero_nine_eighteen_incoming","actual_five_seven_ten_nine_eight_incoming","fifth_chain_reflected_one","physical_c_one_future_fifth"];
const supplier_headers=[];
for(const name of supplierNames){const n=B.pending_sources.find(x=>x.complete_public_declarations.some(d=>d.name===name));ck("supplier:"+name,!!n);const d=n.complete_public_declarations.find(x=>x.name===name);ck("supplier-span:"+name,n.source.raw.slice(d.start,d.header_end).trimEnd()===d.complete_header.trimEnd());supplier_headers.push({name,module:n.module,source:n.source.pin,complete_declaration:d,complete_source_span:n.source.raw.slice(d.start,d.header_end),reused_review:n.reused_source_review});}
const UAPI=JSON.parse(I.upstream_API.raw),FAPI=JSON.parse(I.future_API.raw);
const owning_APIs={parent_source_API:I.parent_source_API.pin,upstream_API:I.upstream_API.pin,future_API:I.future_API.pin,complete_supplier_headers:supplier_headers,seven_older:FAPI.definitions.FourteenEighteenNineSeventeenSevenOlderData,earlier_and_folded_owner_records:UAPI.reused_owner_declarations};
ck("owning-seven-definition",typeof owning_APIs.seven_older.raw==="string");
ck("reused-owner-records-present",Array.isArray(owning_APIs.earlier_and_folded_owner_records));
const maps={
 first_fifth:{Z:"qZ 4 = 5",W:14,V:9,U:0,D:0,S:"carry u (LU-5)",far5W:1,far5V:1},
 sixth_scalar_values:["qZ 5","qW 5","qV 5","u 5","carry u (LU-5)","s 5","r 5","carry qZ (LZ-5)","carry qZ (LZ-6)","carry qW (LW-6)","carry qV (LV-6)","carry u (LU-6)","carry s (LS-5)","carry s (LS-6)","carry r (LR-6)"],
 sixth_consequence:{Z:9,W:15,V:11,U:4,S:9,far6Z:1,far6W:0,far6V:1,far6U:1},
 older_rows:[{row:"e",time:"(t-2)-1",target:"SAME z",prefix:[5,7,10,9],fifth:2,sixth:4,mode:0,width:"LE=LZ",low5:0,low6:0,far5:0,far6:1},{row:"f",time:"((t-2)-1)-1",target:"SAME e",prefix:"[14,2+9a,8+9b,1+9hF]",mode:1,width:"LF+1=LE",fifth:"1+9*far4F",sixth:"3+9*far5F",emitted_seventh_bound:13}],
 seventh_scalar_values:["qE 6","qZ 6","qW 6","qV 6","u 6","carry qE (LE-7)","carry qZ (LZ-7)","carry qW (LW-7)","carry qV (LV-7)","carry u (LU-7)"],
 seventh_edges:["e NG -> z","z G -> w","w NG -> v","v NG -> u"],original_guards:["carry qV LV=0","E=1","carry qV 2=1","wordPrefix qZ 4=[10,15,0,9]"],internal_selected_case:"qZ 4=5",new_public_caller_premises:0};
const api={schema:"P196_C384_Z5_COMPLETE_SOURCE_API_V1",author:"proof_inventory",status:"SOURCE_ONLY_NATIVE_NOT_RUN",module:selected.module,complete_modules:modules,owning_APIs,exact_same_history_join:maps,whole_parent_context:I.parent_context.pin,whole_parent_handoff:I.parent_handoff.pin,proof_scope:"New Z5 physical adapter only; supplied scalar and prior source authorities are reused without proof or review-program execution.",native_boundary:{G1:P.unresolved_original_boundary,future3_authority:I.future3_recovery.pin,future3_result:R.mathematical_result},independent_source_review:null,accepted_source_rebuilds:0,accepted_object_replays:0,native_executed:false};
const apiRaw=enc(api),apiPin=pin(apiRaw,"research/checkpoints/serotine94-ten-seventeen-six-20261224/contracts/c384-COneNineFirstProfileExclusion-complete-source-API.json");
const C=JSON.parse(I.parent_context.raw),oldNames=new Set(P.nodes.map(x=>x.module));
const newNodes=modules.map((m,i)=>({module:m.module,status:"SOURCE_ONLY_NATIVE_NOT_RUN",source:m.source.pin,audit:m.audit.pin,imports:m.imports,object:null,full_source_API_input:apiPin,source_API_selector:"/complete_modules/"+i,public_theorem_inputs:m.complete_declarations.filter(x=>!x.private&&x.kind==="theorem").map(x=>({name:x.name,explicit_inputs:x.explicit_inputs,complete_type:x.complete_header})),all_audit_queries:m.axiom_queries,reused_source_review:m.prior_source_review,depends_on_G1_unknown:i===1||i===4}));
for(const n of newNodes)ck("new-module:"+n.module,!oldNames.has(n.module));
C.schema="P196_C384_Z5_MINIMAL184_CONTEXT_V1";C.author="proof_inventory";C.status="AUTHOR_METADATA_COMPLETE_SOURCE_ONLY_NATIVE_PENDING";C.root=selected.module;
C.nodes.push(...newNodes);C.topological_order.push(...newNodes.map(x=>x.module));C.unresolved_topological_order.push(...newNodes.map(x=>x.module));
const all=new Set(C.nodes.map(x=>x.module));for(const n of newNodes)for(const im of n.imports){if(im==="Lean"||im==="Std")C.standard_import_edges.push({from:n.module,to:im});else{ck("new-import:"+n.module+"->"+im,all.has(im));C.project_import_edges.push({from:n.module,to:im});}}
C.scope={...P.scope,project_modules:184,unresolved_sources:21,other_source_only_modules:20,project_import_edges:C.project_import_edges.length,standard_import_edges:C.standard_import_edges.length,new_public_theorems:P.scope.new_public_theorems+newNodes.reduce((s,n)=>s+n.public_theorem_inputs.length,0),new_public_theorem_explicit_inputs:P.scope.new_public_theorem_explicit_inputs+newNodes.reduce((s,n)=>s+n.public_theorem_inputs.reduce((z,t)=>z+t.explicit_inputs,0),0),complete_audit_queries:P.scope.complete_audit_queries+newNodes.reduce((s,n)=>s+n.all_audit_queries.length,0)};
C.previous_complete_source_API=P.complete_source_API;C.complete_source_API=apiPin;C.previous_whole_context=I.parent_context.pin;C.new_complete_inputs=Object.fromEntries(Object.entries(I).map(([k,v])=>[k,v.pin]));
C.new_same_history_join=maps;C.new_reused_source_reviews=modules.filter(x=>x.prior_source_review).map(x=>({module:x.module,review:x.prior_source_review}));
C.current_native_status_overlays={authority:I.future3_recovery.pin,reported_result:R.mathematical_result,qualification:"Frozen179 node records remain literal. The later FutureFifthScalar timeout and two dependency skips are external status overlays, not source edits or mathematical refutations. No R1 replacement is selected in this frozen source package."};
C.native_qualification="The new Z5 adapter and its new scalar/physical dependencies are SOURCE_ONLY. G1 remains UNKNOWN_UNACCEPTED and must not restart. The selected FutureFifthScalar207dab has one closed compile timeout, no object/replay/audit; its two consumers were skipped. All original records and source-review qualifications are retained.";
ck("literal179-nodes",U.eq(C.nodes.slice(0,179),P.nodes));ck("literal163-original-selection",U.eq(C.original_topological_order,P.original_topological_order));
ck("literal-old-project-edges",U.eq(C.project_import_edges.slice(0,P.project_import_edges.length),P.project_import_edges));
ck("literal-old-standard-edges",U.eq(C.standard_import_edges.slice(0,P.standard_import_edges.length),P.standard_import_edges));
ck("scope184-269-12",C.nodes.length===184&&C.project_import_edges.length===269&&C.standard_import_edges.length===12);
ck("scope40-537-43",C.scope.new_public_theorems===40&&C.scope.new_public_theorem_explicit_inputs===537&&C.scope.complete_audit_queries===43);
const byName=new Map(C.nodes.map(x=>[x.module,x])),seen=new Set(),visiting=new Set();
function walk(n){if(n==="Lean"||n==="Std")return;if(seen.has(n))return;if(visiting.has(n))throw Error("cycle "+n);const v=byName.get(n);if(!v)throw Error("missing module "+n);visiting.add(n);for(const im of v.imports)walk(im);visiting.delete(n);seen.add(n);}
walk(C.root);ck("minimal-complete184-closure",seen.size===184);ck("no-duplicate-node",byName.size===184);
const positions=new Map(C.topological_order.map((x,i)=>[x,i]));
ck("complete-topological-order",C.project_import_edges.every(e=>positions.get(e.to)<positions.get(e.from)));
ck("no-new-original-admission",C.new_original_admissions===0&&C.current_native_admission===false);
ck("future3-zero-acceptance",R.mathematical_result.accepted_endpoints===0&&R.mathematical_result.accepted_targets.length===0);
ck("future3-only-one-compile",R.mathematical_result.target_compile_invocations===1&&R.mathematical_result.target_official_replay_invocations===0&&R.mathematical_result.target_imported_audit_invocations===0);
const appendKeys=["nodes","topological_order","unresolved_topological_order","project_import_edges","standard_import_edges"];
const appends=appendKeys.map(k=>({field:k,old_length:P[k].length,appended:C[k].slice(P[k].length)}));
const fields=Object.keys(C).filter(k=>!appendKeys.includes(k)&&!U.eq(C[k],P[k])).map(k=>({field:k,parent_had_field:Object.prototype.hasOwnProperty.call(P,k),before:Object.prototype.hasOwnProperty.call(P,k)?P[k]:null,after:C[k]}));
const recovered=JSON.parse(enc(C));for(const a of appends){ck("append-inverse:"+a.field,U.eq(recovered[a.field].slice(a.old_length),a.appended));recovered[a.field]=recovered[a.field].slice(0,a.old_length);}for(const f of fields){if(f.parent_had_field)recovered[f.field]=f.before;else delete recovered[f.field];}
ck("whole-parent-object-inverse",U.eq(recovered,P));ck("whole-parent-byte-inverse",enc(recovered)===I.parent_context.raw);
const contextRaw=enc(C),contextPin=pin(contextRaw,"research/checkpoints/serotine94-ten-seventeen-six-20261224/construction/c384-Z5-complete184-context.json");
const conservation={schema:"P196_C384_Z5_179_TO184_LITERAL_CONSERVATION_V1",parent:I.parent_context.pin,child:contextPin,appends,fields,inverse:"Clone the child; truncate each append field to old_length; restore each existing parent field to before and delete fields whose parent_had_field is false; serialize with JSON.stringify(x,null,2)+newline. This recovers the complete parent bytes exactly.",prior_programs_reexecuted:0,original_node_records_unchanged:163,all_parent_nodes_unchanged:179,new_nodes:5};
const conservationRaw=enc(conservation),conservationPin=pin(conservationRaw,"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c384-Z5-complete179-inverse.json");
const assessments=[
"Full33 keeps all27 original row/width parameters, the complete original combined carrier and its four branch guards; only the selected fifth5 contradiction is added.",
"Full28 returns the complete COneActualNineFifthData as its first conjunct. All original physical rows, clocks, edges, modes and alternative profiles remain available.",
"Generic reflected/NG/G adapters use the original PhysicalStep orientation and exact folded-carry/delay indices. Target bounds follow the original nextWidth equations.",
"The first profile fixes w4/v4/u4/D=14/9/0/0 and far5w=far5v=1. Low5z/w/v/u/s=0/1/1/0/0 follows from the retained fourth ports.",
"The original seven-edge future carrier gives far5r=1 through the existing public fifth_chain_reflected_one and the unchanged n4 in7/16 conclusion.",
"The full36 sixth scalar uses the SAME z/w/v/u/s/r functions and independently bounded reflected carries; it gives z5/w5/v5/u5=9/15/11/4 and far6z/w/v/u=1/0/1/1.",
"The selected canonical e is attached only to SAME z at t-2. Its fifth and sixth zero-high equations force e4=2, e5=4, far5e=0, far6e=1.",
"The selected canonical growing f is attached only to that SAME e. Two full12 applications give f4=1+9far4f and f5=3+9far5f, with the shared low5f port preserved.",
"The growing seventh delayed residue is at most4; the other residue is at most9, hence the SAME e6 is at most13.",
"The full25 seventh contradiction uses five SAME seventh coefficients, their five independently bounded far7 bits and the inherited far6 ports. No reflected carry is identified with an unrelated low carry.",
"All needed indices5/6 lie within the inherited widths: z>=9,w/v>=10,u/s>=7,e=LZ,f>=7. No new caller width or clock is introduced.",
"The current source is not kernel-compiled. Parent207dab has a closed timeout, G1 remains UNKNOWN, and no accepted object was rebuilt or replayed."
];
const receipt={schema:"P196_C384_Z5_AUTHOR_SOURCE_API_CONTEXT_RECEIPT_V1",author:"proof_inventory",status:"AUTHOR_CHECKS_PASS_NATIVE_NOT_RUN",source:I.source.pin,audit:I.audit.pin,check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),checks,source_mathematical_assessments:assessments,assessment_count:assessments.length,outputs:{source_API:apiPin,context:contextPin,conservation:conservationPin},scope:C.scope,independent_review:false,subject_corrections:[],native_processes:0,accepted_rebuilds:0,accepted_replays:0,old_program_replays:0};
return{api,context:C,conservation,receipt};
}
