function build(I,U) {
  const checks=[];
  function check(name,condition,detail){checks.push({name,passed:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(name);}
  const J=x=>JSON.parse(x.raw), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const core=p=>({blob:p.blob||p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const pins=Object.fromEntries(Object.entries(I).map(([k,v])=>[k,v.pin]));
  for(const [k,v]of Object.entries(I))
    check("complete input identity: "+k,U.git(v.raw)===v.pin.blob&&U.bytes(v.raw)===v.pin.bytes&&U.sha256(v.raw)===v.pin.sha256);
  const s=I.source.raw,a=I.audit.raw,parent=I.parentSource.raw,outcome=J(I.acceptedOutcome),providers=J(I.originalProviders),base=J(I.base110),peer=J(I.parentPeer),route=J(I.carrierMetadata);
  function decl(raw,name){
    const re=new RegExp("^(?:def|theorem) "+name+"\\b","m"),m=re.exec(raw);
    if(!m)throw Error("declaration "+name);
    const tail=raw.slice(m.index),next=/\n(?:private theorem|def |theorem |end )/.exec(tail.slice(1));
    return (next?tail.slice(0,next.index+1):tail).trimEnd();
  }
  function header(raw,name){const d=decl(raw,name);return d.slice(0,d.indexOf(":=")).trimEnd();}
  function countInputs(h){
    let n=0,depth=0,start=-1;
    for(let i=0;i<h.length;i++){
      if(h[i]==="("){if(depth++===0)start=i+1;}
      if(h[i]===")"&&--depth===0&&start>=0){
        const b=h.slice(start,i),colon=b.indexOf(":");
        if(colon<0)throw Error("binder without type");
        n+=b.slice(0,colon).trim().split(/\s+/).length;
        start=-1;
      }
    }return n;
  }
  const names=["canonical_zero_one_ports","supplied_common_residual_cut"],expected=[11,7];
  const interfaces=names.map((name,i)=>{const h=header(s,name);check("complete public input count: "+name,countInputs(h)===expected[i]);return{name,inputs:expected[i],header:h};});
  check("predicate full6",countInputs(header(s,"CommonResidualCutData"))===6);
  check("source direct imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.COneNineCommonOlderHistory","P196.Direct196Overflow.BSixEightSevenFourthBound"]));
  check("audit direct import",a.startsWith("import P196.Direct196Nongrowth.COneNineCommonResidualCut\n"));
  check("two theorem assertions plus complete predicate",(a.match(/^example\b/gm)||[]).length===3);
  const queries=[...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("ordered full axiom queries",eq(queries,names.map(x=>"Direct196Nongrowth.COneNineCommonResidualCut."+x)));
  check("full11 ordered application",a.includes("canonical_zero_one_ports t LQ A B C q aBit bBit cBit canQ frontQ"));
  check("full7 ordered application",a.includes("supplied_common_residual_cut t LF a b h f data"));
  const oldDef=decl(parent,"CommonOlderData"),mark="  ∃ (g p q : Nat → Nat) (LG LP LQ A B C : Nat),\n";
  check("unique parent witness binder",oldDef.split(mark).length===2);
  const body=oldDef.split(mark)[1];
  check("complete stored witness body retained literally",s.includes("    (\n"+body+"\n    ) ∧"));
  check("whole original Common carrier remains first",decl(s,"CommonResidualCutData").includes("CommonOlderData t LF a b h f ∧\n"));
  check("guarded residual conclusion only",decl(s,"CommonResidualCutData").endsWith("(a = 0 → b = 1 → h = 0 → A*B*C = 0)"));
  check("same stored witnesses extracted once",(s.match(/obtain ⟨g,p,q,LG,LP,LQ,A,B,C,stored⟩/g)||[]).length===1&&s.includes("data.2.2.2.2.2.2.2.2"));
  check("same complete rows reconstructed",s.includes("have complete := stored")&&s.includes("⟨data,g,p,q,LG,LP,LQ,A,B,C,complete,?_⟩"));
  check("canonical and prefix projection positions",s.includes("⟨_,_,canQ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,frontQ,aBit,bBit,cBit,_⟩"));
  const stripped=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no new predecessor choice or unproved axiom",!/\b(?:sorry|admit|axiom|native_decide|previous_columns|Classical\.choose)\b/.test(stripped));
  check("selected parent source peer exact",eq(core(peer.reviewed_source),core(I.parentSource.pin))&&peer.result?.all_checks_pass===true&&peer.result?.subject_corrections?.length===0);
  const acceptedName="actual_twelve_sixteen_fifteen_seventeen_impossible",acceptedHeader=header(I.acceptedSource.raw,acceptedName);
  check("accepted supplier full5",countInputs(acceptedHeader)===5);
  check("accepted supplier canonical and exact prefix only",acceptedHeader.includes("(can : Canonical (orbit 196 t) d n)")&&acceptedHeader.includes("[12,16,15,17]")&&!/\(hL|\(ht/.test(acceptedHeader));
  check("original supplier positive acceptance",outcome.status==="SCOPED_RESEARCH_ACCEPTANCE"&&outcome.all_actions===4);
  check("supplier source/audit original identity",eq(core(outcome.source),core(I.acceptedSource.pin))&&eq(core(outcome.audit),core(I.acceptedAudit.pin)));
  const stages=[["stageStrict","strict-build"],["stageReplay","official-same-object-replay"],["stageAxioms","imported-axiom-audit"],["stageTypes","full-type-audit"]];
  for(const[key,name]of stages){
    const x=J(I[key]),old=outcome.actions.find(y=>y.name===name),lg=name==="official-same-object-replay"?I.emptyLog:I.log;
    check("original stage and log binding: "+name,eq(x,old)&&x.status==="passed"&&x.exit_code===0&&x.wall_timeout===false&&x.log_sha256===lg.pin.sha256);
  }
  check("exact original axiom set",eq(outcome.axioms["Direct196Overflow.BSixEightSevenFourthBound."+acceptedName],["propext","Classical.choice","Quot.sound"]));
  check("metadata route matches original object",eq(core(route.raw),core(outcome.object)));
  check("unexpected inline payload read explicitly qualified",route.inline_payload_present===true&&route.payload_read_count===1&&route.decoder_actions===0&&!Object.hasOwn(route,"data"));
  const oldOrder=providers.topological_order;
  check("literal existing124 inventory shape",oldOrder.length===124&&Object.keys(providers.providers).length===124&&providers.status==="EXACT_EXISTING_ACCEPTED_TUPLES");
  const current=new Map(base.records.map(r=>[r.module,r]));
  const overlap=oldOrder.filter(m=>current.has(m));
  check("109 current record identities and imports",overlap.length===109&&overlap.every(m=>{
    const x=providers.providers[m],y=current.get(m);
    return eq(x.imports,y.imports)&&["source","object"].every(k=>eq(core(x[k]),core(y.complete_local122_member[k])));
  }));
  const physicalName="P196.Prefix10171.Branch1279.PhysicalTransport",physical=current.get(physicalName);
  check("one Common-only PhysicalTransport record retained",!!physical&&physical.common_origin!==null&&!providers.providers[physicalName]);
  const supplierName="P196.Direct196Overflow.BSixEightSevenFourthBound",commonName="P196.Direct196Nongrowth.COneNineCommonOlderHistory",moduleName="P196.Direct196Nongrowth.COneNineCommonResidualCut";
  const nodes=oldOrder.map((m,index)=>({module:m,imports:providers.providers[m].imports,classification:"EXISTING_ACCEPTED_IMPORT_ONLY",source:core(providers.providers[m].source),object:core(providers.providers[m].object),original_record:providers.providers[m],origin:{pin:I.originalProviders.pin,selector:"/providers/"+m},current_original_route:current.get(m)||null,original_order_index:index}));
  nodes.push({module:physicalName,imports:physical.imports,classification:"EXISTING_ACCEPTED_IMPORT_ONLY",source:core(physical.complete_local122_member.source),object:core(physical.complete_local122_member.object),original_record:physical,origin:{pin:I.base110.pin,selector:"/records/"+base.records.findIndex(x=>x.module===physicalName)}});
  nodes.push({module:supplierName,imports:outcome.imports,classification:"EXISTING_FOUR_GATE_SCOPED_ACCEPTANCE",source:core(outcome.source),object:core(outcome.object),original_record:outcome,origin:{pin:I.acceptedOutcome.pin,selector:""},restoration_metadata:I.carrierMetadata.pin});
  nodes.push({module:commonName,imports:[...parent.matchAll(/^import (.+)$/gm)].map(m=>m[1]),classification:"SOURCE_ONLY_NATIVE_NOT_RUN",source:I.parentSource.pin,audit:I.parentAudit.pin,peer:I.parentPeer.pin,original_record:null});
  nodes.push({module:moduleName,imports:[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),classification:"SOURCE_ONLY_NATIVE_NOT_RUN",source:I.source.pin,audit:I.audit.pin,peer:null,original_record:null});
  const lookup=new Map(nodes.map(x=>[x.module,x])),projectEdges=[],standardEdges=[];
  for(const n of nodes)for(const i of n.imports){if(i.startsWith("P196.")){check("resolved import "+n.module+" -> "+i,lookup.has(i));projectEdges.push([n.module,i]);}else standardEdges.push([n.module,i]);}
  const visiting=new Set(),seen=new Set(),order=[];
  function walk(m){if(seen.has(m))return;if(visiting.has(m))throw Error("cycle "+m);visiting.add(m);for(const i of lookup.get(m).imports)if(lookup.has(i))walk(i);visiting.delete(m);seen.add(m);order.push(m);}
  walk(moduleName);
  check("minimal rooted 128-node closure",seen.size===128&&nodes.length===128&&new Set(nodes.map(x=>x.module)).size===128);
  check("all95 original Common rows retained by exact identities",base.records.filter(x=>x.common_origin!==null).length===95&&base.records.filter(x=>x.common_origin!==null).every(x=>{
    const n=lookup.get(x.module);return n&&["source","object"].every(k=>eq(core(n[k]),core(x.complete_local122_member[k])));
  }));
  check("G1 absent from selected closure",!nodes.some(x=>/FourteenEighteenNineSeventeenCOneNongrowing$/.test(x.module)));
  const api={
    schema:"R94_C394_COMMON_RESIDUAL_CUT_COMPLETE_SOURCE_API_V1",author:"proof_inventory",status:"SOURCE_ONLY_NOT_RUN",
    input_pins:pins,complete_raw_sources:{source:I.source,audit:I.audit,parent:I.parentSource,parent_audit:I.parentAudit,accepted_supplier:I.acceptedSource,accepted_supplier_audit:I.acceptedAudit},
    interfaces,predicate:{name:"CommonResidualCutData",inputs:6,declaration:decl(s,"CommonResidualCutData")},
    owning_declarations:[{owner:I.parentSource.pin,name:"CommonOlderData",declaration:oldDef},{owner:I.parentSource.pin,name:"TwoColumnPorts",declaration:decl(parent,"TwoColumnPorts")},{owner:I.acceptedSource.pin,name:acceptedName,header:acceptedHeader}],
    same_witness_mapping:{actual_time:"t-3",canonical_field:3,prefix_field:19,carry_bounds_fields:[20,21,22],parent_rows:body,selected_call:"canonical_zero_one_ports (t-3) LQ A B C q aBit bBit cBit canQ selected"},
    accepted_supplier_authority:{outcome:I.acceptedOutcome,stages:Object.fromEntries(stages.map(([k])=>[k,I[k]])),printed_log:I.log,empty_replay_log:I.emptyLog},
    attribution:{new_source_author:"proof_inventory",parent_source_author:"proof_inventory",parent_genuine_peer:I.parentPeer.pin,accepted_supplier_proof_reexecuted:false,accepted_supplier_proof_independently_reviewed_here:false,new_source_genuine_peer:"PENDING_EXTERNAL_BP"},
    mathematical_scope:"For the same stored q in Common residual a=0,b=1,h=0, exclude A=B=C=1 using its canonical prefix [12,16,15,17]. Retain the entire old carrier and complete g/p/q fields. No entire residual branch is excluded.",
    execution:{native:"NOT_RUN",accepted_proof_rebuilds:0,accepted_proof_replays:0,old_review_program_replays:0},acquisition_qualification:route.scope_qualification
  };
  const conservation={
    schema:"R94_C394_COMMON_RESIDUAL_CUT_LITERAL_PARENT_CONSERVATION_V1",
    source:I.source.pin,parent_source:I.parentSource.pin,
    complete_parent_definition:oldDef,complete_retained_witness_body:body,
    retained_body_identity:{bytes:U.bytes(body),sha256:U.sha256(body)},
    wrapper_additions:["whole CommonOlderData first conjunct","one extraction of the same g/p/q witness tuple","guard a=0,b=1,h=0 implies A*B*C=0"],
    historical_parent_modified:false,
    provider_identity_mapping:oldOrder.map((m,i)=>({module:m,old:{pin:I.originalProviders.pin,selector:"/providers/"+m},current_context_selector:"/nodes/"+i+"/original_record"})),
    current110_overlap_mapping:overlap.map(m=>({module:m,old124_selector:"/providers/"+m,current110_selector:"/records/"+base.records.findIndex(x=>x.module===m)})),
    old_parent_raw_inputs_referenced_exactly:{provider124:I.originalProviders.pin,current110:I.base110.pin},
    whole_parent_raw_embedded:false,
    qualification:"All original selected records are literal. Full parent documents remain exact recipe inputs; this is an explicit field mapping, not a claim that every complete parent document is embedded here."
  };
  const context={
    schema:"R94_C394_COMMON_RESIDUAL_CUT_MINIMAL_SOURCE_CONTEXT_V1",
    author:"proof_inventory",status:"METADATA_ASSEMBLED_NATIVE_NOT_RUN",
    inputs:{old124:I.originalProviders.pin,current110:I.base110.pin,supplier_outcome:I.acceptedOutcome.pin,parent_source:I.parentSource.pin,new_source:I.source.pin},
    counts:{originals:126,pending_sources:2,modules:128,project_edges:projectEdges.length,standard_edges:standardEdges.length,standard_roots:[...new Set(standardEdges.map(x=>x[1]))]},
    root:moduleName,topological_order:order,nodes,project_import_edges:projectEdges,standard_import_edges:standardEdges,
    whole_original124_order_literal:oldOrder,current_common95_order:base.selected_original_order.filter(m=>current.get(m).common_origin!==null),
    existing_routes:{local122_archives:base.archives,current110_authority:base.qualifications.external_original_provider_authority,old124_provider:I.originalProviders.pin,supplier_object_route:I.carrierMetadata.pin},
    qualifications:{old124_historical:outcome.historical_qualifications,old124_retained_acceptances:outcome.retained_provider_acceptances,current110:base.qualifications,supplier_credit_classification_retained_literally:outcome.credit_classification,source_comment_source_only_is_historical:true,canonical_promotion:false,current_runtime_provider_assembled:false,opaque_payload_embedded_in_this_context:false,unexpected_inline_carrier_read:route.scope_qualification},
    execution:{new_native_actions:0,accepted_dependency_rebuilds:0,accepted_dependency_replays:0,old_programs_reexecuted:0}
  };
  const report={schema:"R94_C394_COMMON_RESIDUAL_CUT_AUTHOR_METADATA_RECEIPT_V1",author:"proof_inventory",genuine_independent_review:false,status:"AUTHOR_METADATA_PASS",input_pins:pins,check_count:checks.length,all_checks_pass:checks.every(x=>x.passed),checks,scope:{theorems:2,full_inputs:[11,7],predicates:[6],originals:126,pending:2,modules:128},source_peer:"PENDING_EXTERNAL_BP",native:"NOT_RUN",acquisition_qualification:route.scope_qualification};
  return {api,conservation,context,report};
}