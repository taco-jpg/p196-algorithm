function formatQuery13RemainingProofs01(input, hash) {
  "use strict";
  const expect = (ok, message) => { if (!ok) throw new Error(message); };
  const prefix = "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.";
  const ns = "UniformSixRelaxationProbe.SavedQuery13ProductCoverage";
  const options = "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n";
  const pad = n => String(n).padStart(3,"0");
  const fin = n => "⟨"+n+",by decide⟩";
  const typed = (n,t) => "("+fin(n)+" : "+t+")";
  const list = a => "["+a.map(fin).join(",")+"]";
  const boundary = a => "⟨"+a.map(fin).join(",")+"⟩";
  const rows = {};
  const files = [], lookup = {row_blocks:[],seed_blocks:[],compatibility:[]};
  expect(input.schema==="p196-query13-remaining-proof-format-input-v1","input schema");
  expect(input.accepted_context.module_count===538 && input.accepted_context.file_count===1256,"accepted basis counts");
  for (const name of ["Definitions","LocalRows","Alphabet","ParentHistories","ParentOutgoing","ProductPayload","ProductOutgoing","CanonicalSeeds"]) {
    const raw=input.sources[name], pin=input.pins[name], got=hash(raw);
    expect(typeof raw==="string" && got.sha256===pin.sha256 && got.bytes===pin.bytes,"input identity "+name);
  }
  const shapes = {
    Alphabet:["boundaryData",159,5],ParentHistories:["parentHistoryData",2957,5],
    ParentOutgoing:["parentOutgoingData",2957,null],ProductPayload:["productPayloadData",2961,2],
    ProductOutgoing:["productOutgoingData",2961,null],CanonicalSeeds:["canonicalSeedData",2957,1]
  };
  for (const [name,[decl,count,width]] of Object.entries(shapes)) {
    const raw=input.sources[name], p=raw.indexOf("def "+decl+" "), a=raw.indexOf("#[",p)+2, b=raw.indexOf("\n]",a);
    expect(p>=0 && a>=2 && b>a,"array delimiters "+name);
    rows[name]=raw.slice(a,b).split("\n").map(s=>s.trim()).filter(Boolean).map(line=>
      [...line.matchAll(/⟨(\d+),/g)].map(m=>Number(m[1])));
    expect(rows[name].length===count,"array row count "+name);
    expect(width===null || rows[name].every(r=>r.length===width),"array row width "+name);
  }
  expect(rows.Alphabet.every(r=>r[0]<6 && r.slice(1,4).every(x=>x<19) && r[4]<2),"boundary bounds");
  expect(rows.ParentHistories.every(r=>r.every(x=>x<159)),"history bounds");
  expect(rows.ParentOutgoing.every(r=>r.every(x=>x<2957)),"parent edge bounds");
  expect(rows.ProductPayload.every(r=>r[0]<2957 && r[1]<2744),"product payload bounds");
  expect(rows.ProductOutgoing.every(r=>r.every(x=>x<2961)),"product edge bounds");
  expect(rows.CanonicalSeeds.every(r=>r[0]<2961),"seed bounds");
  const sourceModule = (name, body, endpoints, meta) => {
    const module=prefix+name, path="sources/"+module.replaceAll(".","/")+".lean";
    const source=body.endsWith("\n")?body:body+"\n";
    const audit=endpoints.join("\n")+"\n";
    files.push({module,path,source,source_identity:hash(source),audit_path:"audits/"+name+".txt",audit,audit_identity:hash(audit),endpoints,
      imports:[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),...meta});
  };
  const cases = (refs,kind,start) => {
    expect(refs.length===16,"Fin16 cases");
    return "  change ∀ i : Fin 16, "+kind+" ("+start+"+i.val)\n  exact "+
      refs.map((r,k)=>(k===0?"Fin.cases (":"\n    (Fin.cases (")+r+")").join("")+
      "\n    (fun i => Fin.elim0 i)"+")".repeat(15)+"\n";
  };
  const trueAt = (kind,n) => "show "+kind+" "+n+" from by change True; trivial";
  const header = (imports,namespace,comment) =>
    imports.map(m=>"import "+m).join("\n")+"\n\n/-! "+comment+" -/\nnamespace "+namespace+"\n\n"+
    "open "+ns+".Certificate009LocalRows\nopen "+ns+".RemainingLookup\n\n"+options+"\n";
  function rowProof(u) {
    expect(2400<=u && u<=2959,"new row range");
    const [p,q]=rows.ProductPayload[u], vs=rows.ProductOutgoing[u], rs=rows.ParentOutgoing[p];
    expect(vs.length===rs.length,"retained row length "+u);
    expect(vs.every((v,k)=>rows.ProductPayload[v][0]===rs[k]),"exact ordered parent targets "+u);
    let s="namespace Row"+u+"\n\n";
    s+="private theorem source_payload : productPayload "+typed(u,"ProductId")+"=\n    ("+fin(p)+","+fin(q)+") := rfl\n";
    s+="private theorem source_parent_outgoing : parentOutgoing "+typed(p,"ParentId")+"=\n    "+list(rs)+" := rfl\n";
    s+="private theorem source_product_outgoing : productOutgoing "+typed(u,"ProductId")+"=\n    "+list(vs)+" := rfl\n\n";
    const boundaries=[...new Set(rs.map(r=>rows.ParentHistories[r][4]))];
    for (const i of boundaries) {
      s+="private def boundary"+i+" : Boundary :=\n  "+boundary(rows.Alphabet[i])+"\n";
      s+="private theorem boundary_"+i+" : row "+typed(i,"BaseId")+"=boundary"+i+" := rfl\n\n";
    }
    const transitions=[];
    for(let k=0;k<vs.length;k++){
      const v=vs[k],r=rs[k],qp=rows.ProductPayload[v][1],i=rows.ParentHistories[r][4];
      s+="private theorem target_last_"+k+" : parentHistory "+typed(r,"ParentId")+
        " FiniteRetainedHistoryFold.lastIndex=\n    "+typed(i,"BaseId")+" := rfl\n";
      s+="private theorem target_observation_"+k+" : finalObservation "+typed(r,"ParentId")+
        "=boundaryObservation boundary"+i+" :=\n  final_observation_of_lookups _ _ _ target_last_"+k+" boundary_"+i+"\n";
      s+="private theorem target_payload_"+k+" : productPayload "+typed(v,"ProductId")+"=\n    ("+fin(r)+","+fin(qp)+") := rfl\n";
      s+="private theorem transition_"+k+" :\n    FiniteTenRowGapMonitor.packedMonitorOK "+typed(q,"PackedState")+
        " (boundaryObservation boundary"+i+") ∧\n    FiniteTenRowGapMonitor.packedDelta "+typed(q,"PackedState")+
        " (boundaryObservation boundary"+i+")="+typed(qp,"PackedState")+" := by\n  decide +kernel\n\n";
      transitions.push({position:k,product_target:v,parent_target:r,after:qp,base_id:i,boundary:rows.Alphabet[i]});
    }
    s+="theorem row_at_"+u+" : RawRowAt "+u+" := by\n  change RawRowCertificate "+typed(u,"ProductId")+"\n";
    s+="  apply raw_row_of_lists "+typed(u,"ProductId")+" "+typed(p,"ParentId")+" "+typed(q,"PackedState")+
      "\n    "+list(vs)+" "+list(rs)+"\n    source_payload source_parent_outgoing source_product_outgoing\n";
    if(vs.length===0)s+="  exact LocalRows.nil\n";
    else {
      s+="  exact ";
      for(let k=0;k<vs.length;k++){
        const v=vs[k],r=rs[k],qp=rows.ProductPayload[v][1],i=rows.ParentHistories[r][4];
        s+=(k===0?"LocalRows.cons (pair_of_lookups":"    (LocalRows.cons (pair_of_lookups")+
          "\n      "+typed(v,"ProductId")+" "+typed(r,"ParentId")+" "+typed(q,"PackedState")+" "+typed(qp,"PackedState")+
          "\n      (boundaryObservation boundary"+i+") target_payload_"+k+" target_observation_"+k+" transition_"+k+")\n";
      }
      s+="    LocalRows.nil"+")".repeat(vs.length-1)+"\n";
    }
    s+="\nend Row"+u+"\n\n";
    return {source:s,lookup:{row:u,parent:p,after:q,parent_outgoing:rs,product_outgoing:vs,transitions}};
  }
  function seedProof(p) {
    expect(0<=p && p<=2955,"new seed range");
    const u=rows.CanonicalSeeds[p][0],[savedParent,q]=rows.ProductPayload[u], h=rows.ParentHistories[p];
    expect(u===p && savedParent===p,"original canonical identity "+p);
    let s="namespace Seed"+p+"\n\n";
    s+="private theorem seed_lookup : canonicalSeed "+typed(p,"ParentId")+"="+typed(u,"ProductId")+" := rfl\n";
    s+="private theorem payload_lookup : productPayload "+typed(u,"ProductId")+"=("+fin(p)+","+fin(q)+") := rfl\n\n";
    for(const i of [...new Set(h)]){
      s+="private def boundary"+i+" : Boundary :=\n  "+boundary(rows.Alphabet[i])+"\n";
      s+="private theorem boundary_"+i+" : row "+typed(i,"BaseId")+"=boundary"+i+" := rfl\n\n";
    }
    for(let j=0;j<5;j++){
      s+="private theorem history"+j+" : parentHistory "+typed(p,"ParentId")+" "+typed(j,"Fin 5")+"="+typed(h[j],"BaseId")+" := rfl\n";
      s+="private theorem observation"+j+" : observe (parentHistory "+typed(p,"ParentId")+" "+typed(j,"Fin 5")+
        ")=boundaryObservation boundary"+h[j]+" :=\n  observation_of_lookups _ _ _ _ history"+j+" boundary_"+h[j]+"\n\n";
    }
    const observations=h.map(i=>"(boundaryObservation boundary"+i+")").join(" ");
    s+="private theorem explicit_five_scan : fiveAfter "+observations+"="+typed(q,"PackedState")+" := by\n  decide +kernel\n\n";
    s+="theorem seed_at_"+p+" : RawSeedAt "+p+" := by\n  change RawSeedCertificate "+typed(p,"ParentId")+"\n";
    s+="  exact raw_seed_of_lookups "+typed(p,"ParentId")+" "+typed(u,"ProductId")+" "+typed(q,"PackedState")+
      "\n    "+observations+"\n    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan\n";
    s+="\nend Seed"+p+"\n\n";
    return {source:s,lookup:{parent:p,seed:u,after:q,history:h,boundaries:h.map(i=>rows.Alphabet[i])}};
  }
  for(let b=150;b<=184;b++){
    const name="RemainingRowsBlock"+pad(b),namespace=ns+".RemainingRows.Block"+pad(b), records=[];
    let s=header([prefix+"RemainingLookup"],namespace,"Only original missing rows "+(16*b)+" through "+(16*b+15)+". Large lookups are opaque; each transition check contains explicit numerical observations.");
    const refs=[];
    for(let u=16*b;u<16*b+16;u++){const r=rowProof(u);s+=r.source;records.push(r.lookup);refs.push("Row"+u+".row_at_"+u);}
    s+="theorem certified : RowBlock "+b+" := by\n"+cases(refs,"RawRowAt",16*b);
    s+="\n#print axioms "+namespace+".certified\n\nend "+namespace+"\n";
    sourceModule(name,s,[namespace+".certified"],{kind:"row_block",block:b,new_leaf_count:16});
    lookup.row_blocks.push({block:b,rows:records});
  }
  for(let b=0;b<=184;b++){
    const name="RemainingSeedsBlock"+pad(b),namespace=ns+".RemainingSeeds.Block"+pad(b),records=[];
    const imports=[prefix+"RemainingLookup"];if(b===184)imports.push(prefix+"RemainingSeed2956");
    let s=header(imports,namespace,"Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted.");
    const refs=[];
    for(let p=16*b;p<16*b+16;p++){
      if(p<=2955){const r=seedProof(p);s+=r.source;records.push(r.lookup);refs.push("Seed"+p+".seed_at_"+p);}
      else if(p===2956)refs.push(ns+".RemainingSeeds.Seed2956.seed_at_2956");
      else refs.push(trueAt("RawSeedAt",p));
    }
    s+="theorem certified : SeedBlock "+b+" := by\n"+cases(refs,"RawSeedAt",16*b);
    s+="\n#print axioms "+namespace+".certified\n\nend "+namespace+"\n";
    sourceModule(name,s,[namespace+".certified"],{kind:"seed_block",block:b,new_leaf_count:records.length});
    lookup.seed_blocks.push({block:b,seeds:records});
  }
  const cohorts=[];
  for(let c=10;c<=23;c++){
    const name="Certificate"+pad(c), original=input.originals[name], pin=input.original_pins[name],got=hash(original);
    expect(got.sha256===pin.sha256 && got.bytes===pin.bytes,"original certificate identity "+name);
    const matches=[...original.matchAll(/theorem ((row|seed)_block_(\d+)) : (RowBlock|SeedBlock) (\d+) := by\n  decide \+kernel/g)];
    expect(matches.length===(c===23?13:16),"original block count "+name);
    const imports=[], newModules=[], edits=[];
    for(const m of matches){
      const b=Number(m[3]);expect(b===Number(m[5]),"block label "+name);
      let replacement;
      if(m[2]==="row" && b===185) {
        imports.push(prefix+"RemainingRow2960");
        const refs=[ns+".RemainingRows.Row2960.row_at_2960"];
        for(let n=2961;n<2976;n++)refs.push(trueAt("RawRowAt",n));
        replacement="theorem "+m[1]+" : RowBlock 185 := by\n"+cases(refs,"RawRowAt",2960).trimEnd();
      } else {
        const blockName=(m[2]==="row"?"RemainingRowsBlock":"RemainingSeedsBlock")+pad(b);
        imports.push(prefix+blockName);newModules.push(prefix+blockName);
        replacement="theorem "+m[1]+" : "+m[4]+" "+b+" :=\n  "+ns+"."+(m[2]==="row"?"RemainingRows":"RemainingSeeds")+".Block"+pad(b)+".certified";
      }
      edits.push({old:m[0],new:replacement});
    }
    edits.push({old:"import "+prefix+"Definitions",new:[...new Set(imports)].map(m=>"import "+m).join("\n")});
    edits.push({old:"/-! Exact source split of original e38160f7. No data values or closed proof bodies were regenerated. Native acceptance remains pending. -/",
      new:"/-! Proof-only compatibility assembly from bounded opaque-lookup certificates. Every original public block statement and saved table is unchanged. Native acceptance remains pending. -/"});
    let s=original;
    for(const e of edits){expect(s.split(e.old).length===2,"unique forward edit "+name);s=s.replace(e.old,e.new);}
    let inverse=s;
    for(const e of [...edits].reverse()){expect(inverse.split(e.new).length===2,"unique reverse edit "+name);inverse=inverse.replace(e.new,e.old);}
    expect(inverse===original,"exact inverse "+name);
    const endpoints=matches.map(m=>ns+"."+m[1]);
    sourceModule(name,s,endpoints,{kind:"compatibility",certificate:c,original:pin,edits});
    lookup.compatibility.push({module:prefix+name,blocks:matches.map(m=>({kind:m[2],block:Number(m[3]),endpoint:ns+"."+m[1]}))});
    cohorts.push({lane:"certificate"+pad(c),certificate:c,targets:[...newModules,prefix+name],audits:newModules.length+endpoints.length});
  }
  const final=input.originals.SavedQuery13ProductCoverage, fp=input.original_pins.SavedQuery13ProductCoverage, fg=hash(final);
  expect(fg.sha256===fp.sha256 && fg.bytes===fp.bytes,"unchanged final identity");
  const finalEndpoints=[...final.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  expect(finalEndpoints.length===7,"final audits");
  files.push({module:"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoverage",
    path:"sources/P196/UniformSixRelaxationProbe/SavedQuery13ProductCoverage.lean",source:final,source_identity:fg,
    audit_path:"audits/SavedQuery13ProductCoverage.txt",audit:finalEndpoints.join("\n")+"\n",
    audit_identity:hash(finalEndpoints.join("\n")+"\n"),endpoints:finalEndpoints,
    imports:[...final.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),kind:"final_unchanged",original:fp});
  expect(files.length===235,"source count");
  expect(lookup.row_blocks.flatMap(b=>b.rows).length===560,"missing row count");
  expect(lookup.seed_blocks.flatMap(b=>b.seeds).length===2956,"missing seed count");
  expect(cohorts.length===14 && cohorts.every(c=>c.targets.length<=17),"bounded cohorts");
  expect(files.reduce((n,f)=>n+f.endpoints.length,0)===448,"audit count");
  expect(files.every(f=>!f.module.endsWith(".RemainingRow2960") && !f.module.endsWith(".RemainingSeed2956")),"accepted pilots copy only");
  expect(files.every(f=>!/^def (boundaryData|parentHistoryData|parentOutgoingData|productPayloadData|productOutgoingData|canonicalSeedData)\b/m.test(f.source)),"no table regeneration");
  return {schema:"p196-query13-remaining-proof-format-result-v1",status:"SOURCE_ONLY_FORMATTED_ONCE_NATIVE_PENDING",
    accepted_context:input.accepted_context,input_pins:input.pins,original_pins:input.original_pins,
    counts:{missing_rows:560,missing_seeds:2956,row_modules:35,seed_modules:185,compatibility_modules:14,final_modules:1,sources:235,cohorts:14,cohort_targets:234,audits:448},
    files,cohorts,lookup,
    final_native:{status:"UNBOUND_UNTIL_ACTUAL_ORIGINAL_COHORT_ACCEPTANCE",source:fp,accepted_context:null,cohort_original_receipts:null},
    limits:{group_leaf_proofs:16,cpu_seconds:1200,wall_seconds:1210,memory_bytes:8589934592,threads:1,publication_cap:32},
    operation_counters:{graph_queries:0,monitor_evaluations:0,solver_calls:0,compiler_calls:0,checker_calls:0,accepted_proof_calls:0,object_decodes:0},
    limitations:["Source-only until original strict build, same-object replay and imported audits pass.","The inherited old monitor, parent completeness and physical Entry remain separate explicit obligations.","No unchanged failure or accepted proof is retried."]};
}
