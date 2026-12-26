function renderOriginal2911HistoryCompletion(spec) {
  "use strict";
  const need=(p,m)=>{if(!p)throw Error(m);};
  need(spec && spec.schema==="p196-history-completion-accepted-pilot-input-v1","exact input schema");
  need(spec.status==="ACTUAL_PILOT_ACCEPTED","actual pilot acceptance required");
  need(spec.acceptance_identity && /^[0-9a-f]{64}$/.test(spec.acceptance_identity.sha256)
    && Number.isSafeInteger(spec.acceptance_identity.bytes) && spec.acceptance_identity.bytes>0,
    "bound original pilot acceptance identity");
  const expected=[
    ["P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Definitions","f8079025870006eccc9be502cc778025049d25ed","145248f2308252d511fea84b14e9a709ab0702a37485087081a9be9bc81119d4",2065],
    ["P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block000","252bcd2c77d0609786c0278613bb58dfd24aa9e1","cf23eb7a249832bdcb80077db3d11178e9c72bd338582dfad9a12c0f76ee2137",412],
    ["P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block090","d68189e2536ea5b93665f304105fc2bf1bd59bab","156e4ce6881809ede666dca83a38e092c890a079aa9a26548cc5c2b8633b49a2",413]
  ];
  need(Array.isArray(spec.accepted)&&spec.accepted.length===3,"exact three accepted pilot inputs");
  for(let i=0;i<expected.length;i++){
    const a=spec.accepted[i],e=expected[i];
    need(a.module===e[0]&&a.source_blob===e[1]&&a.source_sha256===e[2]&&a.source_bytes===e[3],
      "unchanged accepted pilot source");
    need(a.status==="passed"&&a.compile_exit===0&&a.replay_exit===0&&a.audit_exit===0,
      "all original pilot proof stages required");
    need(/^[0-9a-f]{64}$/.test(a.object_sha256)&&Number.isSafeInteger(a.object_bytes)&&a.object_bytes>0,
      "actual accepted object metadata");
  }
  const ns="UniformSixRelaxationProbe.OriginalSeedQuery12History",mod="P196."+ns;
  const options=["set_option autoImplicit false","set_option Elab.async false",
    "set_option maxRecDepth 100000","set_option maxHeartbeats 8000000"].join("\n");
  const pad=n=>String(n).padStart(3,"0"),modules=[];
  for(let b=1;b<=89;b++){
    const name="history_block_"+pad(b),module=mod+".Blocks.Block"+pad(b);
    const source=["import "+mod+".Definitions","","namespace "+ns,options,"",
      "theorem "+name+" : Block "+b+" := by","  decide +kernel","",
      "#print axioms "+name,"end "+ns,""].join("\n");
    modules.push({module,source,audit:ns+"."+name+"\n",endpoints:[ns+"."+name],
      finite_rows:[32*b,32*b+31],kind:"new_finite_block"});
  }
  const imports=[];
  for(let b=0;b<=90;b++)imports.push("import "+mod+".Blocks.Block"+pad(b));
  let chain="(fun i : Fin 0 => Fin.elim0 i)";
  for(let b=90;b>=0;b--)chain="(Fin.cases history_block_"+pad(b)+" "+chain+")";
  const certificate=[...imports,"",
    "/-! Exact full original2911 history binding. All91 block proofs are reused.",
    "No inherited monitor semantics, successor completeness, physical Entry,",
    "or original196 trajectory statement is asserted. -/",
    "namespace "+ns,options,"",
    "theorem certified_blocks : \u2200 b : Fin 91, Block b.val := by","  exact "+chain,"",
    "theorem history_row (u : OriginalId) : HistoryRow u := by",
    "  have hu : u.val < 2911 := u.isLt",
    "  have hb : u.val / 32 < 91 := by omega",
    "  have hr : u.val % 32 < 32 := Nat.mod_lt _ (by decide)",
    "  have h := certified_blocks \u27e8u.val / 32,hb\u27e9 \u27e8u.val % 32,hr\u27e9",
    "  have he : 32*(u.val / 32)+u.val % 32 = u.val := by omega",
    "  change HistoryAt (32*(u.val / 32)+u.val % 32) at h",
    "  rw [he] at h","  unfold HistoryAt at h","  rw [dif_pos u.isLt] at h","  exact h","",
    "theorem original_seed_history (u : OriginalId) :",
    "    SavedQuery13ProductCoverage.parentHistory (parent u) =",
    "      (SavedFourHistoryTables.D.seed u).word.at := by",
    "  exact history_binding_of_row u (history_row u)","",
    "#print axioms certified_blocks","#print axioms history_row",
    "#print axioms original_seed_history","end "+ns,""].join("\n");
  const endpoints=["certified_blocks","history_row","original_seed_history"].map(x=>ns+"."+x);
  modules.push({module:mod+".Certificate",source:certificate,audit:endpoints.join("\n")+"\n",
    endpoints,kind:"assembly_requires_actual_all89_new_blocks"});
  need(modules.length===90,"exact ninety new modules");
  need(modules.reduce((n,x)=>n+x.endpoints.length,0)===92,"exact ninety-two audits");
  need(!modules.some(x=>/\.Blocks\.Block(000|090)$/.test(x.module)),"never regenerate accepted pilot blocks");
  return{schema:"p196-original2911-history-completion-source-result-v1",status:"SOURCE_ONLY_NATIVE_PENDING",
    pilot_acceptance_identity:spec.acceptance_identity,accepted_pilot_inputs:spec.accepted,modules,
    new_block_count:89,new_block_rows:2848,reused_pilot_rows:63,total_original_rows:2911,final_padding_true:1,
    future_finite_cohorts:[[1,16],[17,32],[33,48],[49,64],[65,80],[81,89]],
    final_assembly_after_actual_blocks:true,compiler_calls:0,query_calls:0,original_program_calls:0,
    old_object_actions:0,new_table_values:0,new_mathematical_assumptions:0};
}

