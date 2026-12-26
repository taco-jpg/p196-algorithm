return function validate(input){
 const H=Function(input.helper+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
 const D=Function(input.extractor+";return declaration;")();
 const f=input.files,checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),parse=p=>JSON.parse(f[p]);
 const subject=parse("subject.json"),source=f[subject.filename],i=H.inspectLeanSource(source),deps=parse("dependency_bindings.json"),api=parse("api_contracts.json");
 const core=parse("authority/core607.json"),byCore=new Map(core.pairs.map(x=>[x.module,x])),byModule=new Map(deps.suppliers.map(x=>[x.module,x]));
 const imports=s=>Array.from(H.stripLeanCommentsAndStrings(s).matchAll(/^import\s+([^\n]+)$/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 ck("fixed exact source",H.sha256(source)==="dce56a35f16bb94dc2bb9c9511c2446e3e5139ebf7b6ec90e98e65f051f8db20"&&H.utf8(source).length===10437&&H.gitBlobOfText(source,H.utf8)==="f8e59328a022fd040bac0a925ed15077009dae02");
 ck("subject exact identities",subject.source_sha256===H.sha256(source)&&subject.source_git_blob===H.gitBlobOfText(source,H.utf8)&&subject.source_bytes===H.utf8(source).length);
 ck("exact direct imports",JSON.stringify(i.imports)===JSON.stringify(deps.direct_imports)&&JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortySix","Lean.PrivateName"]));
 ck("six bodies four audits",Object.keys(i.declarations).length===6&&i.audits.length===4);
 ck("no proof bypass",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("no new induction",!/\binduction\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("existing options unchanged",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ck("native remains unexecuted",subject.native==="UNEXECUTED"&&subject.direct_parent_native==="UNEXECUTED");
 ck("exact607 authority",core.accepted_count===607&&core.pairs.length===607&&H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("dependency authority",deps.current_accepted_count===607&&deps.core_sha256===H.sha256(f["authority/core607.json"]));
 ck("48 complete suppliers",deps.suppliers.length===48);
 for(const x of deps.suppliers){
  const s=f[x.path];
  ck("supplier full bytes "+x.module,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
  ck("supplier actual imports "+x.module,JSON.stringify(imports(s))===JSON.stringify(x.imports));
  if(x.accepted_tuple){const a=byCore.get(x.module);ck("exact accepted tuple "+x.module,!!a&&JSON.stringify(a)===JSON.stringify(x.accepted_tuple)&&a.source_sha256===x.sha256);}
  else{const p=x.independent_peer;
   ck("pending distinct from607 "+x.module,!byCore.has(x.module));
   ck("complete pending peer "+x.module,!!p&&typeof f[p.path]==="string"&&H.sha256(f[p.path])===p.sha256&&H.utf8(f[p.path]).length===p.bytes&&H.gitBlobOfText(f[p.path],H.utf8)===p.git_blob);
  }
 }
 for(const a of api.project){
  const s=f[a.source_path];
  ck("project API source "+a.name,typeof s==="string"&&H.sha256(s)===a.source_sha256);
  ck("project complete contract "+a.name,s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
 }
 for(const a of api.standard){
  const s=f[a.source_path];
  ck("standard source "+a.name,typeof s==="string"&&H.sha256(s)===a.source_sha256);
  ck("standard complete contract "+a.name,s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
 }
 for(const m of api.inherited_macros){
  ck("inherited macro exact "+m.name,f[m.source_path].includes(m.full_macro)&&H.sha256(f[m.source_path])===m.source_sha256);
  ck("inherited macro target "+m.name,m.full_macro.includes(m.target_module)&&m.full_macro.includes(m.target_name)&&api.project.some(a=>a.name===m.target_header_record));
 }
 for(const m of api.new_macros){
  ck("new macro exact "+m.name,source.includes(m.full_macro)&&m.full_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
  ck("new macro exact target "+m.name,m.target_module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing"&&m.target_name==="UniformCapLeftTailDynamics.PhaseFortyThreeThreeFiveFollowing.shifted_nine_fourteen_bridge");
  const target=api.project.find(a=>a.name===m.target_header_record);
  ck("new macro complete body "+m.name,!!target&&target.kind==="body"&&D(f[target.source_path],"shifted_nine_fourteen_bridge","body")===target.contract);
  ck("new macro pending status "+m.name,m.target_status==="SOURCE_REVIEWED_NATIVE_PENDING"&&!byCore.has(m.target_module));
  ck("new macro actual import path "+m.name,m.import_path[0]===subject.module&&m.import_path.at(-1)===m.target_module&&m.import_path.slice(1).every((x,j)=>j===0?i.imports.includes(x):byModule.get(m.import_path[j]).imports.includes(x)));
 }
 const fullHeaders=parse("complete_headers.json");
 for(const x of fullHeaders){
  ck("own exact header "+x.name,D(source,x.name,"header")===x.header&&H.sha256(x.header)===x.header_sha256);
  ck("own exact body "+x.name,D(source,x.name,"body")===x.body&&H.sha256(x.body)===x.body_sha256);
 }
 for(const x of parse("complete_definitions.json"))ck("own complete definition "+x.name,D(source,x.name,"body")===x.definition&&H.sha256(x.definition)===x.sha256);
 const parentPath="support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoPhaseFortySix.lean";
 for(const x of parse("prior_result_preservation.json")){
  const old=D(f[parentPath],x.parent,"header"),cur=D(source,x.current,"header");
  ck("exact old physical header "+x.current,old===x.parent_header);
  ck("exact whole physical extension "+x.current,cur===old.replace("theorem "+x.parent,"theorem "+x.current).replace(/ :=$/," ∧ TwoPhase46SurvivingPorts Q :="));
  const body=D(source,x.current,"body"),n=x.prior_predicates;
  const terms=Array.from({length:n},(_,j)=>j===0?"hprior.1":("hprior"+".2".repeat(j)+(j===n-1?"":".1")));
  const actual=/exact ⟨([\s\S]*?)⟩/.exec(body)?.[1].split(",").map(t=>t.trim());
  ck("complete old constructor "+x.current,actual&&JSON.stringify(actual)===JSON.stringify([...terms,"hnew.2"]));
 }
 ck("complete residual retained",D(source,"phase46_nine_zero_following","header").includes("phase46TenResidual (9::D)=0::R ∧ exitCarry R.reverse 1=1"));
 ck("raw no new nonempty premise",!D(source,"phase46_nine_zero_following","header").includes("≠[]"));
 ck("exact fourteen/six bridge",source.includes("ShiftedNinePrefix.word (14::D.reverse) 6=10::R.reverse")&&source.includes("ffba_two_phase46_shifted_nine_fourteen_bridge D hD"));
 ck("same literal residual",source.includes("have hF : F=R := (List.cons.inj hcat).2")&&source.includes("phase46TenResidual (9::D)=0::R"));
 ck("accepted shifted-nine call",source.includes("ShiftedNinePrefix.source_zero_target_one\n    (14::D.reverse) 6 hsource hsource0 htarget"));
 ck("actual R zero supplier",source.includes("simpa only [hTshape,List.tail_cons] using hR0")&&source.includes("rcases hTports with hh|hh"));
 ck("same input trace returned",source.includes("have hkeep := h46")&&source.includes("exact ⟨hkeep,hports⟩"));
 ck("P4 explicitly excluded",D(source,"TwoPhase46SurvivingPorts","body").includes("(Q 45).tail.tail.tail.headD 0≠4"));
 ck("terminal14 retained in supplier",D(f[parentPath],"TwoPhase46EarlierTrace","body").includes("Q 46=(14::10::O)++[14]"));
 ck("terminal16 retained in supplier",D(f[parentPath],"TwoPhase46EarlierTrace","body").includes("phase44OneResidual A=P++[16]"));
 ck("full f93 peer exact",H.sha256(f["adopted_peers/phase46_pullback_root_peer.json"])==="d2d6c40b435ae4562cea0376428f8984a4a07c3b5b755bc58c5a77d350df851b");
 ck("full86d peer exact",H.sha256(f["adopted_peers/three_five_following_env_peer.json"])==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
 const hist=parse("history/preflight_notes.json");
 ck("unexecuted draft retained",hist.initial_sha256===H.sha256(f["history/unexecuted_initial_draft.lean.txt"])&&hist.native_attempts===0);
 let inverse=source;for(const x of [...hist.changes].reverse())inverse=inverse.replace(x.after,x.before);
 ck("draft inverse only header formatting",inverse===f["history/unexecuted_initial_draft.lean.txt"]);
 const seen=new Set(),accepted=new Set(),pending=new Set(),unresolved=[];
 function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=byCore.get(m),s=byModule.get(m);if(a){accepted.add(m);a.imports.forEach(visit);}else if(s){pending.add(m);s.imports.forEach(visit);}else unresolved.push(m);}
 i.imports.forEach(visit);
 ck("complete import closure",unresolved.length===0&&accepted.size===279&&pending.size===21);
 for(const x of parse("input_bindings.json").files){const s=f[x.path];ck("fixed input "+x.path,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);}
 return {schema:"p196-phase46-no-nine-author-data-validation-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:[...accepted].sort(),pending:[...pending,subject.module].sort(),unresolved},execution:{compiler:0,checker:0,accepted_replay:0,object:0,archive:0,runtime:0,scalar_enumeration:0,ref:0}};
};
