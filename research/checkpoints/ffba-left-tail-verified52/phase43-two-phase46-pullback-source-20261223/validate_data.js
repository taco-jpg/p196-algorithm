return function validate(input){
 const H=Function(input.helper+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
 const D=Function(input.extractor+";return declaration;")();
 const f=input.files,checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),parse=p=>JSON.parse(f[p]);
 const subject=parse("subject.json"),source=f[subject.filename],i=H.inspectLeanSource(source),deps=parse("dependency_bindings.json"),api=parse("api_contracts.json");
 const core=parse("authority/core607.json"),byCore=new Map(core.pairs.map(x=>[x.module,x])),byModule=new Map(deps.suppliers.map(x=>[x.module,x]));
 const imports=s=>Array.from(H.stripLeanCommentsAndStrings(s).matchAll(/^import\s+([^\n]+)$/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 ck("fixed current source",H.sha256(source)==="f93f977cbcc6e6315c7a090661f7265eb8efecbc9fc65a74411fdd0b94af3a1b"&&H.utf8(source).length===26134&&H.gitBlobOfText(source,H.utf8)==="3d0b48db1cb4ce8b7aaa1d9015f03e884c811ab8");
 ck("subject exact identities",subject.source_sha256===H.sha256(source)&&subject.source_git_blob===H.gitBlobOfText(source,H.utf8)&&subject.source_bytes===H.utf8(source).length);
 ck("one exact direct import",JSON.stringify(i.imports)===JSON.stringify(deps.direct_imports)&&i.imports[0]==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortyEightPullback");
 ck("nine bodies five audits",Object.keys(i.declarations).length===9&&i.audits.length===5);
 ck("no placeholders custom axioms or native decision",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("existing options unchanged",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ck("native remains unexecuted",subject.native==="UNEXECUTED"&&subject.direct_parent_native==="UNEXECUTED");
 ck("exact607 authority",core.accepted_count===607&&core.pairs.length===607&&H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("dependency exact607 authority",deps.core_sha256===H.sha256(f["authority/core607.json"])&&deps.current_accepted_count===607);
 for(const x of deps.suppliers){
  const s=f[x.path];
  ck("supplier full bytes "+x.module,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
  ck("supplier actual imports "+x.module,JSON.stringify(imports(s))===JSON.stringify(x.imports));
  if(x.accepted_tuple){const a=byCore.get(x.module);ck("exact accepted tuple "+x.module,!!a&&JSON.stringify(a)===JSON.stringify(x.accepted_tuple)&&a.source_sha256===x.sha256);}
  else{
   const p=x.independent_peer;ck("pending distinct from607 "+x.module,!byCore.has(x.module));
   ck("full pending supplier peer "+x.module,!!p&&typeof f[p.path]==="string"&&H.sha256(f[p.path])===p.sha256&&H.utf8(f[p.path]).length===p.bytes&&H.gitBlobOfText(f[p.path],H.utf8)===p.git_blob);
  }
 }
 ck("47 full suppliers",deps.suppliers.length===47);
 ck("27 accepted and20 pending suppliers",deps.suppliers.filter(x=>x.accepted_tuple).length===27&&deps.suppliers.filter(x=>!x.accepted_tuple).length===20);
 for(const a of api.project){const s=f[a.source_path];
  ck("API full source "+a.name,H.sha256(s)===a.source_sha256);
  ck("API exact text and hash "+a.name,s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
  ck("API complete declaration "+a.name,D(s,a.name,a.kind==="header"?"header":"body")===a.contract);
 }
 ck("83 complete project contracts",api.project.length===83);
 for(const a of api.standard){const s=f[a.source_path];
  ck("official standard source "+a.name,H.sha256(s)===a.source_sha256&&H.gitBlobOfText(s,H.utf8)===a.git_blob);
  ck("full official standard contract "+a.name,a.official_tag==="v4.19.0"&&s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
 }
 ck("six complete standard contracts",api.standard.length===6);
 for(const m of api.inherited_macros){
  ck("complete inherited macro "+m.name,H.sha256(f[m.source_path])===m.source_sha256&&f[m.source_path].includes(m.full_macro));
  ck("complete inherited private target "+m.name,api.project.some(a=>a.name===m.target_header_record&&a.kind==="header"));
 }
 ck("two exact inherited factor calls",source.includes("ffba_twelve_nine_nine_reverse_digits_cons 10 O 1")&&source.includes("ffba_twelve_nine_nine_reverse_digits_cons 1 A 0"));
 ck("no new private alias",!source.includes("mkPrivateNameCore")&&!/^macro /m.test(source));
 for(const a of parse("complete_headers.json")){
  ck("own full header "+a.name,D(source,a.name,"header")===a.header&&H.sha256(a.header)===a.header_sha256);
  ck("own full body "+a.name,D(source,a.name,"body")===a.body&&H.sha256(a.body)===a.body_sha256);
 }
 for(const a of parse("complete_definitions.json"))ck("own complete definition "+a.name,D(source,a.name,"body")===a.definition&&H.sha256(a.definition)===a.sha256);
 ck("seven definitions",parse("complete_definitions.json").length===7);
 const parent=f["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoPhaseFortyEightPullback.lean"];
 for(const p of parse("prior_result_preservation.json")){
  ck("retained whole prior header "+p.current,D(source,p.current,"header")===p.current_header&&D(parent,p.parent,"header")===p.parent_header&&p.exact_header_after_only_extension);
 }
 ck("complete actual Q46 terminal14",D(source,"TwoPhase46EarlierTrace","body").includes("Q 46=(14::10::O)++[14]"));
 ck("complete phase44 terminal16",D(source,"Phase44EarlierWords","body").includes("phase44OneResidual A=P++[16]"));
 ck("full phase46 original record retained",D(source,"Phase46FirstWords","body").includes("SixPhase46Sources W V A 1 0"));
 ck("full phase44 original record retained",D(source,"Phase44EarlierWords","body").includes("TwoFollowingSources (2::L) U"));
 ck("exact source maps",source.includes("O=N152CarrySeparation.NeutralRunInverse.aligned P 0 1")&&source.includes("A=N152CarrySeparation.NeutralRunInverse.aligned H 0 0"));
 ck("actual low and high residual inlets",D(source,"phase46TenResidual","body").includes("digits O 1")&&D(source,"phase46TenResidual","body").includes("digits O.reverse 1")&&D(source,"phase44OneResidual","body").includes("digits A 0")&&D(source,"phase44OneResidual","body").includes("digits A.reverse 0"));
 ck("same earlier L through literal Q43",source.includes("(h43old.symm.trans h43)")&&source.includes("have hLsame : L0=L"));
 ck("both old generic traces returned",source.includes("TwoLateZeroTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q"));
 ck("no new physical head premise",!D(source,"returning_phase43_two_phase46_pullback","header").includes("hAheads"));
 ck("parent actual following ports retained",D(source,"TwoPhase46EarlierTrace","body").includes("T.headD 0=0 ∧ exitCarry T.tail.reverse 1=0")&&D(source,"TwoPhase46EarlierTrace","body").includes("T.headD 0=4 ∧ exitCarry T.tail.reverse 1=1"));
 ck("full parent peer present",H.sha256(f["adopted_peers/phase48_pullback_cap_peer.json"])==="eb0b5f0186940c1e549fecc23bb6636a1f4869a3d4bd3fbc5a52acb0197246ff");
 ck("unexecuted draft preserved",parse("history/preflight_notes.json").initial_complete_draft_sha256===H.sha256(f["history/unexecuted_initial_complete_draft.lean.txt"])&&parse("history/preflight_notes.json").native_attempts===0);
 const seen=new Set(),accepted=new Set(),pending=new Set(),unresolved=[];
 function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=byCore.get(m),s=byModule.get(m);if(a){accepted.add(m);a.imports.forEach(visit);}else if(s){pending.add(m);s.imports.forEach(visit);}else unresolved.push(m);}
 i.imports.forEach(visit);
 ck("exact complete closure",unresolved.length===0&&accepted.size===279&&pending.size===20);
 for(const x of parse("input_bindings.json").files){const s=f[x.path];ck("fixed input "+x.path,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);}
 return {schema:"p196-phase46-pullback-author-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:[...accepted].sort(),pending:[...pending,subject.module].sort(),unresolved},execution:{compiler:0,checker:0,source:0,object:0,archive:0,accepted_replay:0,scalar_enumeration:0,ref:0}};
};