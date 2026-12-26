return function validate(input){
 const H=Function(input.helper+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
 const D=Function(input.extractor+";return declaration;")();
 const f=input.files,b=input.binding,c=input.commit,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const parse=p=>JSON.parse(f[p]);
 const source=f["RootEightPhaseFortyThreeTwoPhaseFortyEightPullback.lean"];
 const i=H.inspectLeanSource(source),subj=parse("subject.json"),deps=parse("dependency_bindings.json"),api=parse("api_contracts.json");
 const core=parse("authority/core607.json"),byCore=new Map(core.pairs.map(x=>[x.module,x])),byModule=new Map(deps.suppliers.map(x=>[x.module,x]));
 const imports=s=>Array.from(H.stripLeanCommentsAndStrings(s).matchAll(/^import\s+([^\n]+)$/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 ck("fixed source SHA",H.sha256(source)==="43d24a5e9ec5c95a5663a70a5b32be5738ef0be80fb529142f100f8c64ef9b56");
 ck("fixed source Git",H.gitBlobOfText(source,H.utf8)==="d788b6a31b33e9ac77f0d981ecee98d716150a96");
 ck("fixed source bytes",H.utf8(source).length===15627);
 ck("six complete proof bodies",Object.keys(i.declarations).length===6);
 ck("four public audits",i.audits.length===4);
 ck("one direct be64 import",JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroCarryHeads"]));
 ck("no placeholders custom axioms or native decision",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("same existing options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ck("subject identities",subj.source_sha256===H.sha256(source)&&subj.source_git_blob===H.gitBlobOfText(source,H.utf8)&&subj.source_bytes===H.utf8(source).length);
 ck("accepted607 exact authority",core.accepted_count===607&&core.pairs.length===607&&H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("dependency authority",deps.current_accepted_count===607&&deps.core_sha256===H.sha256(f["authority/core607.json"]));
 for(const x of deps.suppliers){
  const s=f[x.path];
  ck("full supplier source "+x.module,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
  ck("actual supplier imports "+x.module,JSON.stringify(imports(s))===JSON.stringify(x.imports));
  if(x.accepted_tuple){const a=byCore.get(x.module);ck("exact accepted tuple "+x.module,!!a&&JSON.stringify(a)===JSON.stringify(x.accepted_tuple)&&a.source_sha256===x.sha256);}
  else{
   const p=x.independent_peer;
   ck("pending distinct from607 "+x.module,!byCore.has(x.module));
   ck("full pending peer "+x.module,!!p&&typeof f[p.path]==="string"&&H.sha256(f[p.path])===p.sha256&&H.utf8(f[p.path]).length===p.bytes&&H.gitBlobOfText(f[p.path],H.utf8)===p.git_blob);
  }
 }
 ck("46 complete suppliers",deps.suppliers.length===46);
 ck("27 accepted and19 pending",deps.suppliers.filter(x=>x.accepted_tuple).length===27&&deps.suppliers.filter(x=>!x.accepted_tuple).length===19);
 for(const a of api.project){
  const s=f[a.source_path];
  ck("project API full source "+a.name,H.sha256(s)===a.source_sha256);
  ck("project API exact hash and text "+a.name,H.sha256(a.contract)===a.contract_sha256&&s.includes(a.contract));
  ck("complete project declaration "+a.name,D(s,a.name,a.kind==="header"?"header":"body")===a.contract);
 }
 ck("71 full project contracts",api.project.length===71);
 for(const a of api.standard){
  const s=f[a.source_path];
  ck("official retained standard source "+a.name,H.sha256(s)===a.source_sha256&&H.gitBlobOfText(s,H.utf8)===a.git_blob);
  ck("full standard contract "+a.name,a.official_tag==="v4.19.0"&&s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
 }
 ck("six official standard contracts",api.standard.length===6);
 for(const a of api.inherited_macros){
  ck("complete inherited macro "+a.name,H.sha256(f[a.source_path])===a.source_sha256&&f[a.source_path].includes(a.full_macro));
  ck("exact inherited private target "+a.name,api.project.some(x=>x.name===a.target_header_record&&x.kind==="header"));
 }
 ck("no new private alias construction",!source.includes("mkPrivateNameCore")&&!/^macro /m.test(source));
 ck("one inherited private macro call",api.new_source_private_api_invocations.length===1&&source.includes("ffba_twelve_nine_nine_reverse_digits_cons 13 B 0"));
 for(const x of parse("complete_headers.json")){
  ck("own full header "+x.name,D(source,x.name,"header")===x.header&&H.sha256(x.header)===x.header_sha256);
  ck("own full body "+x.name,D(source,x.name,"body")===x.body&&H.sha256(x.body)===x.body_sha256);
 }
 for(const x of parse("complete_definitions.json"))ck("own complete definition "+x.name,D(source,x.name,"body")===x.definition&&H.sha256(x.definition)===x.sha256);
 ck("five complete new definitions",parse("complete_definitions.json").length===5);
 const parent=f["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoZeroCarryHeads.lean"];
 ck("exact already reviewed parent source",parent===input.parent_source&&H.sha256(parent)==="be64f9e5fb021515cda6b699c0f92c31f107a1c466dfeaeac7a9ee96ae6b1a4a");
 ck("parent full peer adopted unchanged",f["adopted_peers/two_zero_carry_heads_cap_peer.json"]===input.parent_peer&&H.sha256(input.parent_peer)==="e6985792fd059e89aeb145140a568fc6763a98d4322d92fab9f317217d38092c");
 for(const x of input.preservation){
  ck("literal previous physical header "+x.current,D(source,x.current,"header")===x.current_header&&D(parent,x.parent,"header")===x.parent_header&&x.header_exact_after_sole_extension);
 }
 const src=D(source,"Phase48ThirdSources","body");
 ck("complete terminal4 and aligned word returned",src.includes("sixPhase48Residual Y 5=(9::R)++[4]")&&src.includes("Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1"));
 ck("shortened complete residual returned",src.includes("phase48ThirteenResidual B=R++[4]"));
 ck("actual G low0 high1 map",src.includes("B=N152CarrySeparation.NeutralRunInverse.aligned G 0 1"));
 ck("actual G reverse inlet1 reset",src.includes("exitCarry G.reverse 1=0"));
 ck("F and E may be empty",!/\b[FE]\s*≠\[\]/.test(src));
 ck("raw source decompositions and actual target4",["Z=6::G","Y=13::B","G=g::F","B=b::E","R=4::A"].every(x=>src.includes(x)));
 const ports=D(source,"Phase48ThirdPorts","body");
 ck("actual lower ports",ports.includes("Z.tail.headD 0=0 ∧ exitCarry Z.tail.tail.reverse 1=0")&&ports.includes("Y.tail.headD 0=0 ∧ exitCarry Y.tail.reverse 0=0"));
 ck("actual upper ports",ports.includes("Z.tail.headD 0=4 ∧ exitCarry Z.tail.tail.reverse 1=1")&&ports.includes("Y.tail.headD 0=9 ∧ exitCarry Y.tail.tail.reverse 0=1"));
 const oldPorts=D(f["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoLateZero.lean"],"TwoLateZeroPorts","body");
 ck("fourteen prior actual port fields",(oldPorts.match(/∧/g)||[]).length===13);
 ck("physical same-R identification",source.includes("congrArg List.tail (h49word.symm.trans h49)"));
 ck("physical phase49 following carry and phase50 third",source.includes("exitCarry (Q 49).tail.tail.tail.reverse 0=1")&&source.includes("(Q 50).tail.tail.headD 0=9"));
 ck("both old traces saved",source.includes("have hLateKeep := hlate")&&source.includes("have hHeadsKeep := hheads"));
 ck("original full phase48 record saved",source.includes("have h48keep := h48"));
 ck("preflight histories remain unexecuted",parse("history/preflight_corrections.json").status==="UNEXECUTED_SOURCE_PREPARATION_ONLY"&&parse("history/preflight_corrections.json").native_failures===0);
 ck("all six independent body reviews",input.body_reviews.length===6&&input.body_reviews.every(x=>x.decision==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&x.body_sha256===H.sha256(D(source,x.name,"body"))));
 const seen=new Set(),accepted=new Set(),pending=new Set(),unresolved=[];
 function visit(m){
  if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);
  const a=byCore.get(m),s=byModule.get(m);
  if(a){accepted.add(m);a.imports.forEach(visit);}
  else if(s){pending.add(m);s.imports.forEach(visit);}
  else unresolved.push(m);
 }
 i.imports.forEach(visit);
 const rr=parse("reachability.json");
 ck("complete import closure",unresolved.length===0);
 ck("279 accepted and19 pending reachable",accepted.size===279&&pending.size===19);
 ck("author closure equals exact imports",JSON.stringify([...accepted].sort())===JSON.stringify(rr.accepted)&&JSON.stringify([...pending,subj.module].sort())===JSON.stringify(rr.pending));
 ck("exact current author commit and parent",c.sha==="e1b372a24ff3ac37bf1546e415d8c6eced20a285"&&b.commit===c.sha&&c.parents.length===1&&c.parents[0].sha==="6f92c34234c44fd64fb8fabeb18bc0d001f26503");
 ck("exact current tree",c.commit.tree.sha===b.tree&&b.tree==="f8ee9f2fbecc41b93b53ef6435403a83af022bb3");
 ck("all99 current files",b.files.length===99&&c.files.length===99&&Object.keys(f).length===99);
 for(const x of b.files){
  const a=c.files.find(z=>z.filename===x.repository_path),s=f[x.path];
  ck("exact full current file "+x.path,!!a&&a.status==="added"&&a.sha===x.git_blob&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
 }
 ck("exact1637529 bytes",Object.values(f).reduce((n,s)=>n+H.utf8(s).length,0)===1637529&&b.total_bytes===1637529);
 ck("all99 independent readbacks",input.readbacks.length===99&&input.readbacks.every(x=>x.exact)&&new Set(input.readbacks.map(x=>x.path)).size===99);
 return {schema:"p196-phase48-independent-source-api-data-checks/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:accepted.size,pending_suppliers:pending.size,pending_including_subject:pending.size+1,unresolved},author_validator_executed:false,execution:{compiler:0,checker:0,source:0,object_reads:0,archive_reads:0,accepted_replay:0,scalar_enumeration:0,ref:0}};
};