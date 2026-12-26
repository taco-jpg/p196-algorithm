return function validate(input){
 const H=Function(input.helper+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
 const D=Function(input.extractor+";return declaration;")();
 const f=input.files,b=input.binding,c=input.commit,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const parse=p=>JSON.parse(f[p]);
 const source=f["RootEightPhaseFortyThreeTwoZeroCarryHeads.lean"],i=H.inspectLeanSource(source);
 const subj=parse("subject.json"),deps=parse("dependency_bindings.json"),api=parse("api_contracts.json");
 const core=parse("authority/core607.json"),byCore=new Map(core.pairs.map(x=>[x.module,x]));
 const byModule=new Map(deps.suppliers.map(x=>[x.module,x]));
 const imports=s=>Array.from(H.stripLeanCommentsAndStrings(s).matchAll(/^import\s+([^\n]+)$/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 ck("fixed source SHA",H.sha256(source)==="be64f9e5fb021515cda6b699c0f92c31f107a1c466dfeaeac7a9ee96ae6b1a4a");
 ck("fixed source Git",H.gitBlobOfText(source,H.utf8)==="da81669e744c9e40f4b976521da4084b2c75da11");
 ck("fixed source bytes",H.utf8(source).length===15323);
 ck("eight bodies",Object.keys(i.declarations).length===8);
 ck("five public audits",i.audits.length===5);
 ck("one direct c4 import",JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty"]));
 ck("no placeholders/custom axioms/native decision",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("unchanged options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ck("subject identities",subj.source_sha256===H.sha256(source)&&subj.source_git_blob===H.gitBlobOfText(source,H.utf8)&&subj.source_bytes===H.utf8(source).length);
 ck("accepted607 count",core.accepted_count===607&&core.pairs.length===607);
 ck("accepted607 core exact",H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&deps.core_sha256===H.sha256(f["authority/core607.json"]));
 for(const x of deps.suppliers){
  const s=f[x.path];
  ck("supplier text/hash "+x.module,typeof s==="string"&&H.sha256(s)===x.sha256);
  ck("supplier bytes/Git "+x.module,H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
  ck("supplier actual imports "+x.module,JSON.stringify(imports(s))===JSON.stringify(x.imports));
  if(x.accepted_tuple){
   const a=byCore.get(x.module);
   ck("accepted exact tuple "+x.module,!!a&&JSON.stringify(a)===JSON.stringify(x.accepted_tuple)&&a.source_sha256===x.sha256);
  }else{
   ck("pending distinct from607 "+x.module,!byCore.has(x.module));
   const p=x.independent_peer;
   ck("full pending peer "+x.module,!!p&&typeof f[p.path]==="string"&&H.sha256(f[p.path])===p.sha256&&H.utf8(f[p.path]).length===p.bytes&&H.gitBlobOfText(f[p.path],H.utf8)===p.git_blob);
  }
 }
 ck("45 full suppliers",deps.suppliers.length===45);
 ck("27 accepted tuples",deps.suppliers.filter(x=>x.accepted_tuple).length===27);
 ck("18 pending suppliers",deps.suppliers.filter(x=>!x.accepted_tuple).length===18);
 for(const a of api.project){
  const s=f[a.source_path];
  ck("project API source "+a.name,H.sha256(s)===a.source_sha256);
  ck("project API exact hash/text "+a.name,H.sha256(a.contract)===a.contract_sha256&&s.includes(a.contract));
  const actual=D(s,a.name,a.kind==="header"?"header":"body");
  ck("complete project declaration "+a.name,actual===a.contract);
 }
 ck("56 complete project APIs",api.project.length===56);
 for(const a of api.standard){
  const s=f[a.source_path];
  ck("official standard source "+a.name,H.sha256(s)===a.source_sha256&&H.gitBlobOfText(s,H.utf8)===a.git_blob);
  ck("official full contract "+a.name,a.official_tag==="v4.19.0"&&s.includes(a.contract)&&H.sha256(a.contract)===a.contract_sha256);
 }
 ck("six standard contracts",api.standard.length===6);
 const cons=api.standard.find(x=>x.name==="List.exists_cons_of_ne_nil");
 ck("full equation-style list decomposition",cons.contract===input.exists_cons.full_text);
 for(const a of api.inherited_macros){
  ck("retained inherited macro "+a.name,H.sha256(f[a.source_path])===a.source_sha256&&f[a.source_path].includes(a.full_macro));
  ck("private inherited target header "+a.name,api.project.some(x=>x.name===a.target_header_record&&x.kind==="header"));
 }
 ck("new source uses public APIs only",!source.includes("mkPrivateNameCore")&&!/^macro /m.test(source));
 for(const x of parse("complete_headers.json")){
  ck("own full header "+x.name,D(source,x.name,"header")===x.header&&H.sha256(x.header)===x.header_sha256);
  ck("own full body "+x.name,D(source,x.name,"body")===x.body&&H.sha256(x.body)===x.body_sha256);
 }
 for(const x of parse("complete_definitions.json"))ck("own definition "+x.name,D(source,x.name,"body")===x.definition&&H.sha256(x.definition)===x.sha256);
 ck("three definitions",parse("complete_definitions.json").length===3);
 const c4=f["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoSixty.lean"];
 for(const p of input.preservation){
  ck("old supplier physical header "+p.old,D(c4,p.old,"header")===p.old_header);
  ck("new physical header "+p.current,D(source,p.current,"header")===p.current_header);
  ck("literal retained result "+p.current,p.inverse_header===p.old_header&&p.literal_prefix_preserved);
 }
 const raw=D(source,"ZeroCarryFirstWords","body");
 ck("complete raw terminal16 and10 returned",raw.includes("twoFiftyResidual X=J++[16] ∧ twoFiftyTwoResidual Y 0=S++[10]"));
 ck("both literal aligned words returned",raw.includes("aligned R 0 0")&&raw.includes("aligned J 1 1"));
 ck("actual reverse ports returned",raw.includes("exitCarry R.reverse 0=0 ∧ exitCarry J.reverse 1=0"));
 ck("actual five following outlets",["exitCarry A.reverse 0","exitCarry B.reverse 0","exitCarry C.reverse 1","exitCarry D.reverse 1","exitCarry E.reverse 1"].every(x=>raw.includes(x)));
 ck("no new following nonempty premise",!/\(h(?:A|B|C|D|E)ne\s*:/.test(source));
 ck("same original Q51 port",source.includes("simpa only [h51,List.tail_cons] using hpzero"));
 ck("same p zero from definition",source.includes("have hp0 : p=0 := hpdef.trans hJzero"));
 ck("complete input witnesses saved",source.includes("have hkeep := hwords")&&source.includes("have hkeep := hsixty"));
 ck("parent c4 full peer adoption",H.sha256(f["adopted_peers/two_sixty_root_peer.json"])==="4cc851d3cc8850f300b090de3b20785751f87e5c3fc93bf591c17bced890e40e"&&f["adopted_peers/two_sixty_root_peer.json"]===input.c4_peer);
 ck("parent c4 source read identity",c4===input.c4_source);
 ck("parent91342 source read identity",f["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoSameJ.lean"]===input.same_j_source);
 const seen=new Set(),accepted=new Set(),pending=new Set(),unresolved=[];
 function visit(m){
  if(!m.startsWith("P196.")||seen.has(m))return;
  seen.add(m);
  const a=byCore.get(m),s=byModule.get(m);
  if(a){accepted.add(m);a.imports.forEach(visit);}
  else if(s){pending.add(m);s.imports.forEach(visit);}
  else unresolved.push(m);
 }
 i.imports.forEach(visit);
 ck("import closure complete",unresolved.length===0);
 ck("279 accepted reachable",accepted.size===279);
 ck("18 pending reachable before subject",pending.size===18);
 const rr=parse("reachability.json");
 ck("author closure matches actual imports",JSON.stringify([...accepted].sort())===JSON.stringify(rr.accepted)&&JSON.stringify([...pending,subj.module].sort())===JSON.stringify(rr.pending));
 ck("author current commit",c.sha==="a95ecae2283cc55e20f099457d954415ecefc894"&&b.commit===c.sha);
 ck("author tree and sole parent",c.commit.tree.sha===b.tree&&c.parents.length===1&&c.parents[0].sha==="655f2125c66e83333c95c65e7b3c32dcfd7f12b0");
 ck("author91 files",b.files.length===91&&c.files.length===91&&Object.keys(f).length===91);
 for(const x of b.files){
  const actual=c.files.find(z=>z.filename===x.repository_path),text=f[x.path];
  ck("current exact complete file "+x.path,!!actual&&actual.status==="added"&&actual.sha===x.git_blob&&H.sha256(text)===x.sha256&&H.utf8(text).length===x.bytes&&H.gitBlobOfText(text,H.utf8)===x.git_blob);
 }
 ck("complete total bytes",Object.values(f).reduce((n,s)=>n+H.utf8(s).length,0)===1590174&&b.total_bytes===1590174);
 return {schema:"p196-independent-source-api-data-checks/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:accepted.size,pending_suppliers:pending.size,pending_including_subject:pending.size+1,unresolved},author_validator_executed:false,execution:{compiler:0,checker:0,source:0,object_reads:0,archive_reads:0,accepted_replay:0,scalar_enumeration:0,ref:0}};
};