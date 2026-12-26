return function validate(input){
 const H=Function(input.helper+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
 const D=Function(input.extractor+";return declaration;")();
 const f=input.files,checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),parse=p=>JSON.parse(f[p]);
 const subject=parse("subject.json"),source=f[subject.filename],i=H.inspectLeanSource(source),deps=parse("dependency_bindings.json"),api=parse("api_contracts.json");
 const core=parse("authority/core607.json"),byCore=new Map(core.pairs.map(x=>[x.module,x])),byModule=new Map(deps.suppliers.map(x=>[x.module,x]));
 const imports=s=>Array.from(H.stripLeanCommentsAndStrings(s).matchAll(/^import\s+([^\n]+)$/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 const norm=s=>s.replace(/\s+/g," ").trim();
 ck("fixed exact source",H.sha256(source)==="c3caa7ae6953d10d927c85769c39c66dad532f648b819d95ebcf0ddc1f7d69fd"&&H.utf8(source).length===12154&&H.gitBlobOfText(source,H.utf8)==="ac6a210749020c0aaa4cb5d58a99c37d92f5fce0");
 ck("subject exact identities",subject.source_sha256===H.sha256(source)&&subject.source_git_blob===H.gitBlobOfText(source,H.utf8)&&subject.source_bytes===H.utf8(source).length);
 ck("sole exact direct import",JSON.stringify(i.imports)===JSON.stringify(deps.direct_imports)&&JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortySixNoNine"]));
 ck("ten bodies seven audits",Object.keys(i.declarations).length===10&&i.audits.length===7);
 ck("no proof bypass",! /\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("no new induction",! /\binduction\b/.test(H.stripLeanCommentsAndStrings(source)));
 ck("no new private macro",! /^macro\s/m.test(H.stripLeanCommentsAndStrings(source)));
 ck("existing options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ck("native remains unexecuted",subject.native==="UNEXECUTED"&&subject.direct_parent_native==="UNEXECUTED");
 ck("exact607 authority",core.accepted_count===607&&core.pairs.length===607&&H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("dependency authority",deps.current_accepted_count===607&&deps.core_sha256===H.sha256(f["authority/core607.json"]));
 ck("49 complete suppliers",deps.suppliers.length===49);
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
 ck("100 project and7 standard contracts",api.project.length===100&&api.standard.length===7);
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
 for(const x of parse("complete_headers.json")){
  ck("own exact header "+x.name,D(source,x.name,"header")===x.header&&H.sha256(x.header)===x.header_sha256);
  ck("own exact body "+x.name,D(source,x.name,"body")===x.body&&H.sha256(x.body)===x.body_sha256);
 }
 ck("no new definition body",parse("complete_definitions.json").length===0);
 const parentPath="support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoPhaseFortySixNoNine.lean";
 for(const x of parse("prior_result_preservation.json")){
  const old=D(f[parentPath],x.parent,"header"),cur=D(source,x.current,"header");
  ck("exact old physical header "+x.current,old===x.parent_header);
  ck("whole physical extension modulo whitespace "+x.current,norm(cur)===norm(old.replace("theorem "+x.parent,"theorem "+x.current).replace(/ :=$/," ∧ False :=")));
  const body=D(source,x.current,"body"),n=x.prior_predicates;
  const terms=Array.from({length:n},(_,j)=>j===0?"hprior.1":("hprior"+".2".repeat(j)+(j===n-1?"":".1")));
  const actual=/exact ⟨([\s\S]*?)⟩/.exec(body)?.[1].split(",").map(t=>t.trim());
  ck("complete old constructor "+x.current,actual&&JSON.stringify(actual)===JSON.stringify([...terms,"hfalse"]));
  const phase48Index=n-3;
  ck("same phase48 and final ports projections "+x.current,body.includes("hprior"+".2".repeat(phase48Index)+".1 hprior"+".2".repeat(n-1)));
 }
 const raw=D(source,"phase48_nine_one_impossible","header");
 ck("raw complete terminal4 premise",raw.includes("phase48ThirteenResidual (9::E)=(4::A)++[4]"));
 ck("raw same aligned word",raw.includes("E=N152CarrySeparation.NeutralRunInverse.aligned F 0 1"));
 ck("raw all three bounds explicit",["(hF : bounded F)","(hE : bounded E)","(hA : bounded A)"].every(x=>raw.includes(x)));
 ck("raw all three genuine outlets",["exitCarry F.reverse 1=1","exitCarry E.reverse 0=1","exitCarry A.reverse 0=1"].every(x=>raw.includes(x)));
 ck("raw no additional nonempty premise",!raw.includes("≠[]"));
 ck("E/A nil boundaries use reverse0",["have hEne : E≠[]","have hAne : A≠[]","change (0 : Nat)=1 at hh"].every(x=>source.includes(x)));
 ck("F nil boundary uses same E alignment",source.includes("have hFne : F≠[] := by\n    intro hnil\n    apply hEne")&&source.includes("digits,List.reverse_nil,List.zipWith_nil_left] using hEword"));
 ck("both complete factor sides retained",D(source,"phase48_nine_one_factor","header").includes("digits E 1++[2+exitCarry E 1]")&&source.includes("(0::(digits E.reverse 0).reverse)=A++[4]"));
 ck("same-R target bound bridge",source.includes("have hAsame : A0=A := (List.cons.inj (hRc.symm.trans hR)).2")&&source.includes("have hA : bounded A := by simpa only [hAsame] using hA0"));
 ck("actual A outlet supplier",source.includes("simpa only [h49,hR,List.tail_cons] using hports.2.1"));
 ck("actual high arm and literal cuts",["hrawPorts.2","have hG4 : G=4::F","have hB9 : B=9::E","simpa only [hB9,hR] using hres"].every(x=>source.includes(x)));
 ck("same scalar head connected to aligned head",source.includes("have he18 := phase48_nine_head_eighteen e a")&&source.includes("have heAligned : e=f%10+(f+exitCarry J.reverse 1)%10")&&source.includes("have he17 := phase48_aligned_high_head_bound f"));
 ck("phase46 survivor used unchanged",source.includes("exact two_phase48_four_actual_impossible Q h48 h46.1"));
 ck("first exclusion full previous False projection",D(source,"returning_phase43_second_ne_two","body").includes("exact hh"+".2".repeat(11)));
 ck("original interface full previous False projection",D(source,"returning_phase12_two_second9_second_ne_two","body").includes("exact hh"+".2".repeat(12)));
 ck("original terminal2/second9 hypotheses retained",D(source,"returning_phase12_two_second9_second_ne_two","header").includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&D(source,"returning_phase12_two_second9_second_ne_two","header").includes("(h9 : (Q 33).tail.headD 0=9)"));
 ck("full dce56 Root peer exact",H.sha256(f["adopted_peers/phase46_no_nine_root_peer.json"])==="f740665360e781349125044ab1cd1cf16af1ebef475efdb0dc5d96bf3d540e59");
 ck("full f93 Root peer retained",H.sha256(f["adopted_peers/phase46_pullback_root_peer.json"])==="d2d6c40b435ae4562cea0376428f8984a4a07c3b5b755bc58c5a77d350df851b");
 ck("full phase48 Cap peer retained",H.sha256(f["adopted_peers/phase48_pullback_cap_peer.json"])==="eb0b5f0186940c1e549fecc23bb6636a1f4869a3d4bd3fbc5a52acb0197246ff");
 ck("complete parent author binding exact",H.sha256(f["parent_source_publication_binding.json"])==="bbb103edb12e39df9055f6fd09dd95bae9df64323a2fc25d9f415674e2ce0c35");
 const pe=parse("parent_peer_current_commit_bindings.json");
 ck("parent peer actual current six-file map",pe.commit==="9ba55fd86ea81c596a1120a71018dde6ff8d67d6"&&pe.tree==="b278320c85c0cb15c3362387efd7dd41fa42d10a"&&pe.files.length===6&&pe.files.every(x=>x.full_readback==="EXACT_CURRENT_COMPLETE_ADDED_PATCH"));
 const seen=new Set(),accepted=new Set(),pending=new Set(),unresolved=[];
 function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=byCore.get(m),s=byModule.get(m);if(a){accepted.add(m);a.imports.forEach(visit);}else if(s){pending.add(m);s.imports.forEach(visit);}else unresolved.push(m);}
 i.imports.forEach(visit);
 ck("complete import closure",unresolved.length===0&&accepted.size===279&&pending.size===22);
 for(const x of parse("input_bindings.json").files){const s=f[x.path];ck("fixed input "+x.path,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);}
 return {schema:"p196-selected-k2-author-data-validation-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:[...accepted].sort(),pending:[...pending,subject.module].sort(),unresolved},execution:{compiler:0,checker:0,accepted_replay:0,object:0,archive:0,runtime:0,scalar_enumeration:0,ref:0}};
};