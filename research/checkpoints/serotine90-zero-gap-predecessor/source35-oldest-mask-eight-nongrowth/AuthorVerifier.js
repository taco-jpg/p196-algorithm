function verifyActual266MaskEight(input, U) {
  "use strict";
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const identity=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const valid=(raw,id)=>typeof raw==="string"&&same(identity(raw),id);
  const importList=raw=>[...raw.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const bareIdentity=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
  const file=kind=>input.files.find(f=>f.kind===kind);
  const source=file("lean_source").body,audit=file("full_imported_audit").body;
  const api=JSON.parse(file("full_api").body),types=JSON.parse(file("full_types").body),closure=JSON.parse(file("source_closure").body);
  const parentIndex=JSON.parse(input.parent.index.body);
  const parentClosure=JSON.parse(input.parent.files.find(f=>f.kind==="source_closure").body);
  const parentTypes=JSON.parse(input.parent.files.find(f=>f.kind==="full_types").body);
  const parentApi=JSON.parse(input.parent.files.find(f=>f.kind==="full_api").body);
  const supplierApi=JSON.parse(input.supplier.api.body);
  const sourceByModule=new Map(input.sources.map(s=>[s.module,s]));
  const target=api.target,pt=parentApi.targets[0],st=supplierApi.target;
  const parentSource=sourceByModule.get(pt.module).body;
  function publicCaller(h) {
    const first=/^(theorem\s+(\S+)|example)/.exec(h);
    if(!first)throw Error("public header");
    const start=first[0].length;let i=start;const args=[],groups=[];
    while(true) {
      while(/\s/.test(h[i]||"")&&i<h.length)i++;
      if(h[i]===":")return {args,groups,caller:h.slice(start,i+1),result:h.slice(i+1)};
      if(h[i]!=="(")throw Error("non-explicit caller at "+i);
      const begin=i;let depth=0;
      do {if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}while(depth&&i<h.length);
      if(depth)throw Error("caller unclosed");
      const body=h.slice(begin+1,i-1);let d=0,c=-1;
      for(let j=0;j<body.length;j++){if("([{".includes(body[j]))d++;if(")]}".includes(body[j]))d--;if(body[j]===":"&&d===0){c=j;break;}}
      if(c<0)throw Error("typed caller missing");
      args.push(...body.slice(0,c).trim().split(/\s+/));groups.push(h.slice(begin,i));
    }
  }
  function codeWithoutComments(raw) {
    let out="",depth=0,string=false,line=false,escape=false;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],n=raw[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}else if(c==="\n")out+="\n";continue;}
      if(string){out+=c;if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c==='"')string=false;continue;}
      if(c==="-"&&n==="-"){line=true;i++;continue;}
      if(c==="/"&&n==="-"){depth=1;i++;continue;}
      if(c==='"')string=true;out+=c;
    }
    return {code:out,balanced:depth===0&&!string};
  }
  const lex=codeWithoutComments(source),code=lex.code;
  const h=target.full_header,ph=input.parent.full_header,gh=input.supplier.full_header;
  const pcall=publicCaller(ph),call=publicCaller(h),gcall=publicCaller(gh);
  const module="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestMaskEightNongrowth";
  const name="original88_retained_oldest_mask_eight_nongrowth";
  const oldName="original88_retained_oldest_seventeen_mask_cover";
  const oldModule="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestSeventeenMaskCover";
  const genericModule="P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles";
  const genericName="ten_four_six_six_thirteen_incoming_profiles";
  const args=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
  const witnesses=["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z","r","R","s","S","sa","sb","sc","sd","se","sf","sg","s1","S1","s2","S2","s3","S3","s4","S4"];
  const extension=" ∧\n                (sb = 0 → sc = 0 → sd = 1 → se = 0 → sf = 0 →\n                  carry (columnSum s1 S1) S1 = 0)";
  const renamed=ph.replace("theorem "+oldName,"theorem "+name);
  const expectedHeader=renamed.slice(0,-3)+extension+renamed.slice(-3);
  add("input schema",input.schema==="p196-original18-mask-eight-first-clock-author-input-v1");
  add("trusted byte utility",valid(input.utility.body,input.utility.identity)&&input.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  add("six complete new artifacts",input.files.length===6&&new Set(input.files.map(f=>f.path)).size===6);
  for(const f of input.files)add("complete artifact "+f.kind,valid(f.body,f.identity));
  add("selected actual source identity",file("lean_source").identity.computed_git_blob==="60d53e1ced16aa5979e517e0cf335e5c48fd2330");
  add("selected full18 audit identity",file("full_imported_audit").identity.computed_git_blob==="a25f75e4ac555498d82980d4fa2d39228d32bcf8");
  add("literal parent265 source",parentIndex.source.computed_git_blob==="7b4f417937f35180cdda6575376bad942e0e53a4"&&valid(parentSource,parentIndex.source));
  add("complete parent index",valid(input.parent.index.body,input.parent.index.identity)&&input.parent.index.identity.computed_git_blob==="558db5ffc73b2645efc6b2d5a55921d7f7056674");
  for(const f of input.parent.files)add("held parent artifact "+f.kind,valid(f.body,f.identity));
  add("complete supplier index",valid(input.supplier.index.body,input.supplier.index.identity)&&input.supplier.index.identity.computed_git_blob==="534b398fc9eb4c6021f0d2b185135ab3ccd7e966");
  for(const key of ["api","full_types","audit"])add("held supplier "+key,valid(input.supplier[key].body,input.supplier[key].identity));
  add("selected full19 source",st.source.computed_git_blob==="3253404413adc5c599bfe6c6ef9eee2092a4f5cb"&&valid(sourceByModule.get(genericModule).body,st.source));
  add("selected full19 audit",input.supplier.audit.identity.computed_git_blob==="d436cc6258d199a8c4b57a577ebdc79eb47d42c3");
  add("one new endpoint eighteen explicit arguments",same(api.scope,{new_modules:1,full_endpoints:1,total_explicit_arguments:18})&&call.args.length===18);
  add("exact original18 argument order",same(call.args,args)&&same(pcall.args,args)&&same(target.arguments,args));
  add("complete original18 caller unchanged",call.caller===pcall.caller);
  add("complete parent header preserved",ph===parentTypes.types[0].full_header&&ph===pt.full_header&&parentSource.includes(ph+" := by\n"));
  add("single SAME-scope header extension",h===expectedHeader&&types.same_witness_extension===extension);
  add("full result literal in Lean source",source.split(h+" := by\n").length===2);
  add("full result literal in imported example",audit.split(h.replace("theorem "+name,"example")+" := by\n").length===2);
  add("full public type record",types.types.length===1&&types.types[0].full_header===h&&types.types[0].full_imported_header===h.replace("theorem "+name,"example"));
  add("literal full19 supplier interface",gh===st.full_header&&sourceByModule.get(genericModule).body.includes(gh+" := by\n")&&gcall.args.length===19&&same(gcall.args,input.supplier.arguments));
  add("literal supplier imported full19",input.supplier.audit.body.includes(gh.replace("theorem "+genericName,"example")+" := by\n"));
  add("only the two selected direct imports",same(importList(source),[oldModule,genericModule]));
  add("single theorem no private arithmetic",([...code.matchAll(/^theorem\s+/gm)].length===1)&&!/^private\s/m.test(code)&&!/\b(?:folded_step|nongrowing_cell|growing_successor_emission)\b/.test(code));
  add("balanced Lean comments and strings",lex.balanced);
  add("no proof bypass or new axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(code));
  add("literal source namespace",code.includes("namespace "+module+"\n")&&code.includes("\nend "+module+"\n"));
  add("resource and implicit settings unchanged",same([...source.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0]),[...parentSource.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0])));
  add("source audit axiom queries explicit",source.includes("#print axioms "+name+"\n")&&audit.includes("#print axioms "+module+"."+name+"\n"));
  const proof=source.slice(source.indexOf(h+" := by\n")+h.length+7,source.indexOf("\n#print axioms"));
  add("one parent invocation with all18 callers",proof.split(oldModule+"."+oldName).length===2&&proof.includes("      "+args.join(" ")+"\n"));
  add("one public classifier invocation",proof.split(genericModule+"."+genericName).length===2);
  add("no canonical row reconstructed",!/\b(?:canonical_predecessor|canonical_same_physical_row|canonical_orbit_predecessor)\b/.test(proof));
  add("outer retained decomposition literal",proof.includes("obtain ⟨hPrior,hAge,hFirst,hSelected⟩ := hAll"));
  const obtained=/obtain ⟨([^⟨⟩]+)⟩ := hSelected/.exec(proof);
  const obtainedTerms=obtained?obtained[1].split(",").map(s=>s.trim()):[];
  const pterms=input.parent.constructor_terms;
  const newConstructor=api.retention.new_constructor,newTerms=newConstructor.slice(1,-1).split(",").map(s=>s.trim());
  add("all265 parent selected terms extracted once",obtainedTerms.length===265&&same(obtainedTerms,pterms.slice(3)));
  add("all268 outer parent constructor terms literal",pterms.length===268&&parentSource.includes("  exact "+input.parent.constructor+"\n")&&input.parent.constructor===api.retention.old_constructor);
  add("only one appended constructor proof",newTerms.length===269&&same(newTerms.slice(0,-1),pterms)&&newTerms.at(-1)==="hMaskEightNongrowth"&&source.includes("  exact "+newConstructor+"\n"));
  add("same35 selected witnesses",same(api.retention.same_witness_names,witnesses)&&same(input.derivation.witnesses,witnesses)&&witnesses.every(v=>obtainedTerms.includes(v)));
  add("retention265 to266 without premise or row",api.retention.old_selected_terms===265&&api.retention.total_selected_terms===266&&api.retention.added_terms===1&&api.retention.new_caller_premises===0&&api.retention.new_canonical_rows===0);
  const guard="sb = 0 → sc = 0 → sd = 1 → se = 0 → sf = 0 →";
  add("only the guarded new clock",proof.includes(guard+"\n        carry (columnSum s1 S1) S1 = 0 := by")&&proof.includes("intro hbZero hcZero hdOne heZero hfZero"));
  for(let j=0;j<7;j++)add("literal SAME coefficient projection "+j,proof.split("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients").length===2);
  const normalizations=[
    ["hFirstBitZero","Nat.mul_zero,Nat.add_zero","hS1Raw"],
    ["hbZero","Nat.mul_zero,Nat.add_zero","hS2Raw"],
    ["hcZero","Nat.mul_zero,Nat.add_zero","hS3Raw"],
    ["hdOne","Nat.mul_one","hS4Raw"],
    ["heZero","Nat.mul_zero,Nat.add_zero","hS5Raw"],
    ["hfZero","Nat.mul_zero,Nat.add_zero","hS6Raw"]
  ];
  for(const [v,laws,raw] of normalizations)add("guard transport "+v,proof.includes("simpa only ["+v+","+laws+"] using "+raw));
  add("literal seven target values",same(api.actual_application.target_prefix,[10,4,6,6,13,7,8])&&same(input.derivation.selected_target_coefficients,[10,4,6,6,13,7,8]));
  add("retained target coefficient formula",ph.includes("[10,4+9*sa,6+9*sb,6+9*sc,4+9*sd,7+9*se,8+9*sf]"));
  add("same physical source admissibility",ph.includes("Admissible S1 (columnSum s1 S1)"));
  add("same exact width join",ph.includes("nextWidth (columnSum s1 S1) S1 = S"));
  add("same full output join",ph.includes("(∀ j, j < S → nextColumns (columnSum s1 S1) S1 j = columnSum s S j)"));
  add("canonical times already retained",ph.includes("Canonical (orbit 196 (t-25)) s S")&&ph.includes("Canonical (orbit 196 (t-26)) s1 S1"));
  add("derived room without caller guard",ph.includes("22 ≤ S")&&proof.includes("have hSRoom : 8 ≤ S := Nat.le_trans (by decide : 8 ≤ 22) hSLarge"));
  const actualCall="        (columnSum s1 S1) (columnSum s S) S1 S 0 0\n        hs1Adm hs1Width hs1Join hSRoom (by decide) (by decide)\n        hS0 hS1 hS2 hS3 hS4 hS5 hS6";
  add("all19 classifier arguments map to SAME edge",proof.includes(actualCall)&&same(api.actual_application.mapping,{q:"columnSum s1 S1",t:"columnSum s S",Q:"S1",T:"S",e:"0",f:"0"}));
  add("nongrowing projection returns exact clock",proof.includes("rcases hProfiles with hNongrowing | hGrowing\n    · exact hNongrowing.1")&&gh.includes("(carry q Q = 0 ∧ Q = T ∧"));
  add("six growing witnesses and eight conjunction fields",proof.includes("obtain ⟨_hClock, _hWidth, _a, _b, _c, _d, _z, _r,\n        _ha, _hb, _hc, _hd, _hz, _hr, _hCuts, hCases⟩ := hGrowing"));
  add("growing e0 arm explicitly requires f1",gh.includes("((e = 0 ∧ f = 1 ∧")&&proof.includes("have hImpossible : (0 : Nat) = 1 := hZero.2.1"));
  add("growing e1 arm explicitly requires e1",gh.includes("(e = 1 ∧\n")&&proof.includes("have hImpossible : (0 : Nat) = 1 := hOne.1"));
  add("both growing arms eliminated internally",proof.includes("rcases hCases with hZero | hOne")&&proof.match(/have hImpossible : \(0 : Nat\) = 1/g).length===2);
  add("literal imported full18 call",audit.includes("  exact @"+module+"."+name+"\n    "+args.join(" ")+"\n"));
  add("all72 complete source records",input.sources.length===72&&sourceByModule.size===72&&closure.nodes.length===72);
  for(const s of input.sources) {
    const node=closure.nodes.find(n=>n.module===s.module);
    add("complete selected source "+s.module,
      valid(s.body,bareIdentity(s))&&!!node&&same(bareIdentity(node),bareIdentity(s))&&same(importList(s.body),s.imports)&&same(node.imports,s.imports));
  }
  add("all70 parent nodes retained literally",parentClosure.nodes.length===70&&same(closure.nodes.slice(0,70),parentClosure.nodes));
  const expectedEdges=input.sources.flatMap(s=>s.imports.filter(m=>sourceByModule.has(m)).map(to=>({from:s.module,to})));
  const edgeKey=e=>e.from+"->"+e.to;
  add("exact112 project edges",closure.project_edges===112&&expectedEdges.length===112&&same(closure.edges.map(edgeKey).sort(),expectedEdges.map(edgeKey).sort()));
  add("all109 old project edges unchanged",same(closure.edges.slice(0,109),parentClosure.edges));
  const topo=closure.topological_build_order,rank=new Map(topo.map((m,i)=>[m,i]));
  add("complete dependency order",topo.length===72&&rank.size===72&&input.sources.every(s=>rank.has(s.module))&&expectedEdges.every(e=>rank.get(e.to)<rank.get(e.from)));
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of sourceByModule.get(m).imports)if(sourceByModule.has(d))visit(d);}visit(module);
  add("whole closure reachable from new consumer",seen.size===72);
  add("one fresh consumer selected",same(closure.new_source_build_order,[module])&&same(closure.selected_new_dependency_order,[genericModule,module]));
  add("Foundation-only public supplier",same(sourceByModule.get(genericModule).imports,["P196.Foundations.LychrelDigitSums"])&&sourceByModule.get("P196.Foundations.LychrelDigitSums").computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  add("historical repair overlays preserved",same(closure.inherited_source_selection_overlays,parentClosure.source_selection_overlays));
  add("RowIdentification selection preserved",same(closure.inherited_selected_RowIdentification,parentClosure.selected_RowIdentification));
  add("parent qualification preserved",same(closure.inherited_parent_qualification,parentClosure.qualification));
  add("new object and native authority remain absent",target.native===null&&target.object===null&&api.native===null&&api.runtime===null&&api.base_commit===null&&closure.native===null&&closure.runtime_context===null&&closure.base_commit===null&&api.supplier.native===null&&api.supplier.object===null);
  const inv=input.inverse;
  add("six whole creations four interface pairs",inv.creation_pairs.length===6&&inv.interface_transforms.length===4&&same(inv.counts,{complete_creation_pairs:6,complete_interface_pairs:4,complete_stages:10,complete_positions:10,literal_context_copies:1}));
  for(const p of [...inv.creation_pairs,...inv.interface_transforms]) {
    let x=p.before,ok=valid(p.before,p.before_identity)&&valid(p.after,p.after_identity);
    for(const s of p.stages){if(x.slice(s.position,s.position+s.before.length)!==s.before)ok=false;x=x.slice(0,s.position)+s.after+x.slice(s.position+s.before.length);}
    ok=ok&&x===p.after;
    for(const s of [...p.stages].reverse()){if(x.slice(s.position,s.position+s.after.length)!==s.after)ok=false;x=x.slice(0,s.position)+s.before+x.slice(s.position+s.after.length);}
    ok=ok&&x===p.before;
    if(p.path){const f=input.files.find(f=>f.path===p.path);ok=ok&&p.before===""&&!!f&&p.after===f.body;}
    add("whole forward and inverse "+p.label,ok);
  }
  add("all four full interface transformations bound",
    inv.interface_transforms[0].before===ph&&inv.interface_transforms[0].after===renamed&&
    inv.interface_transforms[1].after===h&&inv.interface_transforms[2].after===types.types[0].full_imported_header&&
    inv.interface_transforms[3].before===input.parent.constructor&&inv.interface_transforms[3].after===newConstructor);
  const context=inv.literal_correspondences[0];
  add("whole inherited opens and options literal",valid(context.body,context.identity)&&parentSource.slice(context.donor_start,context.donor_start+context.body.length)===context.body&&source.slice(context.source_start,context.source_start+context.body.length)===context.body);
  add("inverse retained265 to266 constructor accounting",inv.retained_constructor.old_outer_terms===268&&inv.retained_constructor.new_outer_terms===269&&same(inv.retained_constructor.old_terms,pterms)&&same(inv.retained_constructor.new_terms,newTerms));
  add("unchanged parent and supplier source identities",same(inv.parent_source_unchanged,parentIndex.source)&&same(inv.supplier_source_unchanged,st.source));
  add("no execution or authority claim",same(input.execution,{source_only:true,lean_executed:false,graph_recomputed:false,accepted_proofs_replayed:0,provider_requests:0,ref_actions:0,current_base:null,current_run:null}));
  return {
    schema:"p196-original18-mask-eight-first-clock-author-checks-v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",
    passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    scope:{new_modules:1,full_endpoints:1,total_explicit_arguments:18,old_selected_terms:265,total_selected_terms:266,same_witnesses:35,project_nodes:72,project_edges:112},
    source:file("lean_source").identity,audit:file("full_imported_audit").identity,
    checks,
    qualification:"Executable static byte/interface/closure/inverse checks only. No Lean elaboration, kernel replay, graph algorithm, native host or provider was executed. The public full19 supplier is applied without reproducing its proof."
  };
}
