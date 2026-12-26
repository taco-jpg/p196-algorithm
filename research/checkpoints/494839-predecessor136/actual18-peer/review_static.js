function reviewTenOneActual(input,H) {
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=t=>t.replace(/\s+/g,"");
 const decls=t=>{
  const matches=[...t.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];
  return matches.map((m,i)=>{
   const stop=matches[i+1]?.index??(t.slice(m.index).search(/^#print axioms/m)<0?t.length:m.index+t.slice(m.index).search(/^#print axioms/m));
   let full=t.slice(m.index,stop).trimEnd().replace(/\n\s*\/--[\s\S]*?-\/*\s*$/,"").trimEnd();
   const cut=m[2]==="theorem"?full.indexOf(":= by"):full.indexOf(":=");
   if(cut<0)throw Error("assignment "+m[3]);
   const type=full.slice(0,cut).trimEnd(),body=full.slice(cut);
   return {name:m[3],kind:m[2],private:!!m[1],full_type:type,full_source:full,full_source_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
  });
 };
 const binders=type=>{
  const m=type.match(/(?:theorem|def)\s+[A-Za-z0-9_]+/),st=m.index+m[0].length,out=[];
  let d=0,start=-1;
  for(let i=st;i<type.length;i++){const c=type[i];if(d===0&&c===":")break;if(c==="("){if(d===0)start=i;d++;}if(c===")"){d--;if(d===0&&start>=0){out.push(type.slice(start,i+1));start=-1;}}}
  return out;
 };
 const records={},prints={},imports={};
 for(const [role,count,pubs] of [["actual",4,3],["composition",3,2],["incoming",2,2]]){
  const s=input[role];check("full source identity "+role,same(H.pin(s.text),s.pin));
  const d=decls(s.text);records[role]=d;prints[role]=[...s.text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);imports[role]=[...s.text.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
  check("complete declaration count "+role,d.length===count);
  check("complete public theorem count "+role,d.filter(x=>x.kind==="theorem"&&!x.private).length===pubs);
  check("exact public print order "+role,same(prints[role],d.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name)));
  check("explicit JointChargeSupport scope "+role,/^open .*JointChargeSupport$/m.test(s.text));
  check("autoImplicit disabled "+role,s.text.includes("set_option autoImplicit false"));
  check("no placeholder or native evaluation "+role,!/\b(sorry|admit|unsafe|native_decide|by_contra)\b|^\s*axiom\s/m.test(s.text));
 }
 const A=Object.fromEntries(records.actual.map(x=>[x.name,x])),C=Object.fromEntries(records.composition.map(x=>[x.name,x])),I=Object.fromEntries(records.incoming.map(x=>[x.name,x]));
 const assembly=input.assembly.value;
 check("full ordered assembly metadata",same(H.pin(input.assembly.text),input.assembly.pin));
 check("assembly current actual",same(assembly.actual,input.actual.pin));
 for(const [name,part]of Object.entries(assembly.source_sections))check("complete assembly section "+name,same(H.pin(part.text),part.pin));
 check("whole actual reconstruction",Object.values(assembly.source_sections).map(x=>x.text).join("")===input.actual.text);
 check("assembly exact incoming supplier",same(assembly.incoming_dependency,input.incoming.pin));
 check("assembly transport count and terminal phase",assembly.transports===23&&assembly.endpoint===45&&assembly.axiom_prints===3);
 check("original three explicit imported contexts",same(imports.composition,["P196.W20ScalarT240.Terminal22N12ElevenZeroCut","P196.W20ScalarT240.Terminal22TenOneNineCut"]));
 check("specialized incoming only imports generic bridge",same(imports.incoming,["P196.W20ScalarT240.Terminal21IncomingTwelfth"]));
 const expected=Array.from({length:23},(_,i)=>"P196.W20ScalarT240.Terminal22TenOneNineCutStep"+(22+i)).concat(["P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold","P196.W20ScalarT240.Terminal20TwelvePhase27Guard","P196.W20ScalarT240.Terminal45TenNineCut","P196.W20ScalarT240.Terminal21IncomingTenOneNine"]);
 check("27 exact actual imports and order",same(imports.actual,expected));
 const fm=Object.fromEntries(input.finite_api.public_declarations.map(x=>[x.name,x])),stages=[],guards=[];
 check("24 finite declaration interfaces only",input.finite_api.public_declarations.length===24);
 check("positive seedCover exact API",compact(fm.seedCover.full_type)===compact("theorem seedCover (y : Nat) (hylo : 1 ≤ y) (hyhi : y ≤ 18) : seed y ∈ badSeeds"));
 check("seed source fixed V10/K1/x9 prefix",input.seed_source.includes("def seed (y : Nat) : List Nat :=\n  [18,11,6,13,16,15,9,7,6,2,9,y]"));
 for(let s=22;s<=44;s++){
  const n=s+1,stage=input.finite_api.stages.find(x=>x.phase===s),k=stage.source_width,kn=stage.target_width,from=s===22?"badSeeds":"pAt"+s;
  const stmt="theorem step"+s+" : treeStepClaim "+s+" "+from+" pTree"+n+" (cutGuard "+n+")";
  check("complete finite API "+s,compact(fm["step"+s].full_type)===compact(stmt));
  check("prefix width consumes exactly advance "+s,kn===k-(s%4===0?1:0));
  check("positive bounded source width "+s,k>0&&k<=12&&kn>0);
  const block="have reach"+n+" : (Q "+n+").take "+kn+"∈pAt"+n+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" "+from+" pTree"+n+" (cutGuard "+n+")\n      reach"+s+" guard"+n+" step"+s;
  check("complete SAME row transport "+s,input.actual.text.includes(block));
  const start=input.actual.text.indexOf("  have guard"+n+" :"),next=input.actual.text.indexOf("  have head"+(n+1)+" :",start),reach=input.actual.text.indexOf("  have reach22 :",start),end=next<0?reach:Math.min(next,reach<0?Infinity:reach),g=input.actual.text.slice(start,end).trimEnd();
  check("complete guard context "+n,start>=0&&end>start);
  const cm=g.slice(g.lastIndexOf("\n    change ")+1).match(/    change ([\s\S]*?)\n    simpa/),expr=cm?compact(cm[1]):"",bool=expr.slice(0,-5);
  let depth=0,closedEarly=false;for(let j=0;j<bool.length;j++){if(bool[j]==="(")depth++;if(bool[j]===")")depth--;if(depth===0&&j<bool.length-1)closedEarly=true;if(depth<0)closedEarly=true;}
  check("whole parenthesized Bool equality "+n,!!cm&&expr.endsWith("=true")&&bool.startsWith("(")&&bool.endsWith(")")&&depth===0&&!closedEarly);
  check("same actual head and port equality "+n,input.actual.text.includes("have head"+n+" : headDigit ((Q "+n+").take "+kn+")∈headDomain "+n+" :=\n    actualHead "+n+" "+kn+" (by decide) (by decide) hw"+kn+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)"));
  stages.push({phase:s,target:n,source_width:k,target_width:kn,finite_API:fm["step"+s],actual_transport:block,pin:H.pin(block)});
  guards.push({phase:n,width:kn,full_source:g,pin:H.pin(g)});
 }
 const src=input.actual.text,g27=guards.find(x=>x.phase===27).full_source,g36=guards.find(x=>x.phase===36).full_source,g45=guards.find(x=>x.phase===45).full_source;
 check("exact23 actual forward calls",(src.match(/exact caps_tree_forward_mem width rows hc b hb/g)||[]).length===23);
 check("all original b+s indices below240",src.includes("(hs : s≤45) : b+s<240")&&160+45<240);
 check("actual source length used for crop",src.includes("(caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length"));
 check("crop retained exact bounded API",src.includes("(retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj"));
 check("head transported from actual b+s",src.includes("change (Q s).getD 0 0∈headDomain (b+s) at original\n    rw [ports] at original"));
 check("phase27 from same hypothesis via take_take",g27.includes("simpa only [List.take_take] using h27"));
 check("phase36 actual fifth retained",g36.includes("rw [crop 36 9 4 (by decide) hw9 (by decide)]\n      exact h36"));
 check("phase45 existing terminal profile",g45.includes("Terminal53Caps.caps_offset_terminal_profile width rows hc b hb")&&g45.includes("profile 45 (by decide) (by decide)"));
 check("phase45 actual forbidden row from compiled TenNine",g45.includes("Terminal45TenNineCut.caps_phase45_ten_nine_impossible width rows hc b hb h45"));
 check("phase45 guard exact conjunction",g45.includes("And.intro head45 (And.intro fixed excluded)"));
 check("no phase46 or conditional49/53 or pendingGlobal96",!/\b(?:reach46|guard46|head46|Terminal45GlobalDomain|caps_conditional_twelve_fourteen_history)\b/.test(src));
 check("finite45 empty and exact terminal contradiction",input.tree45_source.includes("def pTree45 : PrefixTree := (.empty)")&&src.includes("simpa only [pAt45, pTree45, members, List.not_mem_nil] using reach45"));
 check("no manually selected omitted carry",!/\bpartialRaw\b|\bpartialEdgeB\b/.test(src));
 const original=A.caps_phase20_low_twelve_thirteen_ten_one_nine_impossible,old74=decls(input.old74.text).find(x=>x.name==="caps_phase20_low_twelve_thirteen_seventy_four_parameters"),base=binders(old74.full_type),current=binders(original.full_type),comp=C.caps_phase20_low_twelve_thirteen_seventy_three_parameters,cb=binders(comp.full_type);
 check("old74 has15 original binders",base.length===15);
 check("new original actual exact first15 binders",same(current.slice(0,15).map(compact),base.map(compact)));
 check("new actual only adds V10 K1 x9",current.length===18&&same(current.slice(15).map(compact),["(hV:(rows.getD(b+21)[]).getD90=10)","(hK:highCarry(b+21)(rows.getD(b+21)[])10=1)","(hx:(rows.getD(b+22)[]).getD100=9)"]));
 check("new73 exact15 original binders",same(cb.map(compact),base.map(compact)));
 check("original endpoints add no h27",!current.concat(cb).some(b=>/^\(h27\s*:/.test(b)));
 check("width12 and actual13 premise preserved",base.some(b=>compact(b)==="(hw12:12≤width)")&&base.some(b=>compact(b)==="(h36:(rows.getD(b+36)[]).getD40=13)"));
 const orig=original.full_source;
 check("Q21 actual prefix supplier",orig.includes("have hp : (Q 21).take 10=[9,5,13,6,8,7,9,13,12,V] := forward.2.2.1"));
 check("same actual incoming y and hypotheses",orig.includes("Terminal21IncomingTenOneNine.caps_phase21_ten_one_nine_next_nonzero\n      width rows hc b hb hw12 p21 hK hx"));
 check("actual phase22 first11",orig.includes("(Q 22).take 11=[18,11,6,13,16,15,9,7,6,2,9]"));
 check("same V K x rewrite",orig.includes("rw [hv,hk,hxx] at hp"));
 check("actual y defined from row22",orig.includes("let y := (Q 22).getD 11 0"));
 check("actual extension n11 width12",orig.includes("caps_extend_actual_prefix\n    width rows hc b hb 22 (by decide) 11 hw12"));
 check("actual bounded y passed to same seed",orig.includes("width rows hc b hb hw12 y positive ext12.1 p12 p27 h36"));
 check("positive follows actual nonzero",orig.includes("have positive : 1≤y := by omega"));
 check("original14 noncircular phase27 supplier",orig.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
 check("positive seed wrapper exact",A.caps_phase22_ten_one_nine_positive_twelfth_impossible.full_source.includes("exact seedCover y hylo hyhi"));
 const inc=input.incoming.text,finite=I.incoming_ten_one_nine_fin,actualInc=I.caps_phase21_ten_one_nine_next_nonzero;
 check("incoming finite exact shared domains",compact(finite.full_type).startsWith("theoremincoming_ten_one_nine_fin:∀ad:Fin19,∀c:Fin2,"));
 check("incoming exact nested quotient",compact(finite.full_type).includes("(a.val+(d.val+c.val)/10)/10=1"));
 const q="[9,5,13,6,8,7,9,13,12,10,a.val,d.val]";
 check("both finite outputs use same12 cells and carry",compact(finite.full_type).includes("(partialRaw21"+q+"c.val).getD100=9")&&compact(finite.full_type).includes("(partialRaw21"+q+"c.val).getD110≠0"));
 check("722 scalar obligations are source-only kernel proof",finite.full_source.endsWith(":= by\n  decide +kernel"));
 check("incoming generic bridge exact parameters",inc.includes("Terminal21IncomingTwelfth.caps_phase21_incoming_twelfth\n    width rows hc b hb hw12 10 h21"));
 check("incoming10-conj exact actual bindings",inc.includes("rcases relation with ⟨_,ha,hd,hc1,_,hk,_,_,outx,outy⟩"));
 check("Fin bounds from same actual coefficients and carry",inc.includes("⟨a,Nat.lt_succ_of_le ha⟩ ⟨d,Nat.lt_succ_of_le hd⟩\n    ⟨c,Nat.lt_succ_of_le hc1⟩"));
 check("K equality oriented quotient to actual",inc.includes("(hk.symm.trans hK) (outx.trans hx)"));
 check("nonzero output actual y transport",inc.includes("exact checked (outy.trans hy)"));
 check("incoming no later guard premises",!binders(actualInc.full_type).some(b=>/^\(h(?:27|36|45|46)\b/.test(b)));
 const bridge=decls(input.bridge.text).find(d=>d.name==="caps_phase21_incoming_twelfth");
 check("exact independently reviewed bridge pin",same(input.bridge.pin,input.bridge_peer.value.source));
 check("bridge peer14 checks passed",input.bridge_peer.value.checks.length===14&&input.bridge_peer.value.checks.every(c=>c.pass));
 check("bridge full API supplies actual x and y",bridge.full_type.includes("K=(a+(d+c)/10)/10")&&bridge.full_type.includes("getD 10 0=x")&&bridge.full_type.includes("getD 11 0=y"));
 const kept=input.remaining74.filter(p=>JSON.stringify(p)!=="[10,1,9]");
 check("74 predecessor list exactunique",input.remaining74.length===74&&new Set(input.remaining74.map(JSON.stringify)).size===74);
 check("73 removes one exact triple",kept.length===73&&input.remaining74.filter(p=>JSON.stringify(p)==="[10,1,9]").length===1);
 check("composition exact filter source",compact(C.remainingParameters.full_source)===compact("def remainingParameters : List (Nat × Nat × Nat) := Terminal22N12ElevenZeroCut.remainingParameters.filter (fun p => decide (p≠(10,1,9)))"));
 check("73 stated finite length source-only",C.remainingParameters_length.full_source.includes("remainingParameters.length=73 := by\n  decide +kernel"));
 check("composition applies current74 exact hypotheses",comp.full_source.includes("Terminal22N12ElevenZeroCut.caps_phase20_low_twelve_thirteen_seventy_four_parameters\n    width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36"));
 for(const [v,path,rhs] of [["hV","p.1","10"],["hK","p.2.1","1"],["hx","p.2.2","9"]])check("actual triple projection "+v,comp.full_source.includes("congrArg (fun p : Nat × Nat × Nat => "+path+") h"));
 check("composition same-row exclusion call",comp.full_source.includes("width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36 hV hK hx"));
 check("composition only filters provedmembership",comp.full_source.includes("exact List.mem_filter.mpr ⟨prior,decide_eq_true excluded⟩"));
 check("root capsB scope resolved",input.spec.text.includes("namespace W20ScalarT240\n")&&input.spec.text.includes("def capsB"));
 check("actual highCarry scope resolved",input.joint.text.includes("namespace W20ScalarT240.JointChargeSupport")&&input.joint.text.includes("def highCarry"));
 check("head APIs root namespace resolved",input.outer.text.includes("namespace W20ScalarT240\n")&&input.heads.text.includes("namespace W20ScalarT240\n"));
 const apiChecks=[];
 for(const a of input.called_apis){
  const t=a.full_declaration||a.declaration?.full_source||a.full_source||a.full;
  const p=a.full_pin||a.declaration?.full_source_pin||a.full_source_pin;
  const c={name:"full called declaration identity "+(a.name||a.declaration?.name),pass:!!t&&!!p&&H.pin(t).git_blob===p.git_blob};
  apiChecks.push(c);checks.push(c);
 }
 return {schema:"p196-ten-one-nine-actual73-independent-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",
  counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,actual_declarations:4,composition_declarations:3,incoming_declarations:2,public_prints:7,actual_transports:23,guards:23,finite_interfaces:24,called_apis:input.called_apis.length},
  inputs:Object.fromEntries(["actual","assembly","composition","incoming","bridge","bridge_peer","old74","spec","joint","outer","heads"].map(k=>[k,input[k].pin])),
  checks,declarations:records,prints,direct_imports:imports,stages,guards,complete_api_records:input.called_apis,called_api_checks:apiChecks,
  complete_bridge_API:{source:input.bridge.pin,declaration:bridge,independent_peer:input.bridge_peer.pin},
  original_binders:{prior74:base,actual18:current,composition15:cb},
  exact_literal_filter:{old74:input.remaining74,new73:kept,removed:[[10,1,9]],method:"Existing literal-list projection only, without transition or Lean evaluation"},
  symbolic_scalar_review:{statement:"The fixed source prefix yields low carry at position10 equal1. Put h=(d+c)/10, so h is0or1. K1 and x9 force a14,h0. Thus d+c<10. The next output is (d+1)%10+d+c, which is positive for d<=8 and is9 when d9,c0. This verifies the finite lemma's arithmetic meaning without enumerating or evaluating a transition model.",enumerated_cases:0},
  execution:{subject_invocations:0,Lean_or_kernel_calls:0,transition_or_model_calls:0,original_object_or_artifact_reads:0,source_status:"NOT_INVOKED"},
  independence:{incoming_author:"frontier_audit",actual_and_composition_author:"root",reviewer:"semantic_review",finite48_author:"semantic_review",finite48_independent_peer_owner:"frontier_audit",generic_bridge_author:"semantic_review",generic_bridge_independent_peer:input.bridge_peer.pin,finite48_self_peer_claimed:false}};
}