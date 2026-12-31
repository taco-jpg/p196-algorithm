function runW14IntegrationPeer(I) {
  const H=new Function(I.hash_helper.body)();
  const U=new Function(I.source_parser.body+"\nreturn {compact,header,argumentsOf,terms,imports,theoremNames};")();
  const checks=[],bindings=[],preservation=[],graph_summary={};
  const compact=U.compact,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
  function pin(id,body,p){same(id,H.pin(body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
  function decl(s,kind,n){const a=s.indexOf(kind+" "+n);if(a<0)throw Error("Missing declaration "+n);const re=/^(?:(?:private|protected)\s+)?(?:def|theorem|end|#print)\b/gm;re.lastIndex=a+kind.length+1;const m=re.exec(s);return s.slice(a,m?m.index:s.length).trim();}
  function body(s,n){const d=decl(s,"def",n),k=d.indexOf(":=");if(k<0)throw Error("Missing definition body "+n);return d.slice(k+2).trim();}
  function examples(s){return [...s.matchAll(/^example\b([\s\S]*?)(?=^example\b|^#print\b|$(?![\s\S]))/gm)].map(m=>m[1].trim());}
  function prints(s){return [...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);}
  function clean(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
  function outer(s){s=s.trim();if(s[0]!=="(")return false;let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return i===s.length-1;}return false;}
  function strip(s){s=s.trim();while(outer(s))s=s.slice(1,-1).trim();return s;}
  function conjunctions(s){s=strip(s);let a=0,d=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(d===0&&(s[i]==="∀"||s[i]==="∃"))break;if(s[i]==="∧"&&d===0){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());return out;}
  function left(s){return conjunctions(s)[0];}
  function splitMarker(s,m){const k=s.indexOf(m);if(k<0)throw Error("Missing marker "+m);return[s.slice(0,k+m.length),s.slice(k+m.length).trim()];}
  function section(s,start,end){const a=s.indexOf(start);if(a<0)throw Error("Missing section "+start);const b=s.indexOf(end,a+start.length);if(b<0)throw Error("Missing section end "+end);return s.slice(a,b);}
  function names(s,marker){const a=s.indexOf(marker);if(a<0)throw Error("Missing pattern "+marker);const b=s.indexOf("⟩",a);return s.slice(a+marker.length,b).replace(/\s/g,"").split(",");}
  same("subject.packet.selected_git",I.subject_packet.pin.git_blob,"51c9259753fb32c907a85de8f478ac9a9ea76826");
  pin("subject.packet.whole_identity",I.subject_packet.body,I.subject_packet.pin);
  const M=JSON.parse(I.subject_packet.body),files=Object.fromEntries(I.payloads.map(f=>[f.path,f]));
  same("payload.unique_paths",Object.keys(files).length,I.payloads.length);
  same("payload.complete_manifest_paths",I.payloads.map(f=>f.path).sort(),M.payloads.map(f=>f.path).sort());
  for(const f of M.payloads){pin("payload."+f.path,files[f.path].body,f);same("payload.descriptor."+f.path,files[f.path].pin,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});}
  pin("utility.hash",I.hash_helper.body,I.hash_helper.pin);pin("utility.parser",I.source_parser.body,I.source_parser.pin);
  same("utility.hash_original_git",I.hash_helper.pin.git_blob,"7d7b238906d71611d127b26f82e32e94647fed9b");
  for(const r of I.retained_peer_records)pin("retained_peer."+r.key,r.body,r.pin);
  const A=JSON.parse(files["checks/author_inputs.json"].body),P=JSON.parse(files["dependency_plan.json"].body),C=JSON.parse(files["contracts.json"].body);
  same("inputs.literal_plan",A.plan,files["dependency_plan.json"].body);
  const byKey=Object.fromEntries(A.references.map(r=>[r.key,r])),R=Object.fromEntries(A.references.filter(r=>r.module).map(r=>[r.module,r]));
  const T=Object.fromEntries(A.targets.map(t=>[t.key,t]));
  const cfg=[
    {key:"actual",module:"P196.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected",ns:"Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected",name:"refine_sixteen_eight_four_zero_three_fourteen",def:"LateThreeFourteenSelectedAt",args:["t","n","d","eighthPort","selectedTail","original"],source:"5bb037dd461f70f6b801e868d3972a630ebaaeee",full:"23977e3e4e48bda58b41d5a185f56c82591f5449",imported:"90f6ab7391dd721cac33c4e70353719050109736"},
    {key:"caller",module:"P196.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen",ns:"Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen",name:"actual_fifteen_eleven_five_nine_three_fourteen_future",def:"FifteenElevenFiveNineThreeFourteenFutureAt",args:["t","n","d","can","head","selected"],source:"8846c2d5a5328bc7f7aa40c2c2f7f6b99048cfc1",full:"4dbdc70a68abbbee7728f0f9b608b32608aea62e",imported:"b633be35753986633fcc07847bdce4769d5f4464"}
  ];
  const allRows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
  same("contract.target_modules",C.targets.map(c=>c.module),cfg.map(c=>c.module));
  for(const c of cfg){
    const t=T[c.key],row=allRows[c.module],stem=c.module.split(".").pop(),contract=C.targets.find(x=>x.module===c.module),authorCfg=A.configs.find(x=>x.key===c.key);
    same(c.key+".selected_source_pin",row.source.git_blob,c.source);same(c.key+".selected_full_pin",row.audit.git_blob,c.full);same(c.key+".selected_imported_pin",row.imported_audit.git_blob,c.imported);
    for(const[k,part,suffix]of [["source","source","source"],["full","audit","full"],["imported","imported_audit","imported"]]){
      const path=k==="source"?"source/"+stem+".lean.txt":"audit/"+stem+"."+suffix+".lean.txt";
      same(c.key+"."+k+".external_body",t[k],files[path].body);pin(c.key+"."+k+".identity",t[k],row[part]);
    }
    same(c.key+".literal_imports",U.imports(t.source),row.imports);
    same(c.key+".public_theorem",U.theoremNames(t.source),[c.name]);
    same(c.key+".predicate",[...t.source.matchAll(/^def\s+(\S+)/gm)].map(m=>m[1]),[c.def]);
    const h=U.header(t.source,c.name),sig=h.slice(("theorem "+c.name).length).trim(),args=U.argumentsOf(h),ex=examples(t.full),val=body(t.source,c.def);
    same(c.key+".explicit_argument_names",args.map(x=>x.name),c.args);
    same(c.key+".full_examples",ex.length,2);
    same(c.key+".full_type_literal",ex[0].slice(0,ex[0].indexOf(":=")).trim(),sig);
    same(c.key+".full_application",compact(ex[0].slice(ex[0].indexOf(":=")+2)),compact("by exact _root_."+c.ns+"."+c.name+" "+c.args.join(" ")));
    same(c.key+".expanded_predicate_audit",compact(ex[1]),compact("(t n : Nat) (d : Nat → Nat) : "+c.def+" t n d ↔ ("+val+") := Iff.rfl"));
    same(c.key+".contract_theorem",contract.theorem.name,c.ns+"."+c.name);
    same(c.key+".contract_full_type",contract.theorem.full_type,sig);
    same(c.key+".contract_argument_names",contract.theorem.argument_names,c.args);
    same(c.key+".contract_definition_name",contract.predicate.name,c.ns+"."+c.def);
    same(c.key+".contract_definition",contract.predicate.full_declaration,decl(t.source,"def",c.def));
    same(c.key+".contract_definition_body",contract.predicate.fully_expanded_body,val);
    same(c.key+".author_config_full_type",authorCfg.full_type,sig);
    const ep=[c.ns+"."+c.name,c.ns+"."+c.def];
    for(const[k,text]of Object.entries({source:t.source,full:t.full,imported:t.imported}))same(c.key+"."+k+".axiom_queries",prints(text),ep);
    same(c.key+".full_sole_import",U.imports(t.full),[c.module]);same(c.key+".imported_sole_import",U.imports(t.imported),[c.module]);
    same(c.key+".row_theorem_endpoint",row.theorem_endpoints,[ep[0]]);same(c.key+".row_definition_endpoint",row.definition_endpoints,[ep[1]]);
    same(c.key+".row_full_count",row.full_theorem_count,1);same(c.key+".row_predicate_count",row.definition_count,1);
    same(c.key+".null_object",row.object,null);same(c.key+".source_status",row.status,"SOURCE_ONLY_UNCOMPILED");
    check(c.key+".strict_options",t.source.includes("set_option autoImplicit false")&&t.source.includes("set_option Elab.async false"));
    check(c.key+".no_holes_new_axioms_or_unsafe",!/\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(clean(t.source)));
    same(c.key+".no_private_supplier_proof_copy",[...clean(t.source).matchAll(/^private\s+(?:theorem|def)\b/gm)].length,0);
  }
  for(const r of A.references)pin("reference."+r.key,r.content,r.pin);
  const parents=A.parent_plans.map(p=>({label:p.label,pin:p.pin,raw:p.content,plan:JSON.parse(p.content)}));
  for(const p of parents)pin("parent_plan."+p.label,p.raw,p.pin);
  const actual=T.actual.source,caller=T.caller.source,oldActual=byKey.oldActual.content,oldCaller=byKey.oldCaller.content;
  const oldActualBody=body(oldActual,"LateEightZeroSelectedAt"),newActualBody=body(actual,cfg[0].def);
  const oldCoreName="_root_.Direct196Overflow.BCase100EightZeroSelectedReturn.FourNineFifteenFiveElevenEightZeroAt";
  const newCoreName="_root_.Direct196Overflow.BCase100ThreeFourteenSelectedReturn.FourNineFifteenFiveElevenThreeFourteenAt";
  const eighthPort="(columnSum d n 4=13 → columnSum d n 5=14 → columnSum d n 6=13 → columnSum d n 7=5 ∨ columnSum d n 7=14)";
  const selectedTail="(columnSum d n 4=13 → columnSum d n 5=14 → columnSum d n 6=4 → (14≤columnSum d n 7 ∧ columnSum d n 7≤17 → columnSum d n 7=14) ∧ (columnSum d n 7=14 → columnSum d n 8≠9))";
  const retainedActual=oldActualBody.replace(oldCoreName,newCoreName),tailAt=newActualBody.indexOf(retainedActual);
  check("preservation.actual.literal_old_body_after_two_ports",tailAt>=0&&newActualBody.slice(tailAt)===retainedActual);
  same("preservation.actual.only_two_ports",compact(newActualBody.slice(0,tailAt)),compact(eighthPort+" ∧ "+selectedTail+" ∧ "));
  const rebuiltActual=decl(actual,"def",cfg[0].def).replace(cfg[0].def,"LateEightZeroSelectedAt").replace(newActualBody,oldActualBody);
  same("preservation.actual.whole_declaration_inverse",rebuiltActual,decl(oldActual,"def","LateEightZeroSelectedAt"));
  preservation.push({predicate:cfg[0].def,original_declaration:H.pin(decl(oldActual,"def","LateEightZeroSelectedAt")),selected_declaration:H.pin(decl(actual,"def",cfg[0].def)),scope:"Exactly two selected-D implications and one nested-history name replacement."});
  const oldF=body(oldCaller,"FifteenElevenFiveNineEightZeroFutureAt"),newF=body(caller,cfg[1].def);
  const [oldFP,oldFT]=splitMarker(oldF,"(R b : Nat),"),[newFP,newFT]=splitMarker(newF,"(R b : Nat),");
  same("preservation.F.outer_prefix_literal",newFP,oldFP);
  const fParts=conjunctions(newFT),oldParts=conjunctions(oldFT);
  same("preservation.F.two_conjuncts",fParts.length,2);same("preservation.F.whole_original_inner_literal",strip(fParts[0]),oldFT);
  const oldUniversal=oldParts[1],newUniversal=fParts[1];
  same("preservation.F.universal_premises_literal",newUniversal,oldUniversal.replace("_root_.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected.LateEightZeroSelectedAt","_root_.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected.LateThreeFourteenSelectedAt"));
  same("preservation.F.one_additional_old109_guard",(newF.match(/109≤t-2/g)||[]).length,(oldF.match(/109≤t-2/g)||[]).length+1);
  same("preservation.F.public_parameters_unchanged",U.argumentsOf(U.header(caller,cfg[1].name)),U.argumentsOf(U.header(oldCaller,"actual_fifteen_eleven_five_nine_eight_zero_future")));
  preservation.push({predicate:cfg[1].def,whole_old_inner:H.pin(oldFT),guard:"109≤t-2",qualification:"No coequality of witnesses obtained by separately unpacking the old and new universal conclusions is asserted."});

  const outerNames=names(actual,"rcases original with ⟨"),returnNames=names(actual,"  exact ⟨");
  same("actual.entire_original_outer_tuple_returned",returnNames,["eighthPort","selectedTail",...outerNames.slice(0,-1),"selectedHistory"]);
  same("actual.original_history_last",outerNames.at(-1),"originalHistory");
  const xTail=splitMarker(oldActualBody,"∃ (x : Nat → Nat) (e : Nat),")[1],xBase=conjunctions(left(xTail));
  const xNames=["canX","adX","nextX","mapsX","zeroX","rawX","ebit","headX","lowsX","farsX","headX5","lowX5","farX5","lowsX5","farsX5","cutX5","priorBit","lowerBit","upperBit","exactBit","b1","e0","h0"];
  same("actual.original_X_23_fields",xBase.length,23);same("actual.ordered_X_unpack",names(actual,"rcases xFields with ⟨"),xNames);
  for(const[n,type]of Object.entries({
    canX:"Canonical (orbit 196 (t-7)) x J",adX:"Admissible J (columnSum x J)",mapsX:"(∀ i,i<J → nextColumns (columnSum x J) J i=columnSum w J i)",
    zeroX:"carry (columnSum x J) J=0",farX5:"carry (columnSum x J) (J-5)=(3+9*h-e)%2",b1:"b=1",e0:"e=0",h0:"h=0"
  }))same("actual.X_field."+n,compact(xBase[xNames.indexOf(n)]),compact(type));
  same("actual.original_canonical_join_block_literal",section(actual,"  have base :","  have xRoomHistory"),section(oldActual,"  have base :","  have banFifteenLow"));
  same("actual.original_low_future_callback_literal",section(actual,"  have banFifteenLow :","  have banTwoThree"),section(oldActual,"  have banFifteenLow :","  have banFifteenMiddle"));
  const jointFragments=[
    "have base : SixteenEightFourZeroEarlierAt t n d := prior.1.1.1.1.1",
    "have can4' : Canonical (orbit 196 (t-4)) r4 n := by\n    simpa only [Nat.sub_sub,Nat.reduceAdd] using can4",
    "have digits := (SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2",
    "have columnsSame : ∀ i,i<n → columnSum r4 n i=columnSum u n i := by",
    "rw [digits i fit,digits (n-1-i) (by omega)]",
    "exact (mapsV i fit).trans (columnsSame i fit).symm",
    "sameFive.trans headU5",
    "have wFive : wordPrefix (columnSum w J) 5=[9,9,10,12,3] := by\n    simpa only [b1,h0] using headW5",
    "have widthRJ : R=J+1 := by omega","have widthNJ : n=J+2 := by omega",
    "have selectedFar5 : carry (columnSum x J) (J-5)=1 := by\n    simpa only [e0,h0] using farX5",
    "have xRoomHistory := originalHistory",
    "have roomTen : 10≤J := xRoomHistory.2.2.1",
    "have roomNine : 9≤J := by omega"
  ];
  for(let i=0;i<jointFragments.length;i++)check("actual.same_row_join_fragment."+String(i+1).padStart(2,"0"),compact(actual).includes(compact(jointFragments[i])));
  const baseHistory=byKey.baseHistory.content;
  for(const f of ["NongrowingLinkAt t n d r1","NongrowingLinkAt (t-1) n r1 r2","NongrowingLinkAt (t-2) n r2 r3","NongrowingLinkAt (t-3) n r3 r4"])check("actual.four_flats."+f,compact(body(baseHistory,"SixteenEightFourZeroEarlierAt")).includes(compact(f)));
  const coreOuter=body(byKey.oldCore.content,"FourNineFifteenFiveElevenEightZeroAt");
  same("actual.old_X_room_projection",compact(conjunctions(coreOuter)[2]),compact("10≤n"));
  const canonicalHeader=U.header(byKey.canonical.content,"canonical_unique");
  check("actual.canonical_API_same_number_and_digit_identity",compact(canonicalHeader).includes(compact("(hd : Canonical n d L) (he : Canonical n e W)"))&&compact(canonicalHeader).includes(compact("L = W ∧ ∀ i, i < L → d i = e i")));
  function bindCall(id,source,qualified,stop,module,theorem,expected){
    const a=source.indexOf(qualified);if(a<0)throw Error("Missing call "+id);
    const b=source.indexOf(stop,a+qualified.length);if(b<0)throw Error("Missing call end "+id);
    const got=U.terms(source.slice(a+qualified.length,b).trim());
    const supplier=R[module]?.content??T[cfg.find(c=>c.module===module)?.key]?.source;
    if(typeof supplier!=="string")throw Error("Missing supplier "+module);
    const formal=U.argumentsOf(U.header(supplier,theorem));
    same(id+".formal_actual_arity",got.length,formal.length);same(id+".expected_arity",expected.length,formal.length);
    for(let i=0;i<formal.length;i++){
      same(id+"."+String(i+1).padStart(2,"0")+"."+formal[i].name,compact(got[i]??""),compact(expected[i]??""));
      bindings.push({call:id,module,theorem,supplier_source:H.pin(supplier),position:i+1,formal_name:formal[i].name,formal_type:formal[i].type,actual:got[i],expected:expected[i]});
    }
  }
  const futurePrefix=[
    "J","(columnSum x J)","(columnSum w J)","(columnSum v R)","(columnSum r4 n)","(columnSum r3 n)","(columnSum r2 n)","(columnSum r1 n)","(columnSum d n)",
    "roomJ","adX","adW","(by simpa only [←widthRJ] using adV)","(by simpa only [←widthNJ] using ad4)","(by simpa only [←widthNJ] using ad3)","(by simpa only [←widthNJ] using ad2)","(by simpa only [←widthNJ] using ad1)",
    "zeroX","oneW","(by simpa only [←widthRJ] using oneV)","(by simpa only [←widthNJ] using zero4)","(by simpa only [←widthNJ] using zero3)","(by simpa only [←widthNJ] using zero2)","(by simpa only [←widthNJ] using zero1)",
    "mapsX","(by simpa only [←widthRJ] using mapsW)","(by simpa only [←widthNJ,←widthRJ] using mapsV4)","(by simpa only [←widthNJ] using maps4)","(by simpa only [←widthNJ] using maps3)","(by simpa only [←widthNJ] using maps2)","(by simpa only [←widthNJ] using maps1)"
  ];
  bindCall("actual.low_future",actual,"_root_.Direct196Overflow.SelectedXLowSeventhPhysical.selected_thirteen_port_x_fifteen_low_seventh_impossible","\n  have banTwoThree","P196.Direct196Overflow.SelectedXLowSeventhPhysical","selected_thirteen_port_x_fifteen_low_seventh_impossible",
    [...futurePrefix,"xHead","xLower","xUpper","xEighth","wFive","headV5","head4Five","head3","head2","head1","selectedPort"]);
  const ninthPrefix=[...futurePrefix];ninthPrefix[9]="roomNine";
  bindCall("actual.two_three_future",actual,"_root_.Direct196Overflow.SelectedXTwoThreeNinthHistory.selected_ports_x_fifteen_two_three_impossible","\n  have banTwoOther","P196.Direct196Overflow.SelectedXTwoThreeNinthHistory","selected_ports_x_fifteen_two_three_impossible",
    [...ninthPrefix,"xHead","wFive","headV5","head4Five","head3","head2","head1","selectedPort","seventhPort","selectedTail"]);
  bindCall("actual.two_other_future",actual,"_root_.Direct196Overflow.SelectedXTwoSeventhPhysical.selected_ports_x_fifteen_two_seventh_impossible","\n  have selectedHistory","P196.Direct196Overflow.SelectedXTwoSeventhPhysical","selected_ports_x_fifteen_two_seventh_impossible",
    [...futurePrefix,"xHead","xEighth","wFive","headV5","head4Five","head3","head2","head1","selectedPort","seventhPort","eighthPort"]);
  bindCall("actual.W14_core",actual,"_root_.Direct196Overflow.BCase100ThreeFourteenSelectedReturn.refine_four_nine_fifteen_five_eleven_three_fourteen","\n  exact ⟨","P196.Direct196Overflow.BCase100ThreeFourteenSelectedReturn","refine_four_nine_fifteen_five_eleven_three_fourteen",
    ["(t-7)","J","x","selectedFar5","banFifteenLow","banTwoThree","banTwoOther","originalHistory"]);
  bindCall("caller.original_F",caller,"_root_.Direct196Overflow.BSixteenEightFourZeroCallerEightZero.actual_fifteen_eleven_five_nine_eight_zero_future","\n  unfold","P196.Direct196Overflow.BSixteenEightFourZeroCallerEightZero","actual_fifteen_eleven_five_nine_eight_zero_future",["t","n","d","can","head","selected"]);
  const FPrefix=["K","(columnSum e K)","(columnSum r R)","(columnSum d n)","(by omega)","adK","(by simpa only [widthR] using adE)","(by simpa only [widthN] using adF)",
    "oneK","(by simpa only [widthR] using zeroE)","(by simpa only [widthR] using mapsK)","(by simpa only [widthR,widthN] using mapsE)"];
  bindCall("caller.selected14_eighth",caller,"_root_.Direct196Overflow.SelectedFourteenEighthPortPhysical.physical_selected_fourteen_eighth_ports","\n    exact ports.2.1","P196.Direct196Overflow.SelectedFourteenEighthPortPhysical","physical_selected_fourteen_eighth_ports",
    [...FPrefix,"d3","thirteen","fourteen","lowD4","zeroE4","(by simpa only [widthN] using selectedF)"]);
  const tailPrefix=[...FPrefix];tailPrefix[4]="roomNine";
  bindCall("caller.selected_four_tail",caller,"_root_.Direct196Overflow.SelectedFourSeventhTailPhysical.physical_selected_four_seventh_tail","\n    exact ⟨","P196.Direct196Overflow.SelectedFourSeventhTailPhysical","physical_selected_four_seventh_tail",
    [...tailPrefix,"d3","thirteen","fourteen","four","lowD4","zeroE4","(by simpa only [widthN] using selectedF)"]);
  bindCall("caller.actual_refiner",caller,"_root_.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected.refine_sixteen_eight_four_zero_three_fourteen","\n\nend","P196.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected","refine_sixteen_eight_four_zero_three_fourteen",
    ["(t-2)","K","e","eighthPort","selectedTail","retainedHistory"]);
  same("bindings.total_eight_calls",new Set(bindings.map(b=>b.call)).size,8);
  same("bindings.total_182_arguments",bindings.length,182);

  const oldFields=left(left(left(oldFT))),eBody=left(oldFields),eFields=conjunctions(eBody);
  same("caller.original_E_container_six_fields",conjunctions(oldFields).length,6);
  same("caller.original_E_fields_28",eFields.length,28);
  const eNames=["_canE","adE","widthE","roomR","_clockE","_bbit","_atEight","_larger","_atNine","_nextE","mapsE","zeroE","headE","_rawE","_lowE1","_farE1","_lowE2","_farE2","_lowE3","_farE3","lowE4","_farE4","_backE","_outE","_cutE1","_cutE2","_cutE3","_cutE4"];
  same("caller.ordered_E_fields",names(caller,"rcases eFields with ⟨"),eNames);
  for(const[n,type]of Object.entries({
    adE:"Admissible R (columnSum r R)",widthE:"R=n",roomR:"8≤R",
    mapsE:"(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)",
    zeroE:"carry (columnSum r R) R=0",headE:"wordPrefix (columnSum r R) 4=[7,15,12,4+5*b]",lowE4:"carry (columnSum r R) 4=b"
  }))same("caller.E_type."+n,compact(eFields[eNames.indexOf(n)]),compact(type));
  same("caller.previous_fourth_cell_coupling_reused",compact(section(caller,"  have d0 :","  have eighthPort :")),compact(section(oldCaller,"    have d0 :","    have ports :")));
  const fFragments=[
    "have oldSelectedBody := wholeOldBody.1",
    "have oldThirteenBody := oldSelectedBody.1",
    "have oldFields := oldThirteenBody.1",
    "have oldSelectedHistory := wholeOldBody.2",
    "refine ⟨originalCan,originalHead,room,clock,selectedF,r,R,b,wholeOldBody,?_⟩",
    "intro e K canK roomK widthK nextK mapsK oneK headK lateK",
    "oldSelectedHistory e K canK roomK widthK nextK mapsK oneK headK lateK",
    "have roomHistory := retainedHistory",
    "have roomNine : 9≤K := by omega",
    "simp only [carry,d0,d1,d2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]",
    "rw [d3,lowD3] <;> decide",
    "carry_bounded (columnSum e K) K adK.2.2.1 (K-4) (by omega)",
    "(folded_carry_transition (columnSum e K) K 3 (by omega) adK.2.2.2.1).2",
    "rw [show K-1-3=K-4 by omega,d3,Nat.zero_add] at reverse",
    "exact reverse.trans (Nat.div_eq_of_lt (by omega))",
    "folded_delay_update (columnSum e K) K 2 (by omega) adK.2.2.2.1",
    "change extended (columnSum e K) K (K-3)= (columnSum e K 2+carry (columnSum e K) (K-1-2))%10 at delay",
    "rw [show K-1-2=K-3 by omega,d2,farD3Zero] at delay",
    "folded_emission_overflow (columnSum e K) K 3 (by omega) oneK",
    "rw [mapsK 3 (by omega),d3,lowD3,delay] at emission",
    "have bZero : b=0 := by omega",
    "have zeroE4 : carry (columnSum r R) 4=0 := lowE4.trans bZero",
    "have widthR : R=K+1 := widthK.symm","have widthN : n=K+1 := by omega",
    "exact ports.2.1 thirteenSeventh",
    "exact ⟨fun bounds => (ports.1 bounds).1,ports.2⟩"
  ];
  for(let i=0;i<fFragments.length;i++)check("caller.same_DEF_fragment."+String(i+1).padStart(2,"0"),compact(caller).includes(compact(fFragments[i])));
  const priorRows=conjunctions(splitMarker(oldActualBody,"(R J b h : Nat),")[1]);
  for(const[i,type]of [[5,"R+1=n"],[11,"8≤J"],[12,"J+1=R"]])same("caller.retained_room_basis."+i,compact(priorRows[i]),compact(type));
  check("caller.retained_partial_width_unpack",compact(caller).includes(compact("_canU,_historyU,_farU,_canV,_historyV,widthV0,_nextV,_oneV,_mapsV,_canW,_adW,roomJ0,widthW0,_remaining")));
  const foundation=byKey.foundation.content;
  for(const[n,last]of [
    ["folded_carry_transition","carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    ["folded_delay_update","extended q L (L - (i + 1)) = (q i + carry q (L - 1 - i)) % 10"],
    ["folded_emission_overflow","nextColumns q L i = (q i + carry q i) % 10 + extended q L (L - i)"]
  ])check("caller.accepted_API_signature."+n,compact(U.header(foundation,n)).endsWith(compact(last)));
  const eighthHeader=U.header(byKey.eighthPort.content,"physical_selected_fourteen_eighth_ports");
  check("caller.selected14_correct_middle_projection",compact(eighthHeader).includes(compact("(d 6=13 → d 7=5 ∨ d 7=14)")));
  const tailHeader=U.header(byKey.fourTail.content,"physical_selected_four_seventh_tail");
  check("caller.tail_conditional_and_ninth_preserved",compact(tailHeader).includes(compact("(14≤d 7 ∧ d 7≤17 → d 7=14 ∧"))&&compact(tailHeader).endsWith(compact("(d 7=14 → d 8≠9)")));
  const inherits={},pending={},origin_graph={};
  function mergeRows(target,rows,label){
    for(const[m,row]of Object.entries(rows)){
      if(Object.hasOwn(target,m))same("union.shared_whole_row."+label+"."+m,row,target[m]);else target[m]=row;
    }
  }
  for(const p of parents){
    mergeRows(inherits,p.plan.providers,p.label+".provider");
    mergeRows(pending,p.plan.pending_providers??{},p.label+".pending");
    mergeRows(pending,Object.fromEntries(p.plan.targets.map(r=>[r.module,r])),p.label+".promoted_target");
    for(const[m,deps]of Object.entries(p.plan.graph)){
      if(Object.hasOwn(origin_graph,m))same("union.shared_literal_imports."+p.label+"."+m,deps,origin_graph[m]);else origin_graph[m]=deps;
    }
  }
  same("union.inherited_provider_set",Object.keys(P.providers).sort(),Object.keys(inherits).sort());
  for(const[m,row]of Object.entries(inherits))same("union.literal_inherited."+m,P.providers[m],row);
  for(const[m,row]of Object.entries(pending))same("union.literal_pending_or_promoted."+m,P.pending_providers[m],row);
  const added=Object.keys(P.pending_providers).filter(m=>!Object.hasOwn(pending,m));
  same("union.sole_new_core_row",added,["P196.Direct196Overflow.BCase100ThreeFourteenSelectedReturn"]);
  const coreRow=P.pending_providers[added[0]],coreContract=JSON.parse(byKey.rootCoreContracts.content).contract;
  pin("union.root_core_source",byKey.rootCore.content,coreRow.source);
  pin("union.root_core_full",byKey.rootCoreFull.content,coreRow.audit);
  pin("union.root_core_imported",byKey.rootCoreImported.content,coreRow.imported_audit);
  same("union.root_core_actual_imports",U.imports(byKey.rootCore.content),coreRow.imports);
  same("union.root_core_exact_endpoint",coreRow.theorem_endpoints,[coreContract.theorem]);
  same("union.root_core_null_object",coreRow.object,null);
  same("union.root_core_source_status",coreRow.status,"SOURCE_ONLY_UNCOMPILED");
  same("union.provider_count",Object.keys(P.providers).length,161);
  same("union.original_object_bearing_count",Object.values(P.providers).filter(r=>r.object).length,139);
  same("union.original_null_object_count",Object.values(P.providers).filter(r=>!r.object).length,22);
  same("union.pending_count",Object.keys(P.pending_providers).length,87);
  same("union.target_count",P.targets.length,2);
  for(const[m,row]of Object.entries(P.pending_providers))check("union.pending_no_object."+m,!row.object&&row.status.startsWith("SOURCE_ONLY"));
  same("union.declared_counts",[P.inherited_provider_count,P.qualified_original_object_rows,P.original_null_object_rows,P.pending_provider_count,P.target_count],[161,139,22,87,2]);
  same("union.no_metadata_conflicts",P.metadata_variants,[]);
  for(const r of A.references.filter(r=>r.module)){
    const row=allRows[r.module];check("graph.source_present."+r.module,!!row);
    if(row){same("graph.observed_source_imports."+r.module,U.imports(r.content),row.imports);same("graph.observed_source_git."+r.module,H.pin(r.content).git_blob,row.source.git_blob);}
  }
  const standard=new Set(["Lean","Std"]),vertices=Object.keys(allRows),seen=new Set(),active=new Set(),order=[];
  same("graph.standard_roots",P.standard_roots,[...standard]);
  same("graph.exact_vertices",Object.keys(P.graph).sort(),vertices.sort());
  for(const[m,row]of Object.entries(allRows)){
    same("graph.literal_row_imports."+m,P.graph[m],row.imports);
    check("graph.import_set_unique."+m,new Set(row.imports).size===row.imports.length);
    check("graph.every_import_resolved."+m,row.imports.every(d=>standard.has(d)||Object.hasOwn(allRows,d)));
  }
  function visit(m){
    if(standard.has(m)||seen.has(m))return;
    if(active.has(m))throw Error("Project cycle at "+m);
    if(!Object.hasOwn(P.graph,m))throw Error("Missing graph vertex "+m);
    active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);
  }
  for(const t of P.targets)visit(t.module);
  same("graph.reachable_exact250",seen.size,250);same("graph.no_unused_vertices",[...seen].sort(),vertices.sort());
  same("graph.declared250",P.node_count,250);
  const edgeCount=Object.values(P.graph).reduce((n,ds)=>n+ds.filter(d=>!standard.has(d)).length,0),standardEdges=Object.values(P.graph).flat().filter(d=>standard.has(d)).length;
  same("graph.project_edges382",edgeCount,382);same("graph.declared_edges382",P.project_import_edges,382);
  same("graph.topological_order_exact",P.topological_order,order);
  const closureCounts={};
  for(const c of cfg){
    const found=new Set();function reach(m){if(standard.has(m)||found.has(m))return;found.add(m);for(const d of P.graph[m])reach(d);}reach(c.module);
    const count=c.key==="actual"?236:250,record={node_count:count,modules:order.filter(m=>found.has(m))};
    same("graph.minimal_count."+c.key,found.size,count);
    same("graph.minimal_record."+c.key,P.minimal_target_closures[c.module],record);closureCounts[c.key]=found.size;
  }
  same("graph.parent_plan_descriptors",P.parent_plans,parents.map(p=>({label:p.label,...p.pin})));
  Object.assign(graph_summary,{project_nodes:seen.size,project_edges:edgeCount,standard_root_edges:standardEdges,inherited_rows:161,object_bearing_rows:139,historical_null_object_rows:22,pending_rows:87,new_targets:2,minimal_target_nodes:closureCounts,observed_source_headers_checked:A.references.filter(r=>r.module).length+2,qualification:"Unobserved old source headers are inherited literally from exact parent metadata; no old provider proof or object was read or executed."});

  for(const[sourceKey,auditKey,theorem]of [
    ["xTwoPhysical","xTwoFull","selected_ports_x_fifteen_two_seventh_impossible"],
    ["x23History","x23Full","selected_ports_x_fifteen_two_three_impossible"],
    ["fourTail","fourTailFull","physical_selected_four_seventh_tail"],
    ["eighthPort","eighthPortFull","physical_selected_fourteen_eighth_ports"]
  ]){
    const hs=U.header(byKey[sourceKey].content,theorem),matching=examples(byKey[auditKey].content).filter(x=>x.slice(x.indexOf(":=")+2).includes("."+theorem));
    same("supplier_full."+theorem+".one_matching_assertion",matching.length,1);
    same("supplier_full."+theorem+".exact_complete_type",matching[0].slice(0,matching[0].indexOf(":=")).trim(),hs.slice(("theorem "+theorem).length).trim());
    const row=allRows[byKey[sourceKey].module];
    same("supplier_full."+theorem+".audit_pin",H.pin(byKey[auditKey].content).git_blob,row.audit.git_blob);
  }
  const retained=Object.fromEntries(I.retained_peer_records.map(r=>[r.key,r]));
  for(const[key,source]of [
    ["w14_core_peer_report",byKey.rootCore.pin.git_blob],
    ["wzero_peer_report",byKey.oldActual.pin.git_blob],
    ["x2_other_peer_report",byKey.xTwoPhysical.pin.git_blob],
    ["selected14_eighth_peer_report",byKey.eighthPort.pin.git_blob]
  ])check("peer_reuse.exact_source."+key,retained[key].body.includes(source));
  const rootPeer=JSON.parse(retained.w14_core_peer_report.body);
  same("peer_reuse.Root_core_source_only_pass",rootPeer.status,"PASS_DISTINCT_CONSUMER_SOURCE_API_NATIVE_PENDING");
  check("scope.bridge_authorship_disclosed",I.scope.includes("Reviewer authored the imported W14 bridge"));
  for(const k of ["native_actions","provider_replays","object_acquisitions","ref_actions","old_profiles_or_inverse_layers"])same("scope."+k,I[k],0);
  same("scope.plan_native_zero",P.native_actions,0);same("scope.plan_provider_replays_zero",P.accepted_provider_replays,0);
  same("scope.plan_objects_zero",P.object_acquisitions,0);same("scope.plan_source_only",P.status,"SOURCE_ONLY_UNCOMPILED");
  const failed=checks.filter(c=>!c.pass);
  return {
    schema:"p196.w14-integration-distinct-peer-result.v1",
    status:failed.length?"FAIL_SOURCE_API_METADATA_CHECKS":"PASS_DISTINCT_SOURCE_API_NATIVE_PENDING",
    checks:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},
    failures:failed,executed_checks:checks,ordered_argument_bindings:bindings,preservation,graph:graph_summary,
    counts:{new_theorems:2,expanded_predicates:2,separate_imported_audits:2,public_binders_each:6,supplier_calls:8,ordered_argument_bindings:182,actual_X_fields:23,caller_E_fields:28},
    qualifications:[
      "This is a distinct review of Frontier's two consumer modules. Reviewer authored the imported W14 and earlier Wzero bridges; no independent re-review of those supplier proofs is claimed.",
      "Existing Wzero, Root W14 core, X2-other and selected14-eighth peers remain source/API reviews only.",
      "The actual adapter retains two explicit selected-D port hypotheses. The F caller derives these from the SAME D/E/F rows and keeps all original public hypotheses and the older-D 109 guard.",
      "The public old/new universal conjunction does not assert coequality of separately unpacked nested existential witnesses.",
      "No native Lean elaboration, official replay, imported axiom execution, old profile/inverse computation, provider proof replay, raw object acquisition or reference mutation occurred."
    ]
  };
}
return runW14IntegrationPeer(INPUT);
