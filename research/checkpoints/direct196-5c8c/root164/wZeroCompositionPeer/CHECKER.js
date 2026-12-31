function runWzeroConsumerPeer(I) {
  const H=new Function(I.hash_helper.body)();
  const U=new Function(I.source_parser.body+"\nreturn {compact,header,argumentsOf,terms,imports,theoremNames};")();
  const checks=[], call_bindings=[], preservation=[], graph_summary={};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
  function pin(id,body,p){const a=H.pin(body);same(id,a,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
  const compact=U.compact;
  const expectedPacket="f86fadffaa0de44cd315b4a815ac039e273ebd15";
  same("packet.expected_git",I.subject_packet.pin.git_blob,expectedPacket);
  pin("packet.complete_identity",I.subject_packet.body,I.subject_packet.pin);
  same("hash_helper.original_pin",I.hash_helper.pin.git_blob,"7d7b238906d71611d127b26f82e32e94647fed9b");
  pin("hash_helper.complete_identity",I.hash_helper.body,I.hash_helper.pin);
  pin("source_parser.complete_identity",I.source_parser.body,I.source_parser.pin);
  const M=JSON.parse(I.subject_packet.body), files=Object.fromEntries(I.payloads.map(x=>[x.path,x]));
  same("packet.unique_payloads",Object.keys(files).length,I.payloads.length);
  same("packet.payload_paths",I.payloads.map(x=>x.path).sort(),M.payloads.map(x=>x.path).sort());
  for(const row of M.payloads){
    const f=files[row.path]; pin("custody."+row.path,f.body,row);
    same("descriptor."+row.path,f.pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  }
  const A=JSON.parse(files["author_inputs.json"].body), P=JSON.parse(files["dependency_plan.json"].body);
  same("author_input.literal_plan",A.plan,files["dependency_plan.json"].body);
  const R=Object.fromEntries(A.references.map(x=>[x.module,x]));
  const target=Object.fromEntries(A.targets.map(x=>[x.key,x]));
  const configs=[
    {key:"core",module:"P196.Direct196Overflow.BCase100EightZeroSelectedReturn",ns:"Direct196Overflow.BCase100EightZeroSelectedReturn",name:"refine_four_nine_fifteen_five_eleven_eight_zero",args:"t n x far5 fifteenLow fifteenMiddle fifteenSeven original",argc:8,defs:[["ThirteenFiveNineFifteenEightZeroAt","(t n u : Nat) (d : Nat → Nat)","t n u d"],["FourNineFifteenFiveElevenEightZeroAt","(t n : Nat) (d : Nat → Nat)","t n d"]],git:"b2c01e4aeebc0ea175cb5c06b93d192d04872f5e"},
    {key:"actual",module:"P196.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected",ns:"Direct196Overflow.BSixteenEightFourZeroEightZeroSelected",name:"refine_sixteen_eight_four_zero_eight_zero",args:"t n d seventhPort original",argc:5,defs:[["LateEightZeroSelectedAt","(t n : Nat) (d : Nat → Nat)","t n d"]],git:"2ac6d7695915d50d34d3d265c473907f7b5493e2"},
    {key:"caller",module:"P196.Direct196Overflow.BSixteenEightFourZeroCallerEightZero",ns:"Direct196Overflow.BSixteenEightFourZeroCallerEightZero",name:"actual_fifteen_eleven_five_nine_eight_zero_future",args:"t n d can head selected",argc:6,defs:[["FifteenElevenFiveNineEightZeroFutureAt","(t n : Nat) (d : Nat → Nat)","t n d"]],git:"5d0ae6d1469040fb7a6ebd152c6440acb9e1c9a1"}
  ];
  const allRows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
  function decl(s,kind,name){
    const a=s.indexOf(kind+" "+name);if(a<0)throw Error("Missing "+kind+" "+name);
    const re=/^(?:(?:private|protected)\s+)?(?:def|theorem|end|#print)\b/gm;re.lastIndex=a+kind.length+1;
    const m=re.exec(s);return s.slice(a,m?m.index:s.length).trim();
  }
  function body(s,name){const d=decl(s,"def",name),i=d.indexOf(":=");if(i<0)throw Error("No definition value "+name);return d.slice(i+2).trim();}
  function examples(s){return [...s.matchAll(/^example\b([\s\S]*?)(?=^example\b|^#print\b|$(?![\s\S]))/gm)].map(m=>m[1].trim());}
  function prints(s){return [...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);}
  function clean(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
  const C=JSON.parse(files["PUBLIC_CONTRACTS.json"].body);
  same("contract.modules",C.modules.map(m=>m.module),configs.map(c=>c.module));
  for(const c of configs){
    const T=target[c.key],row=allRows[c.module],contract=C.modules.find(m=>m.module===c.module),stem=c.module.split(".").pop();
    same(c.key+".frozen_source_git",row.source.git_blob,c.git);
    same(c.key+".source_external_body",T.source,files["source/"+stem+".lean.txt"].body);
    same(c.key+".full_external_body",T.full,files["audit/"+stem+".full.audit.lean.txt"].body);
    same(c.key+".imported_external_body",T.imported,files["audit/"+stem+".imported.audit.lean.txt"].body);
    pin(c.key+".source",T.source,row.source);pin(c.key+".full",T.full,row.audit);pin(c.key+".imported",T.imported,row.imported_audit);
    same(c.key+".imports",U.imports(T.source),row.imports);
    same(c.key+".full_import",[c.module],U.imports(T.full));same(c.key+".separate_import",[c.module],U.imports(T.imported));
    same(c.key+".one_public_theorem",U.theoremNames(T.source),[c.name]);
    same(c.key+".definitions",[...T.source.matchAll(/^def\s+(\S+)/gm)].map(m=>m[1]),c.defs.map(d=>d[0]));
    const h=U.header(T.source,c.name),a=U.argumentsOf(h),ex=examples(T.full),sig=h.slice(("theorem "+c.name).length).trim();
    same(c.key+".full_argument_count",a.length,c.argc);
    same(c.key+".full_example_count",ex.length,1+c.defs.length);
    same(c.key+".literal_whole_type",ex[0].slice(0,ex[0].indexOf(":=")).trim(),sig);
    same(c.key+".full_exact_application",compact(ex[0].slice(ex[0].indexOf(":=")+2)),"_root_."+c.ns+"."+c.name+c.args.replace(/\s/g,""));
    same(c.key+".contract_signature",contract.theorem.literal_signature,sig);
    same(c.key+".contract_name",contract.theorem.name,c.ns+"."+c.name);
    for(let j=0;j<c.defs.length;j++){
      const [n,bind,args]=c.defs[j],val=body(T.source,n);
      const expected=bind+" :\n    _root_."+c.ns+"."+n+" "+args+" ↔\n  "+val+" := by rfl";
      same(c.key+"."+n+".expanded_audit_literal",ex[j+1],expected);
      same(c.key+"."+n+".contract_declaration",contract.definitions[j].literal_declaration,decl(T.source,"def",n));
    }
    const endpoints=[c.ns+"."+c.name,...c.defs.map(d=>c.ns+"."+d[0])];
    same(c.key+".source_axiom_queries",prints(T.source),endpoints);
    same(c.key+".full_axiom_queries",prints(T.full),endpoints);
    same(c.key+".separate_axiom_queries",prints(T.imported),endpoints);
    same(c.key+".theorem_endpoints",row.theorem_endpoints,[endpoints[0]]);
    same(c.key+".definition_endpoints",row.definition_endpoints,endpoints.slice(1));
    same(c.key+".source_status",row.status,"SOURCE_ONLY_UNCOMPILED");
    same(c.key+".null_object",row.object,null);
    check(c.key+".no_holes_or_new_axioms",!/\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(clean(T.source)));
    check(c.key+".strict_options",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
    same(c.key+".no_new_private_supplier_aliases",[...clean(T.source).matchAll(/^private theorem\b/gm)].length,0);
  }
  same("public.total_theorems",configs.length,3);same("public.total_predicates",configs.reduce((n,c)=>n+c.defs.length,0),4);
  for(const ref of A.references)pin("reference_source."+ref.module,ref.content,ref.pin);
  for(const old of A.parent_plans)pin("parent_plan."+old.key,old.raw,old.pin);
  for(const old of A.parent_audits)pin("parent_audit."+old.path,old.content,old.pin);
  const oldCore=R["P196.Direct196Overflow.BCase100SelectedSevenPrefixReturn"].content;
  const oldActual=R["P196.Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes"].content;
  const oldCaller=R["P196.Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven"].content;
  const core=target.core.source,actual=target.actual.source,caller=target.caller.source;


  function splitAtMarker(s,marker){const k=s.indexOf(marker);if(k<0)throw Error("Missing marker "+marker);return [s.slice(0,k+marker.length),s.slice(k+marker.length).trim()];}
  function balancedOuter(s){s=s.trim();if(s[0]!=="(")return false;let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return i===s.length-1;}return false;}
  function strip(s){s=s.trim();while(balancedOuter(s))s=s.slice(1,-1).trim();return s;}
  function conjunctions(s){s=strip(s);let a=0,depth=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(s[i]==="∧"&&depth===0){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());return out;}
  function left(s){return conjunctions(s)[0];}
  const oldW=body(oldCore,"ThirteenFiveNineFifteenSelectedSevenAt");
  const newW=body(core,"ThirteenFiveNineFifteenEightZeroAt");
  const [wPrefix,wTail]=splitAtMarker(oldW,"(W a k : Nat),");
  const extraW="(u=0 → (columnSum w W 5=8 ∨ columnSum w W 5=17) → columnSum w W 6=0 → False)";
  same("preserve.W.full_old_body_plus_one_condition",compact(newW),compact(wPrefix+"("+wTail+") ∧ "+extraW));
  check("preserve.W.literal_old_inner_bytes",newW.includes(wTail));
  preservation.push({predicate:"ThirteenFiveNineFifteenEightZeroAt",old_inner:H.pin(wTail),entire_old_body_retained:true,addition:extraW});
  const oldX=body(oldCore,"FourNineFifteenFiveElevenSelectedSevenAt"),newX=body(core,"FourNineFifteenFiveElevenEightZeroAt");
  same("preserve.X.only_nested_predicate_changed",newX,oldX.replace("ThirteenFiveNineFifteenSelectedSevenAt","ThirteenFiveNineFifteenEightZeroAt"));
  const newActual=body(actual,"LateEightZeroSelectedAt"),oldActualValue=body(oldActual,"LateSelectedSevenPrefixesAt");
  const seventhPort="(columnSum d n 4=13 → columnSum d n 5=14 → columnSum d n 6=4 ∨ columnSum d n 6=13 ∨ columnSum d n 6=18)";
  const expectedActual=seventhPort+" ∧ "+oldActualValue.replace("_root_.Direct196Overflow.BCase100SelectedSevenPrefixReturn.FourNineFifteenFiveElevenSelectedSevenAt","_root_.Direct196Overflow.BCase100EightZeroSelectedReturn.FourNineFifteenFiveElevenEightZeroAt");
  same("preserve.actual.only_explicit_port_and_nested_strengthening",compact(newActual),compact(expectedActual));
  const oldF=body(oldCaller,"FifteenElevenFiveNineSelectedSevenFutureAt"),newF=body(caller,"FifteenElevenFiveNineEightZeroFutureAt");
  const [fPrefix,fTail]=splitAtMarker(oldF,"(R b : Nat),");
  const freshUniversal="∀ (e : Nat → Nat) (K : Nat), Canonical (orbit 196 (t-2)) e K → 5≤K → K+1=R → nextWidth (columnSum e K) K=R → (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) → carry (columnSum e K) K=1 → wordPrefix (columnSum e K) 4=[16,8,4,0] → 109≤t-2 → _root_.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected.LateEightZeroSelectedAt (t-2) K e";
  same("preserve.F.whole_old_inner_and_new_same_row_universal",compact(newF),compact(fPrefix+"("+fTail+") ∧ "+freshUniversal));
  check("preserve.F.literal_old_inner_bytes",newF.includes(fTail));
  preservation.push({predicate:"FifteenElevenFiveNineEightZeroFutureAt",old_inner:H.pin(fTail),entire_old_body_retained:true,own_clock_guard:"109≤t-2",qualification:"No equality is asserted between independently unpacked nested existential proofs."});
  const oldCallerHeader=U.header(oldCaller,"actual_fifteen_eleven_five_nine_selected_seven_future");
  same("caller.public_parameters_unchanged",U.argumentsOf(U.header(caller,configs[2].name)),U.argumentsOf(oldCallerHeader));
  same("core.public_argument_names",U.argumentsOf(U.header(core,configs[0].name)).map(x=>x.name),["t","n","x","far5","fifteenLow","fifteenMiddle","fifteenSeven","original"]);
  same("actual.public_argument_names",U.argumentsOf(U.header(actual,configs[1].name)).map(x=>x.name),["t","n","d","seventhPort","original"]);
  const fields=conjunctions(left(left(left(wTail))));
  same("core.original_base_field_count",fields.length,87);
  const usedFields={f02:"11≤W",f06:"Admissible K (columnSum y K)",f07:"K=n",f10:"(∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i)",f11:"carry (columnSum y K) K=0",f22:"carry (columnSum y K) 5=0",f31:"Admissible R (columnSum z R)",f32:"R=K",f35:"(∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i)",f36:"carry (columnSum z R) R=0",f47:"carry (columnSum z R) 5=1",f56:"Admissible W (columnSum w W)",f57:"W+1=R",f60:"(∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i)",f61:"carry (columnSum w W) W=1",f62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]",f72:"carry (columnSum w W) 5=0"};
  for(const [name,type] of Object.entries(usedFields))same("core.field."+name,compact(fields[Number(name.slice(1))]),compact(type));
  same("core.firstBit_retained",compact(fields[86]),compact("(u=1 → a=1)"));
  const match=core.match(/rcases earlierFields with ⟨([\s\S]*?)⟩/);
  same("core.ordered_field_unpack",match[1].replace(/\s/g,"").split(","),[...Array.from({length:86},(_,i)=>"f"+String(i).padStart(2,"0")),"firstBit"]);
  check("core.same_W_constructor",compact(core).includes(compact("⟨oldCan,oldHead,oldBit,oldRoom,oldClock,y,K,z,R,w,W,a,k,retainedEarlierBody,selectedEightZero⟩")));
  check("core.same_X_constructor",compact(core).includes(compact("⟨currentCan,currentHead,currentRoom,currentClock,r,M,u,f,wholeXBody,selectedEarlier⟩")));
  for(const fragment of [
    "have widthR : R=W+1 := by omega","have widthK : K=W+1 := by omega","have widthM : M=W+1 := by omega","have widthN : n=W+2 := by omega",
    "have zeroD5 : carry (columnSum r M) 5=0 := lowD5.trans uZero",
    "have cases : columnSum x n 6≤5 ∨ columnSum x n 6=6 ∨ columnSum x n 6=7 := by omega",
    "apply fifteenLow ?_ (by omega) low (by omega)","apply fifteenMiddle ?_ (atSix six)","apply fifteenSeven ?_ (atSeven seven)"
  ])check("core.readiness."+fragment,compact(core).includes(compact(fragment)));
  for(const [m,n,first]of [
    ["BSixteenEightFourZeroFiveCases","FiveCaseLowBranchAt","RestrictedLowBranchSeventhAt"],
    ["BSixteenEightFourZeroSeventhRestricted","RestrictedLowBranchSeventhAt","LowBranchSeventhAt"],
    ["BSixteenEightFourZeroSeventh","LowBranchSeventhAt","ExactLowBranchFifthsAt"],
    ["BSixteenEightFourZeroExactFifth","ExactLowBranchFifthsAt","LowBranchFifthsAt"],
    ["BSixteenEightFourZeroFifth","LowBranchFifthsAt","SixteenEightFourZeroEarlierAt"]
  ])same("actual.base_projection."+n,compact(left(body(R["P196.Direct196Overflow."+m].content,n))),compact(first+" t n d"));
  check("actual.uses_five_left_projections",compact(actual).includes(compact("have base : SixteenEightFourZeroEarlierAt t n d := prior.1.1.1.1.1")));
  const oldBase=body(R["P196.Direct196Overflow.BTenNineZeroFourHistory"].content,"SixteenEightFourZeroEarlierAt");
  for(const fragment of [
    "NongrowingLinkAt t n d r1","NongrowingLinkAt (t-1) n r1 r2","NongrowingLinkAt (t-2) n r2 r3","NongrowingLinkAt (t-3) n r3 r4",
    "[16,8,4,0] [8,4,2,0]","[8,4,2,0] [4,2,1,0]","[4,2,1,0] [2,1,0,10]","[2,1,0,10] [1,0,10,4]"
  ])check("actual.same_four_flats."+fragment,compact(oldBase).includes(compact(fragment)));
  for(const fragment of [
    "have can4' : Canonical (orbit 196 (t-4)) r4 n := by simpa only [Nat.sub_sub,Nat.reduceAdd] using can4",
    "have digits := (SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2",
    "have columnsSame : ∀ i,i<n → columnSum r4 n i=columnSum u n i := by",
    "rw [digits i fit,digits (n-1-i) (by omega)]",
    "exact (mapsV i fit).trans (columnsSame i fit).symm",
    "sameFive.trans headU5",
    "have selectedFar5 : carry (columnSum x J) (J-5)=1 := by simpa only [e0,h0] using farX5",
    "(t-7) J x selectedFar5 banFifteenLow banFifteenMiddle banFifteenSeven originalHistory"
  ])check("actual.same_witness_join."+fragment,compact(actual).includes(compact(fragment)));
  const uniqueHeader=U.header(R["P196.Agent104P620Witness.PalindromeBridge"].content,"canonical_unique");
  check("actual.canonical_unique_width_and_bounded_digit_scope",compact(uniqueHeader).endsWith(compact("L = W ∧ ∀ i, i < L → d i = e i")));
  const reconstruct=actual.match(/  exact ⟨seventhPort,([\s\S]*?)⟩/);
  const unpack=actual.match(/rcases original with ⟨([\s\S]*?)⟩/);
  same("actual.all_outer_fields_reconstructed_in_order",reconstruct[1].replace(/\s/g,"").split(",").slice(0,-1),unpack[1].replace(/\s/g,"").split(",").slice(0,-1));
  same("actual.only_new_nested_history",reconstruct[1].replace(/\s/g,"").split(",").slice(-1),["selectedHistory"]);


  function callUntil(s,name,stop){const a=s.indexOf(name);if(a<0)throw Error("Missing call "+name);const b=s.indexOf(stop,a+name.length);if(b<0)throw Error("Missing call boundary "+name);return U.terms(s.slice(a+name.length,b).trim());}
  function bindCall(id,source,name,stop,module,declName,expected){
    const got=callUntil(source,name,stop),supplier=R[module]?.content??target[configs.find(c=>c.module===module)?.key]?.source;if(typeof supplier!=="string")throw Error("Missing supplier "+module);const h=U.header(supplier,declName),formal=U.argumentsOf(h);
    same(id+".arity",got.length,formal.length);same(id+".expected_arity",expected.length,formal.length);
    for(let i=0;i<formal.length;i++){
      same(id+"."+String(i+1).padStart(2,"0")+"."+formal[i].name,compact(got[i]??""),compact(expected[i]??""));
      call_bindings.push({call:id,position:i+1,formal_name:formal[i].name,formal_type:formal[i].type,actual:got[i],expected:expected[i]});
    }
  }
  const bridgeExpected=[
    "W","(columnSum w W)","(columnSum z R)","(columnSum y K)","(columnSum r M)","(columnSum x n)","(by omega)",
    "f56","(by simpa only [widthR] using f31)","(by simpa only [widthK] using f06)","(by simpa only [widthM] using adD)","(by simpa only [widthN] using adX)",
    "f61","(by simpa only [widthR] using f36)","(by simpa only [widthK] using f11)","(by simpa only [widthM] using oneD)",
    "(by simpa only [widthR] using f60)","(by simpa only [widthK,widthR] using f35)","(by simpa only [widthK,widthM] using f10)","(by simpa only [widthM,widthN] using mapsD)",
    "wFifth","sixthCase","seventhZero","dFifth","f72","f47","f22","zeroD5","(by simpa only [widthN] using far5)"
  ];
  bindCall("core.bridge",core,"_root_.Direct196Overflow.BCase100U0EightZeroNinthPhysical.physical_eight_zero_ninth_forces_x_fifteen","\n    obtain","P196.Direct196Overflow.BCase100U0EightZeroNinthPhysical","physical_eight_zero_ninth_forces_x_fifteen",bridgeExpected);
  const futurePrefix=[
    "J","(columnSum x J)","(columnSum w J)","(columnSum v R)","(columnSum r4 n)","(columnSum r3 n)","(columnSum r2 n)","(columnSum r1 n)","(columnSum d n)",
    "roomJ","adX","adW","(by simpa only [←widthRJ] using adV)","(by simpa only [←widthNJ] using ad4)","(by simpa only [←widthNJ] using ad3)","(by simpa only [←widthNJ] using ad2)","(by simpa only [←widthNJ] using ad1)",
    "zeroX","oneW","(by simpa only [←widthRJ] using oneV)","(by simpa only [←widthNJ] using zero4)","(by simpa only [←widthNJ] using zero3)","(by simpa only [←widthNJ] using zero2)","(by simpa only [←widthNJ] using zero1)",
    "mapsX","(by simpa only [←widthRJ] using mapsW)","(by simpa only [←widthNJ,←widthRJ] using mapsV4)","(by simpa only [←widthNJ] using maps4)","(by simpa only [←widthNJ] using maps3)","(by simpa only [←widthNJ] using maps2)","(by simpa only [←widthNJ] using maps1)"
  ];
  bindCall("actual.low",actual,"_root_.Direct196Overflow.SelectedXLowSeventhPhysical.selected_thirteen_port_x_fifteen_low_seventh_impossible","\n  have banFifteenMiddle","P196.Direct196Overflow.SelectedXLowSeventhPhysical","selected_thirteen_port_x_fifteen_low_seventh_impossible",
    [...futurePrefix,"xHead","xLower","xUpper","xEighth","wFive","headV5","head4Five","head3","head2","head1","selectedPort"]);
  bindCall("actual.middle",actual,"_root_.Direct196Overflow.SelectedXSixSeventhPhysical.selected_ports_x_fifteen_six_seventh_impossible","\n  have banFifteenSeven","P196.Direct196Overflow.SelectedXSixSeventhPhysical","selected_ports_x_fifteen_six_seventh_impossible",
    [...futurePrefix,"xHead","xEighth","wFive","headV5","head4Five","head3","head2","head1","selectedPort","seventhPort"]);
  bindCall("actual.high",actual,"_root_.Direct196Overflow.SelectedXSeventhSevenPhysical.selected_thirteen_port_x_fifteen_seven_impossible","\n  have selectedHistory","P196.Direct196Overflow.SelectedXSeventhSevenPhysical","selected_thirteen_port_x_fifteen_seven_impossible",
    [...futurePrefix,"xHead","xEighth","wFive","headV5","head4Five","head3","head2","head1","selectedPort"]);
  bindCall("caller.selected14_port",caller,"_root_.Direct196Overflow.SelectedFourteenSeventhPortPhysical.physical_selected_fourteen_seventh_port","\n    exact ports.1","P196.Direct196Overflow.SelectedFourteenSeventhPortPhysical","physical_selected_fourteen_seventh_port",[
    "K","(columnSum e K)","(columnSum r R)","(columnSum d n)","roomSeven","adK","(by simpa only [widthR] using adE)","(by simpa only [widthN] using adF)",
    "oneK","(by simpa only [widthR] using zeroE)","(by simpa only [widthR] using mapsK)","(by simpa only [widthR,widthN] using mapsE)",
    "d3","thirteen","fourteen","lowD4","zeroE4","(by simpa only [widthN] using selectedF)"
  ]);
  bindCall("caller.original",caller,"_root_.Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven.actual_fifteen_eleven_five_nine_selected_seven_future","\n  unfold","P196.Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven","actual_fifteen_eleven_five_nine_selected_seven_future",["t","n","d","can","head","selected"]);
  for(const fragment of [
    "have oldThirteenBody := wholeOldBody.1","have oldFields := oldThirteenBody.1","have oldSelectedHistory := wholeOldBody.2",
    "refine ⟨originalCan,originalHead,room,clock,selectedF,r,R,b,wholeOldBody,?_⟩",
    "intro e K canK roomK widthK nextK mapsK oneK headK lateK",
    "have roomSeven : 7≤K := by omega",
    "simp only [carry,d0,d1,d2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]",
    "rw [d3,lowD3] <;> decide",
    "carry_bounded (columnSum e K) K adK.2.2.1 (K-4) (by omega)",
    "(folded_carry_transition (columnSum e K) K 3 (by omega) adK.2.2.2.1).2",
    "rw [show K-1-3=K-4 by omega,d3,Nat.zero_add] at reverse",
    "exact reverse.trans (Nat.div_eq_of_lt (by omega))",
    "folded_delay_update (columnSum e K) K 2 (by omega) adK.2.2.2.1",
    "change extended (columnSum e K) K (K-3)=(columnSum e K 2+carry (columnSum e K) (K-1-2))%10 at delay",
    "rw [show K-1-2=K-3 by omega,d2,farD3Zero] at delay",
    "folded_emission_overflow (columnSum e K) K 3 (by omega) oneK",
    "rw [mapsK 3 (by omega),d3,lowD3,delay] at emission",
    "have bZero : b=0 := by omega",
    "have zeroE4 : carry (columnSum r R) 4=0 := lowE4.trans bZero",
    "(t-2) K e seventhPort (oldSelectedHistory e K canK roomK widthK nextK mapsK oneK headK lateK)"
  ])check("caller.source_binding."+fragment,compact(caller).includes(compact(fragment)));
  const foundational=R["P196.Foundations.LychrelDigitSums"].content;
  for(const [n,last] of [
    ["folded_carry_transition","carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    ["folded_delay_update","extended q L (L - (i + 1)) = (q i + carry q (L - 1 - i)) % 10"],
    ["folded_emission_overflow","nextColumns q L i = (q i + carry q i) % 10 + extended q L (L - i)"]
  ])check("caller.accepted_api."+n,compact(U.header(foundational,n)).endsWith(compact(last)));
  const local_checks=[];
  function local(id,pass,data){local_checks.push({id,pass:!!pass,...(data?{data}:{} )});check("local."+id,pass);}
  for(const seventh of [4,5,6,7])local("exhaustive_X_seventh_"+seventh,
    seventh<=5?seventh>=3:seventh===6||seventh===7,{branch:seventh<=5?"low":seventh===6?"middle":"high"});
  const carry1=Math.floor(16/10),carry2=Math.floor((8+carry1)/10),carry3=Math.floor((4+carry2)/10),carry4=Math.floor(carry3/10);
  local("D_head_implies_lower3_and_lower4_zero",carry3===0&&carry4===0,{carry1,carry2,carry3,carry4});
  for(const far4 of [0,1]){
    const far3=Math.floor(far4/10),delayed=(4+far3)%10,emission=(0+carry3)%10+delayed;
    local("D_reverse4_"+far4+"_forces_E_fourth4",far3===0&&emission===4,{far4,far3,delayed,emission});
  }
  local("old_E_fourth_4_plus_5b_forces_b0",[0,1].filter(b=>4===4+5*b).join(",")==="0");
  local("b1_e0_h0_gives_X_far5_one",(3+9*0-0)%2===1);


  const parentPlans=A.parent_plans.map(x=>({key:x.key,plan:JSON.parse(x.raw),pin:x.pin}));
  const inherited={},pending={},parentGraph={};
  function mergeRows(to,rows,label){
    for(const [m,row]of Object.entries(rows)){
      if(to[m])same("union.shared_row."+label+"."+m,row,to[m]);else to[m]=row;
    }
  }
  for(const {key,plan:q}of parentPlans){
    mergeRows(inherited,q.providers,key+".inherited");
    mergeRows(pending,q.pending_providers??{},key+".pending");
    mergeRows(pending,Object.fromEntries(q.targets.map(x=>[x.module,x])),key+".promoted_target");
    for(const[m,deps]of Object.entries(q.graph)){
      if(parentGraph[m])same("union.shared_imports."+key+"."+m,deps,parentGraph[m]);else parentGraph[m]=deps;
    }
  }
  same("graph.inherited_exact_module_set",Object.keys(P.providers).sort(),Object.keys(inherited).sort());
  same("graph.pending_exact_module_set",Object.keys(P.pending_providers).sort(),Object.keys(pending).sort());
  for(const [m,row]of Object.entries(P.providers))same("inherited.literal_whole_row."+m,row,inherited[m]);
  for(const [m,row]of Object.entries(P.pending_providers)){
    same("pending.literal_whole_row."+m,row,pending[m]);
    check("pending.no_claimed_object."+m,row.object===null||row.object===undefined);
  }
  same("graph.inherited_count",Object.keys(inherited).length,161);
  same("graph.object_bearing_count",Object.values(inherited).filter(r=>r.object!==null&&r.object!==undefined).length,139);
  same("graph.original_null_count",Object.values(inherited).filter(r=>r.object===null).length,22);
  same("graph.pending_count",Object.keys(pending).length,71);
  same("graph.target_modules",P.targets.map(r=>r.module),configs.map(c=>c.module));
  const expectedGraph={...parentGraph,...Object.fromEntries(configs.map(c=>[c.module,U.imports(target[c.key].source)]))};
  same("graph.exact_nodes",Object.keys(P.graph).sort(),Object.keys(expectedGraph).sort());
  same("graph.record_set",Object.keys(allRows).sort(),Object.keys(P.graph).sort());
  same("graph.total_nodes",Object.keys(P.graph).length,235);
  same("graph.declared_nodes",P.node_count,235);
  for(const[m,deps]of Object.entries(P.graph)){
    same("graph.literal_edges."+m,deps,expectedGraph[m]);
    same("graph.row_imports."+m,deps,allRows[m].imports);
    check("graph.closed_imports."+m,deps.every(d=>d==="Lean"||d==="Std"||Object.hasOwn(P.graph,d)));
    same("graph.no_duplicate_imports."+m,new Set(deps).size,deps.length);
  }
  for(const ref of A.references){
    const row=allRows[ref.module];
    check("graph.used_source_present."+ref.module,!!row);
    same("graph.used_source_pin."+ref.module,{bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git_blob},ref.pin);
    same("graph.used_source_literal_imports."+ref.module,U.imports(ref.content),P.graph[ref.module]);
  }
  const edges=Object.values(P.graph).reduce((n,deps)=>n+deps.filter(d=>d.startsWith("P196.")).length,0);
  same("graph.project_edge_count",edges,358);same("graph.declared_project_edges",P.project_import_edges,358);
  const order=P.topological_order,position=Object.fromEntries(order.map((m,i)=>[m,i]));
  same("graph.topological_permutation",order.slice().sort(),Object.keys(P.graph).sort());
  for(const[m,deps]of Object.entries(P.graph))check("graph.topological_before."+m,deps.filter(d=>d.startsWith("P196.")).every(d=>position[d]<position[m]));
  const seenRoots=[...new Set(Object.values(P.graph).flat().filter(d=>!d.startsWith("P196.")))].sort();
  same("graph.standard_roots",P.standard_roots.slice().sort(),seenRoots);same("graph.only_original_standard_roots",seenRoots,["Lean","Std"]);
  function reachable(m){const seen=new Set();function visit(x){if(seen.has(x))return;seen.add(x);for(const d of P.graph[x])if(d.startsWith("P196."))visit(d);}visit(m);return [...seen].sort();}
  const expectedCounts=[181,226,235];
  for(let i=0;i<configs.length;i++){
    const c=configs[i],got=reachable(c.module);
    same("graph.minimal_closure."+c.key,got,P.minimal_target_closures[c.module].slice().sort());
    same("graph.minimal_count."+c.key,got.length,expectedCounts[i]);
    graph_summary[c.key]={module:c.module,nodes:got.length,project_edges:got.reduce((n,m)=>n+P.graph[m].filter(d=>d.startsWith("P196.")).length,0)};
  }
  same("graph.final_target_covers_whole_union",reachable(configs[2].module),Object.keys(P.graph).sort());
  same("graph.metadata_variants",P.metadata_variants,[]);
  same("scope.native_actions",P.native_actions,0);same("scope.provider_replays",P.accepted_provider_replays,0);same("scope.object_acquisitions",P.object_acquisitions,0);
  check("scope.original_null_qualification_explicit",P.qualification.includes("null")&&P.qualification.includes("source-only"));
  const diagnostic=JSON.parse(files["history/checker_count_correction.json"].body);
  const originalCode=files["history/author_check.initial.js"].body,selectedCode=files["author_check.js"].body;
  same("history.author_checker_count_only_forward",originalCode.replace(diagnostic.replacement.old,diagnostic.replacement.new),selectedCode);
  same("history.author_checker_count_only_inverse",selectedCode.replace(diagnostic.replacement.new,diagnostic.replacement.old),originalCode);
  const before=JSON.parse(files["history/author_check_result.initial.json"].body),after=JSON.parse(files["author_check_result.json"].body);
  same("history.original_author_counts",[before.passed,before.failed],[2366,2]);
  same("history.selected_author_counts",[after.passed,after.failed],[2368,0]);
  same("history.no_native_failure",diagnostic.native_action,0);
  const failed=checks.filter(c=>!c.pass);
  return {
    schema:"p196.wzero.three-consumer-distinct-peer-checks.v1",
    status:failed.length?"SOURCE_CHECK_FINDING":"PASS_DISTINCT_CONSUMER_SOURCE_API_NATIVE_PENDING",
    reviewer:I.reviewer,
    passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,
    public_theorems:3,expanded_predicates:4,call_argument_bindings:call_bindings,
    local_composition_checks:local_checks,preservation,graph_summary,
    new_mathematical_profile_or_inverse_runs:0,accepted_provider_proof_replays:0,
    native_actions:0,object_reads:0,ref_actions:0,
    authorship:"Reviewer authored the reused Wzero scalar/physical bridge. This is a distinct peer of the three Frontier-authored consumer compositions, not an independent re-review of that bridge.",
    qualification:"Executed source/metadata checks are not Lean elaboration or native acceptance. All inherited authority, original null objects and pending supplier statuses are retained. The F caller preserves the original late109 guard and does not assert cross-proof equality of independently unpacked nested witnesses."
  };
}
return runWzeroConsumerPeer;
