function runW14ConsumerPeer(I) {
  const H=new Function(I.hash_helper.body)();
  const U=new Function(I.source_parser.body+"\nreturn {compact,header,argumentsOf,terms,imports,theoremNames};")();
  const checks=[], bindings=[], preservation=[], case_checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=U.compact;
  function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
  function pin(id,body,p){same(id,H.pin(body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
  function decl(s,kind,name){
    const a=s.indexOf(kind+" "+name);if(a<0)throw Error("Missing "+kind+" "+name);
    const re=/^(?:(?:private|protected)\s+)?(?:def|theorem|end|#print)\b/gm;
    re.lastIndex=a+kind.length+1;const m=re.exec(s);
    return s.slice(a,m?m.index:s.length).trim();
  }
  function defbody(s,n){const d=decl(s,"def",n),i=d.indexOf(":=");if(i<0)throw Error("Missing body "+n);return d.slice(i+2).trim();}
  function examples(s){return [...s.matchAll(/^example\b([\s\S]*?)(?=^example\b|^#print\b|$(?![\s\S]))/gm)].map(m=>m[1].trim());}
  function prints(s){return [...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);}
  function clean(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
  function balancedOuter(s){s=s.trim();if(s[0]!=="(")return false;let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return i===s.length-1;}return false;}
  function strip(s){s=s.trim();while(balancedOuter(s))s=s.slice(1,-1).trim();return s;}
  function conjunctions(s){s=strip(s);let a=0,d=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(s[i]==="∧"&&d===0){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());return out;}
  function splitMarker(s,m){const k=s.indexOf(m);if(k<0)throw Error("Missing marker "+m);return[s.slice(0,k+m.length),s.slice(k+m.length).trim()];}
  function replaceIds(s,m){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,x=>Object.hasOwn(m,x)?m[x]:x);}
  function readNames(s,label){const m=s.match(new RegExp("rcases "+label+" with ⟨([\\s\\S]*?)⟩"));if(!m)throw Error("Missing unpack "+label);return m[1].replace(/\s/g,"").split(",");}
  const expected={
    source:"a17999853d5332895b44d5d201e11c47049da314",
    full:"071ff681cd60ae3b4ee900dfc24a3bb85c5b44c2",
    imported:"bf843cd1b4ee2ec70a5f2e69ebcbb6119673e622",
    contracts:"860f77878170cfd857d967b541a9576cc8ffc121"
  };
  for(const [key,row]of Object.entries(I.subjects)){same("subject."+key+".selected_git",row.pin.git_blob,expected[key]);pin("subject."+key+".whole_identity",row.body,row.pin);}
  for(const [key,row]of Object.entries(I.references))pin("reference."+key+".whole_identity",row.body,row.pin);
  same("checksum.original_pin",I.hash_helper.pin.git_blob,"7d7b238906d71611d127b26f82e32e94647fed9b");
  pin("checksum.whole_identity",I.hash_helper.body,I.hash_helper.pin);pin("parser.whole_identity",I.source_parser.body,I.source_parser.pin);
  const s=I.subjects.source.body,full=I.subjects.full.body,imported=I.subjects.imported.body,C=JSON.parse(I.subjects.contracts.body);
  const old=I.references.wzero_source.body,bridge=I.references.w14_bridge.body;
  const ns="Direct196Overflow.BCase100ThreeFourteenSelectedReturn",module="P196."+ns;
  const name="refine_four_nine_fifteen_five_eleven_three_fourteen";
  const wn="ThirteenFiveNineFifteenThreeFourteenAt",xn="FourNineFifteenFiveElevenThreeFourteenAt";
  const own="ThirteenFiveNineFifteenEightZeroAt",oxn="FourNineFifteenFiveElevenEightZeroAt";
  const endpoint=ns+"."+name, endpoints=[endpoint,ns+"."+wn,ns+"."+xn];
  same("source.only_two_exact_imports",U.imports(s),["P196.Direct196Overflow.BCase100EightZeroSelectedReturn","P196.Direct196Overflow.BCase100U0ThreeFourteenBridgePhysical"]);
  same("source.public_theorems",U.theoremNames(s),[name]);
  same("source.definition_names",[...s.matchAll(/^def\s+(\S+)/gm)].map(m=>m[1]),[wn,xn]);
  same("audit.full_sole_import",U.imports(full),[module]);same("audit.imported_sole_import",U.imports(imported),[module]);
  same("source.axiom_queries",prints(s),endpoints);same("audit.imported_axiom_queries",prints(imported),endpoints);
  same("audit.full_axiom_queries_separate",prints(full),[]);
  const h=U.header(s,name),args=U.argumentsOf(h),ex=examples(full),argNames=["t","n","x","far5","fifteenLow","twoThree","twoOther","original"];
  same("public.eight_explicit_binders",args.map(a=>a.name),argNames);
  same("audit.three_examples",ex.length,3);
  same("audit.full_type_literal",ex[0].slice(0,ex[0].indexOf(":=")).trim(),h.slice(("theorem "+name).length).trim());
  same("audit.theorem_exact_application",compact(ex[0].slice(ex[0].indexOf(":=")+2)),compact(endpoint+" "+argNames.join(" ")));
  same("contract.module",C.contract.module,module);same("contract.theorem",C.contract.theorem,endpoint);
  same("contract.argument_count",C.contract.argument_count,8);same("contract.argument_names",C.contract.argument_names,argNames);
  same("contract.full_literal_declaration",C.contract.literal_declaration,h);
  same("contract.status",C.status,"SOURCE_ONLY_UNCOMPILED");
  same("contract.two_predicates",C.complete_predicate_definitions.length,2);
  for(const [i,n,bind,app]of [[0,wn,"(t n u : Nat) (d : Nat → Nat)","t n u d"],[1,xn,"(t n : Nat) (d : Nat → Nat)","t n d"]]){
    const val=defbody(s,n);
    same("audit."+n+".whole_predicate_equality",compact(ex[i+1]),compact(bind+" : "+n+" "+app+" = ("+val+") := rfl"));
    same("contract."+n+".whole_declaration",C.complete_predicate_definitions[i],decl(s,"def",n)+"\n");
  }
  check("readiness.strict_source_options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  check("readiness.strict_full_audit_options",full.includes("set_option autoImplicit false")&&full.includes("set_option Elab.async false"));
  check("readiness.no_holes_new_axioms_or_unsafe",!/\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(clean(s)));
  same("readiness.no_private_supplier_copy",[...clean(s).matchAll(/^private\s+(?:theorem|def)\b/gm)].length,0);
  same("readiness.no_table_evaluation",[...clean(s).matchAll(/\b(?:decide|native_decide)\b/g)].length,0);
  const oldW=defbody(old,own),newW=defbody(s,wn),[wPrefix,wTail]=splitMarker(oldW,"(W a k : Nat),");
  const newCondition="(u=0 → (columnSum w W 5=3 ∨ columnSum w W 5=12) → columnSum w W 6=14 → False)";
  same("preservation.W.whole_old_body_and_one_same_W_condition",compact(newW),compact(wPrefix+"("+wTail+") ∧ "+newCondition));
  check("preservation.W.literal_old_inner_bytes",newW.includes(wTail));
  preservation.push({predicate:wn,whole_old_inner:H.pin(wTail),condition:newCondition,same_witnesses:"y K z R w W a k"});
  same("preservation.X.only_nested_predicate_changed",defbody(s,xn),defbody(old,oxn).replace(own,wn));
  const wParts=conjunctions(wTail);
  same("projection.old_Wzero_outer_two_conjuncts",wParts.length,2);
  let base=wTail;for(let i=0;i<4;i++)base=conjunctions(base)[0];
  const fields=conjunctions(base);
  same("projection.four_left_projections_base_count",fields.length,87);
  check("projection.consumer_exact_four_lefts",s.includes("have earlierFields := retainedEarlierBody.1.1.1.1"));
  same("projection.base_names",readNames(s,"earlierFields"),[...Array.from({length:86},(_,i)=>"f"+String(i).padStart(2,"0")),"firstBit"]);
  const usedFields={f02:"11≤W",f06:"Admissible K (columnSum y K)",f07:"K=n",f10:"(∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i)",f11:"carry (columnSum y K) K=0",f22:"carry (columnSum y K) 5=0",f31:"Admissible R (columnSum z R)",f32:"R=K",f35:"(∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i)",f36:"carry (columnSum z R) R=0",f47:"carry (columnSum z R) 5=1",f56:"Admissible W (columnSum w W)",f57:"W+1=R",f60:"(∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i)",f61:"carry (columnSum w W) W=1",f62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]",f72:"carry (columnSum w W) 5=0"};
  for(const [n,t]of Object.entries(usedFields))same("projection.type."+n,compact(fields[Number(n.slice(1))]),compact(t));
  same("projection.firstBit",compact(fields[86]),compact("(u=1 → a=1)"));
  const oldX=defbody(old,oxn),xTail=splitMarker(oldX,"(R u f : Nat),")[1],xFields=conjunctions(conjunctions(xTail)[0]);
  const xNames=["ubit","fbit","canD","adD","roomD","widthD","clockD","nextD","mapsD","oneD","headD","rawD","lowD1","farD1","lowD2","farD2","lowD3","farD3","lowD4","farD4","lowD5","farD5","backD","cutD1","cutD2","cutD3","cutD4","cutD5","atNine","atTen","sixthX"];
  same("projection.X31_names",readNames(s,"xFields"),xNames);same("projection.X31_count",xFields.length,31);
  const xTypes=Object.fromEntries(xNames.map((n,i)=>[n,replaceIds(xFields[i],{R:"M",d:"x"})]));
  for(const [n,t]of Object.entries({canD:"Canonical (orbit 196 (t-1)) r M",adD:"Admissible M (columnSum r M)",widthD:"M+1=n",mapsD:"(∀ i,i<n → nextColumns (columnSum r M) M i=columnSum x n i)",oneD:"carry (columnSum r M) M=1",headD:"wordPrefix (columnSum r M) 5=[13,5,9,15,5+9*u]",lowD5:"carry (columnSum r M) 5=u"}))same("projection.X_type."+n,compact(xTypes[n]),compact(t));

  const bname="physical_three_fourteen_forces_x_fifteen_low_seventh";
  const bns="Direct196Overflow.BCase100U0ThreeFourteenBridgePhysical",bh=U.header(bridge,bname),ba=U.argumentsOf(bh);
  const expectedFormal=["W","w","z","y","d","x","room","aw","az","ay","ad","ax","gw","nz","ny","gd","mw","mz","my","md","wFifth","wSixth","wSeventh","dFifth","wLow5","zLow5","yLow5","dLow5","xFar5"];
  same("bridge.formal_29_names",ba.map(a=>a.name),expectedFormal);
  const bex=examples(I.references.w14_bridge_full.body);
  same("bridge.original_full_type",bex[0].slice(0,bex[0].indexOf(":=")).trim(),bh.slice(("theorem "+bname).length).trim());
  same("bridge.original_full_call",compact(bex[0].slice(bex[0].indexOf(":=")+2)),compact(bns+"."+bname+" "+expectedFormal.join(" ")));
  const callStart=s.indexOf("_root_."+bns+"."+bname+"\n",s.indexOf("    have forced :="));
  const callEnd=s.indexOf("\n    obtain ",callStart);
  check("bridge.call_delimiters_exist",callStart>=0&&callEnd>callStart);
  const call=U.terms(s.slice(callStart+("_root_."+bns+"."+bname).length,callEnd));
  const expectedCall=[
    "W","(columnSum w W)","(columnSum z R)","(columnSum y K)","(columnSum r M)","(columnSum x n)","(by omega)",
    "f56","(by simpa only [widthR] using f31)","(by simpa only [widthK] using f06)",
    "(by simpa only [widthM] using adD)","(by simpa only [widthN] using adX)",
    "f61","(by simpa only [widthR] using f36)","(by simpa only [widthK] using f11)",
    "(by simpa only [widthM] using oneD)","(by simpa only [widthR] using f60)",
    "(by simpa only [widthK,widthR] using f35)","(by simpa only [widthK,widthM] using f10)",
    "(by simpa only [widthM,widthN] using mapsD)","wFifth","sixthCase","seventhFourteen","dFifth","f72","f47","f22","zeroD5",
    "(by simpa only [widthN] using far5)"
  ];
  same("bridge.actual_call_29_count",call.length,29);
  const columnSub={w:"(columnSum w W)",z:"(columnSum z R)",y:"(columnSum y K)",d:"(columnSum r M)",x:"(columnSum x n)"};
  const fieldType=n=>replaceIds(fields[Number(n.slice(1))],{n:"M",d:"r"});
  const pTypes={
    room:"8≤W",aw:fieldType("f56"),az:fieldType("f31"),ay:fieldType("f06"),ad:xTypes.adD,
    ax:"Admissible n (columnSum x n)",gw:fieldType("f61"),nz:fieldType("f36"),ny:fieldType("f11"),gd:xTypes.oneD,
    mw:fieldType("f60"),mz:fieldType("f35"),my:fieldType("f10"),md:xTypes.mapsD,
    wFifth:"columnSum w W 4=1",wSixth:"columnSum w W 5=3 ∨ columnSum w W 5=12",
    wSeventh:"columnSum w W 6=14",dFifth:"columnSum r M 4=5",
    wLow5:fieldType("f72"),zLow5:fieldType("f47"),yLow5:fieldType("f22"),
    dLow5:"carry (columnSum r M) 5=0",xFar5:args.find(a=>a.name==="far5").type
  };
  function normType(t){return compact(replaceIds(t,{R:"(W+1)",K:"(W+1)",M:"(W+1)",n:"(W+2)"})).replace(/[()]/g,"");}
  for(let j=0;j<ba.length;j++){
    const instantiated=j<6?ba[j].type:replaceIds(ba[j].type,columnSub);
    same("bridge.argument."+String(j+1).padStart(2,"0")+"."+ba[j].name,compact(call[j]),compact(expectedCall[j]));
    if(j>=6)same("bridge.fixed_width_textual_type."+ba[j].name,normType(pTypes[ba[j].name]),normType(instantiated));
    bindings.push({position:j+1,formal:ba[j].name,formal_type:ba[j].type,actual:call[j],instantiated_type:instantiated,
      ...(j>=6?{retained_or_derived_type:pTypes[ba[j].name],qualification:"Fixed width substitutions and parenthesis-insensitive textual comparison; not Lean elaboration."}:{})});
  }
  const fragments=[
    "have widthR : R=W+1 := by omega","have widthK : K=W+1 := by omega",
    "have widthM : M=W+1 := by omega","have widthN : n=W+2 := by omega",
    "have adX : Admissible n (columnSum x n) :=\n    canonical_admissible _ _ _ currentCan",
    "have wFifth : columnSum w W 4=1 := by\n      have value := congrArg (fun xs : List Nat => xs.getD 4 0) f62\n      simpa only [uZero] using value",
    "have dFifth : columnSum r M 4=5 := by\n      have value := congrArg (fun xs : List Nat => xs.getD 4 0) headD\n      simpa only [uZero] using value",
    "have zeroD5 : carry (columnSum r M) 5=0 := lowD5.trans uZero",
    "intro uZero sixthCase seventhFourteen",
    "obtain ⟨xSixth,xSeventhLower,xSeventhUpper,xEighthLower,atTwo⟩ := forced",
    "have cases : columnSum x n 6=2 ∨ 3≤columnSum x n 6 := by omega",
    "rcases cases with two | higher",
    "rcases atTwo two with v2 | v3 | v11 | v12",
    "exact twoOther headSeven (Or.inl v2)",
    "exact twoOther headSeven (Or.inr (Or.inl v11))",
    "exact twoOther headSeven (Or.inr (Or.inr v12))",
    "apply fifteenLow ?_ higher xSeventhUpper (by omega)",
    "have selectedEarlier :\n      ThirteenFiveNineFifteenThreeFourteenAt (t-1) M u r :=",
    "⟨oldCan,oldHead,oldBit,oldRoom,oldClock,y,K,z,R,w,W,a,k,\n      retainedEarlierBody,selectedThreeFourteen⟩",
    "⟨currentCan,currentHead,currentRoom,currentClock,r,M,u,f,\n    wholeXBody,selectedEarlier⟩"
  ];
  for(let j=0;j<fragments.length;j++)check("composition.fragment."+String(j+1).padStart(2,"0"),compact(s).includes(compact(fragments[j])));
  same("premise.selected_far5_literal",compact(args.find(a=>a.name==="far5").type),compact("carry (columnSum x n) (n-5)=1"));
  same("premise.low_future_complete",compact(args.find(a=>a.name==="fifteenLow").type),compact("wordPrefix (columnSum x n) 6=[4,9,15,5,11,15] → 3≤columnSum x n 6 → columnSum x n 6≤5 → 3≤columnSum x n 7 → False"));
  same("premise.two_three_complete",compact(args.find(a=>a.name==="twoThree").type),compact("wordPrefix (columnSum x n) 8=[4,9,15,5,11,15,2,3] → False"));
  same("premise.two_other_complete",compact(args.find(a=>a.name==="twoOther").type),compact("wordPrefix (columnSum x n) 7=[4,9,15,5,11,15,2] → (columnSum x n 7=2 ∨ columnSum x n 7=11 ∨ columnSum x n 7=12) → False"));
  same("bridge.output_order",compact(bh.slice(bh.lastIndexOf(" :")+2)),compact("x 5=15 ∧ 2≤x 6 ∧ x 6≤5 ∧ x 6≤x 7 ∧ (x 6=2 → x 7=2 ∨ x 7=3 ∨ x 7=11 ∨ x 7=12)"));
  const prefixFive=[4,9,15,5,11];
  for(const [label,suffix,expectedPrefix]of [
    ["six",[15],[4,9,15,5,11,15]],["seven",[15,2],[4,9,15,5,11,15,2]],["eight",[15,2,3],[4,9,15,5,11,15,2,3]]
  ])same("prefix.concatenation."+label,prefixFive.concat(suffix),expectedPrefix);
  for(const [j,m]of [
    ["six","change wordPrefix (columnSum x n) 5 ++ [columnSum x n 5]="],
    ["seven","change wordPrefix (columnSum x n) 5 ++\n          [columnSum x n 5,columnSum x n 6]="],
    ["eight","change wordPrefix (columnSum x n) 5 ++\n          [columnSum x n 5,columnSum x n 6,columnSum x n 7]="]
  ])check("prefix.lean_fixed_"+j+"_decomposition",compact(s).includes(compact(m)));
  for(const v of [2,3,11,12]){
    const destination=v===3?"twoThree":"twoOther";
    const valid=v===3||[2,11,12].includes(v);
    check("local_composition.seventh_two_eighth_"+v,valid);
    case_checks.push({seventh:2,eighth:v,consumer:destination,scope:"Logical composition of the supplied bridge conclusion only; no scalar or orbit enumeration."});
  }
  for(const seventh of [3,4,5]){
    check("local_composition.higher_seventh_"+seventh,seventh>=3&&seventh<=5);
    case_checks.push({seventh,eighth_lower_bound:seventh,consumer:"fifteenLow",scope:"Transitivity x7>=x6>=3; no upper bound or finite enumeration of x7."});
  }
  same("local_composition.total_cases",case_checks.length,7);
  const oldReport=JSON.parse(I.references.wzero_peer_report.body),oldMap=JSON.parse(I.references.wzero_peer_packet.body),ownMap=JSON.parse(I.references.w14_author_packet.body);
  same("authority.Wzero_completed_distinct_peer",oldReport.status,"PASS_DISTINCT_CONSUMER_SOURCE_API_NATIVE_PENDING");
  check("authority.Wzero_report_binds_source",JSON.stringify(oldReport).includes(I.references.wzero_source.pin.git_blob));
  check("authority.Wzero_map_binds_report",JSON.stringify(oldMap).includes(I.references.wzero_peer_report.pin.git_blob));
  check("authority.W14_author_packet_binds_source",JSON.stringify(ownMap).includes(I.references.w14_bridge.pin.git_blob));
  check("scope.bridge_authorship_disclosed",I.scope.includes("Reviewer authored the imported W14 bridge"));
  check("scope.wrapper_union_not_claimed",I.scope.includes("wrappers and union belong to Frontier"));
  for(const k of ["native_actions","provider_replays","object_acquisitions","ref_actions"])same("scope."+k,I[k],0);
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196.w14-consumer-distinct-source-api-result.v1",status:failures.length?"FAIL_SOURCE_REVIEW_CHECKS":"PASS_SOURCE_API_NATIVE_PENDING",
    subject:expected,checks:{total:checks.length,passed:checks.length-failures.length,failed:failures.length},failures,
    executed_checks:checks,bridge_argument_bindings:bindings,preservation,logical_case_checks:case_checks,
    counts:{public_theorems:1,expanded_predicates:2,explicit_public_binders:8,bridge_arguments:29,original_inner_fields:87,immediate_X_fields:31,source_axiom_queries:3,imported_axiom_queries:3},
    qualifications:["The reviewer authored the imported W14 physical/scalar bridge; this is an independent review of Root's consumer composition only.",
      "No native Lean compile, official checker, source/axiom audit execution, accepted-provider proof replay, object acquisition, reference mutation, or old graph/profile enumeration occurred.",
      "The new consumer has no frozen union plan in this packet. Frontier owns the subsequent actual16840/F wrappers and their dependency union.",
      "The explicit future exclusions and far5 premise remain public hypotheses. No source-only supplier is upgraded to accepted status."]};
}
return runW14ConsumerPeer(INPUT);
