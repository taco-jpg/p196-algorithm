function reviewSource251(bodies, fingerprint) {
  const T = (0,eval)(bodies["tools/TYPE_PARSER.js"]+"\n"+bodies["tools/DECLARATION_EXTRACTOR.js"]+
    "\n({parseLean,binders,definitionBlocks,makeDefinitions,expand,canonicalAst,literalDeclaration})");
  const sourcePath="source/OneEightLow111FourBaseSixResidualNextSupport.lean";
  const auditPath="source/OneEightLow111FourBaseSixResidualNextSupportLiteralAudit.lean";
  const source=bodies[sourcePath], audit=bodies[auditPath], parent=bodies["dependencies/Source250.lean.txt"];
  const names=[
    "same_matched_six_eighteen_return_residual_next_support",
    "same_small_low110_four_six_eleven_base_six_residual_next_support"
  ];
  const parents=[
    "same_matched_six_eighteen_return_not_fifteen",
    "same_small_low110_four_six_eleven_base_six_fifteen_exclusion"
  ];
  const input=JSON.parse(bodies["TYPE_EXPANSION_INPUTS.json"]);
  const definitionPaths=[
    "dependencies/SmallSurvivorSuccessor.lean.txt",
    "dependencies/FourLowerFiniteExit_CURRENT.lean.txt",
    "dependencies/FourBaseTwoLowerOne.lean.txt",
    "dependencies/FourBaseTwoEighteenReturn.lean.txt",
    "dependencies/FourBaseTwoMiddleReturn.lean.txt",
    "dependencies/FourBaseTwoExhaustiveReturn.lean.txt",
    "dependencies/FourBaseSevenLowerSixReentry.lean.txt",
    "dependencies/Source250.lean.txt"
  ];
  const defs=T.makeDefinitions(definitionPaths.map(p=>bodies[p]).concat([source]));
  const rows=[], expanded=[], parentJoins=[], copyJoins=[];
  const check=(name,pass,evidence=null)=>rows.push({name,pass:!!pass,evidence});
  const norm=a=>JSON.stringify(T.canonicalAst(a));
  const eq=(a,b)=>norm(a)===norm(b);
  const stripComments=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const commands=s=>stripComments(s).split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#"));
  const declarationMap=s=>{
    const hits=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
    return Object.fromEntries(hits.map((m,i)=>[m[1],s.slice(m.index,hits[i+1]?.index??s.length)
      .split(/\n#(?:check|print)/)[0].replace(/\nend\s[\s\S]*$/,"").trim()]));
  };
  const sd=declarationMap(source);
  check("current source exact Git identity",fingerprint(source).git_blob_sha1==="507f0c5320cbe1edf01425aa57bf9f6eb9881f21");
  check("complete current literal audit exact Git identity",fingerprint(audit).git_blob_sha1==="c6ed655916be0e2854de3551549e42f91e91b068");
  check("definition-source list is the eight current exact bodies",JSON.stringify(input.definition_sources.map(x=>x.path))===JSON.stringify(definitionPaths));
  check("forty project templates, including phase definitions",Object.keys(defs).length===40);
  check("exact sole project import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FourBaseSixFifteenExclusion"]));
  check("literal imports only current module",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FourBaseSixResidualNextSupport"]));
  check("exact two public declarations",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names));
  check("exact two public literal declarations",JSON.stringify([...audit.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names.map(n=>"literal_"+n)));
  check("ordered four source commands",JSON.stringify(commands(source))===JSON.stringify(names.flatMap(n=>["#check "+n,"#print axioms "+n])));
  check("ordered four literal commands",JSON.stringify(commands(audit))===JSON.stringify(names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])));
  for(const [kind,text] of [["source",source],["audit",audit]]) {
    check(kind+" has explicit source-only qualification",text.includes("SOURCE_ONLY_UNCOMPILED"));
    check(kind+" disables autoImplicit",/^set_option autoImplicit false$/m.test(text));
    check(kind+" disables async elaboration",/^set_option Elab.async false$/m.test(text));
    check(kind+" retains 8M heartbeat cap",/^set_option maxHeartbeats 8000000$/m.test(text));
    check(kind+" has no new axiom, admitted proof, unsafe escape or native_decide",
      !/\b(sorry|admit|axiom|opaque|unsafe|native_decide|run_tac|run_elab|implemented_by)\b/.test(stripComments(text)));
  }
  const baseInputs=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"];
  for(let e=0;e<names.length;e++){
    const name=names[e],d=T.literalDeclaration(source,name),l=T.literalDeclaration(audit,"literal_"+name),
      p=T.literalDeclaration(parent,parents[e]), sb=T.binders(d.header),lb=T.binders(l.header),pb=T.binders(p.header),used=new Set();
    check(name+": exact17 source/literal/parent arguments",sb.length===17&&lb.length===17&&pb.length===17);
    check(name+": original argument order",JSON.stringify(sb.map(x=>x.name.replace(/^_hcR$/,"hcR")))===JSON.stringify(baseInputs));
    for(let i=0;i<17;i++){
      const ex=T.expand(sb[i].type,defs,used);
      check(name+": literal binder "+(i+1)+" name",sb[i].name===lb[i].name);
      check(name+": literal binder "+(i+1)+" complete expanded type",eq(ex,lb[i].type));
      check(name+": parent binder "+(i+1)+" unchanged",sb[i].name===pb[i].name&&eq(sb[i].type,pb[i].type));
    }
    const sr=T.parseLean(d.result),er=T.expand(sr,defs,used),lr=T.parseLean(l.result),pr=T.parseLean(p.result);
    check(name+": whole expanded result alpha-equivalent",eq(er,lr));
    check(name+": entire parent result is the exact first conjunct",sr.k==="op"&&sr.op==="∧"&&eq(sr.a,pr));
    check(name+": literal proof applies every supplied argument once",
      audit.includes("  exact "+name+" "+sb.map(x=>x.name).join(" ")+"\n"));
    const literalIdentifiers=[];
    const walk=a=>{if(a.k==="id")literalIdentifiers.push(a.v);if(a.k==="app"){walk(a.f);walk(a.x);}if(a.k==="op"){walk(a.a);walk(a.b);}if(a.k==="∀"||a.k==="∃")walk(a.body);};
    walk(lr);for(const x of lb)walk(x.type);
    check(name+": no retained project predicate aliases in full literal",!literalIdentifiers.some(x=>Object.hasOwn(defs,x)));
    expanded.push({source:name,literal:"literal_"+name,arguments:sb.map((x,i)=>({name:x.name,expanded_type:T.canonicalAst(T.expand(x.type,defs)),literal_type:T.canonicalAst(lb[i].type)})),
      expanded_source_result:T.canonicalAst(er),literal_result:T.canonicalAst(lr),used_definitions:[...used].sort()});
    parentJoins.push({source:name,parent:parents[e],current_first_conjunct:T.canonicalAst(sr.a),entire_parent_result:T.canonicalAst(pr)});
  }
  const pairs=[
    ["BaseTwoExhaustiveFiniteReturnWithSixNextSupport","BaseTwoExhaustiveFiniteReturnWithSixExclusion",2],
    ["LowerFourFirstMatchedExitWithBaseTwoSixNextSupport","LowerFourFirstMatchedExitWithBaseTwoSixExclusion",1]
  ];
  for(const [current,old,n]of pairs){
    let ca=defs[current].ast,pa=defs[old].ast;const binders=[];
    for(let i=0;i<n;i++){binders.push(ca.v);check(current+": same selected existential "+(i+1),ca.k==="∃"&&pa.k==="∃"&&ca.v===pa.v);ca=ca.body;pa=pa.body;}
    check(current+": entire same-witness parent body is first conjunct",ca.k==="op"&&ca.op==="∧"&&eq(ca.a,pa));
    parentJoins.push({current,old,selected_binders:binders,current_first_conjunct:T.canonicalAst(ca.a),entire_parent_body:T.canonicalAst(pa)});
  }
  const copies=JSON.parse(bodies["SCOPE_AND_DEDUP.json"]).private_copies;
  const sourceByGit=Object.fromEntries(definitionPaths.map(p=>[fingerprint(bodies[p]).git_blob_sha1,bodies[p]]));
  check("exactly seven disclosed old helper copies",copies.length===7);
  for(const c of copies){
    const from=sourceByGit[c.source]; const old=from?declarationMap(from)[c.name]:undefined;
    const current=sd[c.name];
    const ok=!!old&&current===old&&current===c.body.trim()&&c.new_proof_credit===0;
    check("zero-credit exact helper: "+c.name,ok);
    copyJoins.push({name:c.name,origin:c.source,current_full_body:fingerprint(current+"\n"),origin_full_body:fingerprint((old||"")+"\n"),equal:ok,new_proof_credit:0});
  }
  const phase=bodies["dependencies/ActualAncestorPhaseClosure.lean.txt"];
  const reflected=bodies["dependencies/HeadTenTransientReflectedCarries.lean.txt"];
  const phaseDecl=T.literalDeclaration(phase,"same_matched_ancestor_phase_step");
  const phaseArgs=T.binders(phaseDecl.header);
  check("accepted phase supplier exact room port",phaseArgs.some(x=>x.name==="hi"&&eq(x.type,T.parseLean("i+1<V"))));
  check("accepted phase supplier same ancestor/source ports",phaseArgs.some(x=>x.name==="hAP"&&eq(x.type,T.parseLean("∀ j,j<V+1 → nextColumns A V j=P j"))));
  for(const [n,value,kind] of [
    ["same_head_ten_lower_reflected_one","1","LowerMismatch"],
    ["same_head_ten_upper_reflected_zero","0","UpperMismatch"]]){
    const d=T.literalDeclaration(reflected,n),bs=T.binders(d.header);
    check(n+": exact reflected-after conclusion",eq(T.parseLean(d.result),T.parseLean("carry U (L-(i+1))="+value)));
    check(n+": caller room already supplied as i<W",bs.some(x=>x.name==="hi"&&eq(x.type,T.parseLean("i<W"))));
    check(n+": same P/U growth and head10 ports",["hGrowP","hPU","hP0"].every(n=>bs.some(x=>x.name===n)));
    check(n+": exact current phase predicate",bs.some(x=>eq(x.type,T.parseLean(kind+" P W i"))));
  }
  const generic=sd[names[0]], attach=sd.existing_exhaustive_six_next_attachment, wrapper=sd[names[1]];
  const requiredProofSpans=[
    ["generic starts with existing250 endpoint authority",generic,"have previous := same_matched_six_eighteen_return_not_fifteen P U W L i"],
    ["generic retains full previous result",generic,"refine ⟨previous,?_⟩"],
    ["endpoint room is directly retained",generic,"change j<W at room"],
    ["derived room in extended width",generic,"have jL : j<L := inside_extended j W L hLW room"],
    ["all endpoint aliases explicitly normalized",generic,"change R i+20=4*6+2*x+y at rBalance\n  change Q i=2*R i+z at qValue"],
    ["source low U bit retained",generic,"change carry U j=1 at uLow"],
    ["source low T bit retained",generic,"change carry T j=1 at tLow"],
    ["source low R bit retained",generic,"change carry R j=0 at rLow"],
    ["T emission uses U hypotheses",generic,"row_ng U L j hU jL hcU"],
    ["R emission uses T hypotheses",generic,"row_ng T L j hT jL hcT"],
    ["Q emission uses R hypotheses",generic,"row_ng R L j hR jL _hcR"],
    ["phase step uses same i/base6 and derived room",generic,"same_matched_ancestor_phase_step P U W i 6 hP room"],
    ["lower bit uses accepted lower supplier at same j",generic,"same_head_ten_lower_reflected_one P U W L j"],
    ["upper bit uses accepted upper supplier at same j",generic,"same_head_ten_upper_reflected_zero P U W L j"],
    ["later witness destructured once from invoked parent",attach,"obtain ⟨finish,base,parentBody,atSix⟩ := state"],
    ["later witness reconstructed exactly",attach,"refine ⟨finish,base,⟨parentBody,atSix⟩,?_⟩"],
    ["original Q18 guard and selected base6 remain distinct",attach,"intro initialEighteen baseSix"],
    ["endpoint theorem called on selected later finish",attach,"same_matched_six_eighteen_return_residual_next_support P U W L finish"],
    ["original17 uses current250 wrapper",wrapper,"have previous := same_small_low110_four_six_eleven_base_six_fifteen_exclusion P U W L i"],
    ["first witness obtained from same guarded parent result",wrapper,"obtain ⟨finish,parentBody,atSix⟩ := previous.2 qFour uSix qEleven"],
    ["first witness reconstructed exactly",wrapper,"refine ⟨finish,⟨parentBody,atSix⟩,?_⟩"],
    ["later attachment uses precise inherited ((finish+1)+1)",wrapper,"existing_exhaustive_six_next_attachment P U W L ((finish+1)+1)"],
    ["later parent comes from original selected first witness",wrapper,"hcU hcT hcR (atSix uTwelve)"]
  ];
  for(const [name,body,span]of requiredProofSpans)check(name,body.includes(span));
  const scalar=sd.six_residual_next_scalar;
  check("new scalar has only eight Nat variables",scalar.startsWith("private theorem six_residual_next_scalar\n    (u t r q s a b c : Nat)"));
  check("new scalar eliminates all free scalar outputs before closed decide",scalar.includes("all_goals subst t r s q\n  all_goals decide"));
  check("no omega in either new public proof body",[generic,wrapper].every(s=>!/\bomega\b/.test(s.slice(s.indexOf(":= by")+5))));
  check("no new finite-existence induction/choice in current attachments",[attach,wrapper].every(s=>!/\b(induction|Nat\.find|Classical\.choose|Exists\.choose)\b/.test(s)));
  check("historical original244 type-only qualification is explicit",/historical original244.*type input only/.test(input.inherited244_reference_qualification));
  const parentPeer=JSON.parse(bodies["dependencies/Source250_GENUINE_REVIEW.json"]);
  check("actual genuine250 authority exact blob",fingerprint(bodies["dependencies/Source250_GENUINE_REVIEW.json"]).git_blob_sha1==="3055013115e8bd7a6853f27259596a7a815fac0d");
  check("source250 authority remains source-only",JSON.stringify(parentPeer).includes("PASS_SOURCE_ONLY_NATIVE_REQUIRED"));
  return {schema:"p196-source251-independent-current-contract-review-v1",rows,
    totals:{comparisons:rows.length,pass:rows.filter(x=>x.pass).length,fail:rows.filter(x=>!x.pass).length},
    full_expanded_interfaces:expanded,entire_parent_joins:parentJoins,exact_helper_joins:copyJoins,
    used_definition_names:Object.keys(defs).sort(),author_and_historical_suites_executed:false};
}
