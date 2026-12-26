"use strict";
function verifySource35FourteenFifth(input) {
  const checks = [];
  function check(name, ok, detail) {
    checks.push({name, pass: !!ok, ...(detail === undefined ? {} : {detail})});
  }
  const U = Function(input.byte_utility + ";return P196RawDataBytes;")();
  function identity(s) {
    const v=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
    return {git_blob:v.computed_git_blob,bytes:v.bytes,sha256:v.sha256};
  }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const occ=(s,x)=>x.length ? s.split(x).length-1 : 0;
  const parse=k=>JSON.parse(input.files[k].content);
  const trim=s=>s.trimEnd();
  function header(body,name) {
    const m=new RegExp("^(?:theorem|lemma) "+name+"\\b","m").exec(body);
    if(!m)throw Error("Missing declaration "+name);
    const end=body.indexOf(":=",m.index);
    if(end<0)throw Error("Missing declaration delimiter "+name);
    return body.slice(m.index,end).trimEnd();
  }
  function args(h) {
    let i=h.indexOf("\n"), names=[];
    while(i<h.length) {
      while(/\s/.test(h[i]||"") && i<h.length)i++;
      if(h[i]===":")return names;
      if(h[i]!=="(")throw Error("Unexpected public binder "+h.slice(i,i+60));
      const start=++i;let depth=1;
      while(i<h.length&&depth){if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}
      if(depth)throw Error("Unbalanced public binder");
      const b=h.slice(start,i-1), col=b.indexOf(":");
      if(col<0)throw Error("Missing binder type");
      names.push(...b.slice(0,col).trim().split(/\s+/));
    }
    throw Error("Missing result colon");
  }
  const api=parse("api"),types=parse("types"),cl=parse("closure"),support=parse("support"),global=parse("global"),contract=parse("contract");
  const sourceBodies=input.source_closure_bodies;
  const NS="P196.Actual196NongrowthAdjacency.";
  const names=[
    NS+"ZeroGapTwoElevenThreeSevenSevenImpossible",
    NS+"ZeroGapActualSource35FourteenParentFifthExclusion",
    NS+"ZeroGapSource35FourteenParentFifthContext"
  ];
  const sourceKeys=["generic_source","actual_source","context_source"];
  const auditKeys=["generic_audit","actual_audit","context_audit"];
  const expectedPins=["33b56d8917311374d2ce15a77902f8bb61eccda6","162c0e54028953aeef280994f16341b405f8f726","fa938f844e146c10d8a48efda000803d9eb97cfb"];
  check("input schema",input.schema==="p196-source35-fourteen-parent-fifth-author-input-v1");
  check("utility exact immutable source",identity(input.byte_utility).git_blob===input.byte_utility_source&&input.byte_utility_source==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("thirteen complete publication bodies",Object.keys(input.files).length===13);
  for(const [key,f] of Object.entries(input.files)){
    check("identity "+key,eq(identity(f.content),{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}));
    check("checkpoint-only destination "+key,f.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/source35-fourteen-parent-fifth-context-exclusion/")&&!f.path.includes(".."));
  }
  check("new three/four/46 API",api.new_module_count===3&&api.full_endpoint_count===4&&api.total_explicit_arguments===46);
  check("complete arity vector",eq(api.argument_counts,[14,9,10,13])&&eq(types.argument_counts,[14,9,10,13]));
  check("complete endpoint count",api.endpoints.length===4&&types.endpoints.length===4);
  for(let i=0;i<3;i++){
    const s=input.files[sourceKeys[i]],a=input.files[auditKeys[i]],m=api.modules[i];
    check("selected source pin "+i,s.git_blob===expectedPins[i]);
    check("module/API body "+i,m.module===names[i]&&sourceBodies[names[i]]===s.content);
    check("module API identities "+i,eq(m.source,identity(s.content))&&eq(m.full_audit,identity(a.content)));
    check("audit sole import "+i,eq(a.content.match(/^import .+$/gm),["import "+names[i]]));
    check("namespace exact "+i,s.content.includes("namespace "+names[i]+"\n")&&s.content.endsWith("end "+names[i]+"\n"));
    for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 2000000"])
      check("source/audit option "+i+" "+opt,s.content.includes("set_option "+opt+"\n")&&a.content.includes("set_option "+opt+"\n"));
    check("no proof placeholder or special trusted tactic "+i,!/\b(sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\b/m.test(s.content));
    check("no hidden global caller variables "+i,!/^\s*(?:variable|variables)\b/m.test(s.content));
    check("source explicit native pending "+i,s.content.includes("SOURCE_ONLY_NATIVE_PENDING"));
  }
  const expectedArguments=[
    ["v","q","V","Q","hv","hq","hVQ","hvq","hW","h0","h1","h2","h3","h4"],
    ["k","d","L","hd","hL","h0","h1","h2","h3"],
    ["k","r","W","hr","hW","h0","h1","h2","h3","h4"],
    ["T","L","e","q","z","y","x","r","hT","hq","hDonor","hq4","he"]
  ];
  for(let i=0;i<4;i++){
    const e=api.endpoints[i],t=types.endpoints[i],body=sourceBodies[e.module];
    const mi=names.indexOf(e.module),audit=input.files[auditKeys[mi]].content;
    const h=header(body,e.name),a=args(h);
    check("literal complete header "+i,h===e.full_public_header&&h===t.full_public_header);
    check("complete explicit names "+i,eq(a,expectedArguments[i])&&eq(a,e.explicit_arguments)&&eq(a,t.explicit_arguments));
    check("complete explicit arity "+i,a.length===api.argument_counts[i]&&a.length===e.explicit_argument_count);
    check("single source boundary "+i,occ(body,h+" := by")===1&&e.source_delimiter===" := by"&&t.header_delimiter===" := by");
    const example=h.replace(/^theorem \S+/,"example")+" := by\n  exact "+e.fully_qualified_name+" "+a.join(" ");
    check("full imported exact application "+i,example===e.full_imported_example&&example===t.full_imported_example&&occ(audit,example)===1);
    check("exact source and audit axiom commands "+i,occ(body,"#print axioms "+e.name+"\n")===1&&occ(audit,"#print axioms "+e.fully_qualified_name+"\n")===1);
    check("full endpoint source/audit binding "+i,eq(e.source,identity(body))&&eq(e.audit,identity(audit)));
  }
  check("no additional imported examples",auditKeys.map(k=>(input.files[k].content.match(/^example\b/gm)||[]).length).join(",")==="1,2,1");
  check("graph size13/18",cl.node_count===13&&cl.nodes.length===13&&cl.edge_count===18&&cl.edges.length===18);
  check("new graph roots exact",eq(cl.new_modules,names));
  check("complete closure pool exact",Object.keys(sourceBodies).length===13&&cl.nodes.every(n=>Object.prototype.hasOwnProperty.call(sourceBodies,n.module)));
  const position=new Map(cl.nodes.map((n,i)=>[n.module,i]));
  let derivedEdges=[];
  for(const [i,n] of cl.nodes.entries()){
    const b=sourceBodies[n.module],imports=[...b.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]);
    check("closure body identity "+n.module,eq(identity(b),n.source));
    check("closure exact import list "+n.module,eq(imports,n.imports));
    check("closure topology "+n.module,n.topological_ordinal===i&&imports.every(x=>x==="Std"||position.has(x)&&position.get(x)<i));
    check("closure canonical path and null new authority "+n.module,n.canonical_path==="lean/"+n.module.replaceAll(".","/")+".lean"&&n.current_runtime_authority===null);
    derivedEdges.push(...imports.filter(x=>x!=="Std").map(x=>({from:n.module,to:x})));
  }
  check("all direct graph edges literal",eq(derivedEdges,cl.edges));
  check("Std boundary",eq(cl.external_toolchain_imports,["Std"])&&cl.toolchain==="leanprover/lean4:v4.19.0");
  check("API closure identity",eq(api.source_closure,identity(input.files.closure.content)));
  const fixedSuppliers={
    "P196.Foundations.LychrelDigitSums":"8a865176625283648a8a20dd2411ed77670eb0a2",
    [NS+"ZeroGapTwoElevenIncomingClock"]:"5207a3b59edc247497c92b80195729de356335ed",
    [NS+"ZeroGapFiveTwoIncomingGrowth"]:"25137efc804f29b5b1fdb1571764fd975dac8db3",
    [NS+"FiveTwoSevenIncomingProfile"]:"3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
    [NS+"TenFourSurvivingParentIncomingProfile"]:"5a1a6c085e30c0696057cfddf27d599ae3760c67",
    [NS+"Source35FifthColumnConstraint"]:"fcec47e0a7534dec58a8653d3e0a858f237e5971",
    "P196Research82.Source35OriginalRowIdentification":"babc3348d95c38e983c948a7913ece850b6a7bda",
    "P196.Agent104P620Witness.PrefixInverse":"c9ba79545ec486297946c418014190f1e6f3a1f0",
    "P196.Agent104P620Witness.ActualPrefix":"bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
    "P196.Agent104P620Witness.PalindromeBridge":"0d9ed78cb9e12252b4e6564e61e362d4a36b5f81"
  };
  for(const [module,pin]of Object.entries(fixedSuppliers))
    check("immutable selected supplier "+module,identity(sourceBodies[module]).git_blob===pin);
  check("five exact literal helper blocks",support.copied_private_helpers.length===5);
  for(const [i,h]of support.copied_private_helpers.entries()){
    const donor=input.provenance_bodies[h.donor_module];
    check("helper donor identity "+i,eq(identity(donor),h.donor_source));
    check("helper literal donor inclusion "+i,occ(donor,h.body)===1);
    check("helper literal destination inclusion "+i,occ(sourceBodies[h.destination_module],h.body)===1);
  }
  check("no new public support definition",support.new_public_support_definitions.length===0);
  check("two inherited definitions only",support.inherited_public_definitions.length===2);
  for(const d of support.inherited_public_definitions){
    check("definition literal "+d.local_name,occ(sourceBodies[d.module],d.declaration)===1);
    check("definition source identity "+d.local_name,identity(sourceBodies[d.module]).git_blob===d.source_blob);
  }
  const donor=support.inherited_public_definitions.find(x=>x.local_name==="DonorNongrowingRows");
  check("DonorNG38 fields retained",donor.declaration.split(" ∧\n").length===38);
  check("types inherited definition copies exact",eq(types.inherited_public_definitions,support.inherited_public_definitions));
  for(const s of support.supplier_public_types){
    check("supplier full public type "+s.name,header(sourceBodies[s.module],s.name)===s.full_public_header);
    check("supplier exact source "+s.name,eq(identity(sourceBodies[s.module]),s.source));
  }
  check("API same complete supplier types",eq(api.supplier_public_types,support.supplier_public_types));
  for(const f of support.foundation_public_types){
    check("Foundation full public declaration "+f.name,header(sourceBodies["P196.Foundations.LychrelDigitSums"],f.name)===f.full_type);
    check("Foundation selected type source "+f.name,eq(identity(sourceBodies["P196.Foundations.LychrelDigitSums"]),f.source));
  }
  for(const [id,rec]of Object.entries(input.held_supplier_audits)){
    check("held full audit identity "+id,identity(rec.audit).git_blob===rec.audit_git_blob);
    const mod=id==="first_edge"?NS+"TenFourSurvivingParentIncomingProfile":NS+"Source35FifthColumnConstraint";
    const hh=support.supplier_public_types.filter(s=>s.module===mod);
    for(const h of hh){
      const example=h.full_public_header.replace(/^theorem \S+/,"example");
      check("held supplier complete imported type "+h.name,rec.audit.replace(/\s+/g," ").includes(example.replace(/\s+/g," ")+" :="));
    }
  }
  const g=input.files.generic_source.content,a=input.files.actual_source.content,c=input.files.context_source.content;
  const genericFragments=[
    "have hbase := two_incoming_two_eleven_clock\n    v q V Q hv hq hVQ hvq (by omega) h0 h1",
    "have hQ6 : 6 ≤ Q := by",
    "have hs := hq.2.2.2.1 0 (by omega)",
    "have hi : Q-1-0 = 4 := by omega",
    "rw [hi, hq0, hq4] at hs",
    "have hV5 : 5 ≤ V := by omega",
    "let a := carry v 2","let b := carry v (V-2)","let c := carry v (V-3)","let h := carry v (V-4)",
    "have hl2 : carry v 3 = (v 2+a)/10 := rfl",
    "change (v 3 + carry v 3)/10 = (v 3+b)/10",
    "have hdelay : 5 ≤ (v 3 + carry v (V-4))%10 := by",
    "rcases hcases with hc0 | hc1\n    · rw [hc0]\n      omega\n    · rw [hc1]\n      omega",
    "have hcol4 : nextColumns v V 4 = 3 := (hvq 4 (by omega)).trans hq4"
  ];
  for(const [i,f]of genericFragments.entries())check("raw physical/normalization boundary "+i,g.includes(f));
  check("width6 before fifth growing emission",g.indexOf("have hQ6")<g.indexOf("have heg4"));
  for(const n of ["a","b","c","h"])check("actual physical bit explicitly bounded "+n,g.includes("have h"+(n==="a"?"a":n==="b"?"b":n==="c"?"c":"h")+" : "+n+" ≤ 1 := carry_bounded"));
  check("raw caller no palindrome/age guard",!/\b(?:Palindrome|Canonical|orbit|hk|hV5|hQ6)\b/.test(api.endpoints[0].full_public_header));
  check("actual first caller no age guard",eq(args(api.endpoints[1].full_public_header),expectedArguments[1])&&!/\(hk/.test(api.endpoints[1].full_public_header));
  const actualFragments=[
    "have hk3 : 3 ≤ k := by omega",
    "actual196_five_two_seven_incoming_profile k L 14 d",
    "have hzh : z = 7 ∧ h = 0 := by",
    "have hp4 : columnSum p L 4 = 7 := by omega",
    "have hi : k-2+1 = k-1 := by omega",
    "have hi : k-3+1 = k-2 := by omega",
    "canonical_step_pair_predecessor (orbit 196 (k-2)) p L",
    "canonical_step_pair_predecessor (orbit 196 (k-3)) x X",
    "exact two_incoming_two_eleven_three_seven_seven_impossible",
    "(fun i hi => (hxv i hi).symm) hnextW",
    "k W 1 1 r hk hr hW (by decide) (by decide) (by decide)",
    "rw [hLW] at hd hdAdm hdNG hdHead hoptions hdWidth hdr",
    "have hb0 : b = 0 := by",
    "have hb1 : b = 1 := by omega",
    "have hd3fourteen : columnSum d W 3 = 14 := by omega",
    "have hd4 : columnSum d W 4 = 14 := by",
    "(k-1) d W hd hW hd0 hd1 hd2 hd3fourteen",
    "refine ⟨d, hd, hdAdm, hdNG, hdWidth, hdr, ?_, ?_, hdHigh⟩",
    "simpa only [hb0] using hdLow"
  ];
  for(const [i,f]of actualFragments.entries())check("actual same/time/selection boundary "+i,a.includes(f));
  check("complete forward fifth disjunction remains public",api.endpoints[2].full_public_header.includes("(h4 : columnSum r W 4 = 9 ∨ columnSum r W 4 = 10)"));
  check("actual selector no palindrome premise",!api.endpoints[2].full_public_header.includes("Palindrome"));
  const contextFragments=[
    "DecimalWidthGrowth.numeric196_width_bounds (T-13)",
    "have hL6 : 6 ≤ L := by omega","have hParts := hDonor",
    "three_nongrowing_fifth_columns\n    (columnSum x L) (columnSum y L) (columnSum z L) L e",
    "(hxColumns 4 (by omega)) (hyColumns 4 (by omega))",
    "((hzColumns 4 (by omega)).trans hq4) he",
    "growing_parent_fifth_column\n    (columnSum r (L-1)) (L-1) e 1 1",
    "((hrColumns 4 (by omega)).trans hFifth.1)",
    "have hr4 : columnSum r (L-1) 4 = 9+e",
    "(T-17) r (L-1) hrCan (by omega) hr0 hr1 hr2 hr3 hr4cases",
    "refine ⟨hDonor, hr4, ?_⟩",
    "have htime : (T-17)-1 = T-18 := by omega",
    "simpa only [htime] using hSelected"
  ];
  for(const [i,f]of contextFragments.entries())check("selected donor same fifth/time boundary "+i,c.includes(f));
  const extraction=/obtain ⟨([\s\S]*?)⟩ := hParts/.exec(c.slice(c.indexOf("have hParts := hDonor")));
  check("exact38-field donor extraction",!!extraction&&extraction[1].split(",").map(x=>x.trim()).length===38);
  check("donor retained intact in full result",occ(api.endpoints[3].full_public_header,"DonorNongrowingRows T L q z y x r 0 1 1 1")===2);
  check("explicit donor target canonical input",api.endpoints[3].full_public_header.includes("(hq : Canonical (orbit 196 (T-13)) q L)"));
  check("explicit donor fifth and bit inputs",api.endpoints[3].full_public_header.includes("(hq4 : columnSum q L 4 = 2+9*e) (he : e ≤ 1)"));
  check("late donor age explicit; width internally derived",api.endpoints[3].full_public_header.includes("(hT : 110 ≤ T)")&&!api.endpoints[3].full_public_header.includes("(hL"));
  check("old global full12 exact source",eq(identity(input.historical_original81.source),global.original_source)&&eq(identity(input.historical_original81.source),input.historical_original81.identity));
  check("old global complete header retained",header(input.historical_original81.source,global.original_endpoint)===global.original_full_public_header);
  check("old global explicit12 retained",args(global.original_full_public_header).length===12&&global.original_explicit_argument_count===12);
  check("old global never modified or invoked",global.original_source_modified===false&&global.original_caller_invoked_by_new_sources===false&&!sourceKeys.some(k=>input.files[k].content.includes(global.original_endpoint)));
  check("qualification does not assert global exclusion or occurrence",global.new_global_exclusion_claim===false&&global.new_occurrence_claim===false&&global.remaining_global_projection.includes("has not been projected"));
  check("no new palindrome premise",global.no_new_palindrome_or_first_hit_premise===true&&api.endpoints.every(e=>!e.full_public_header.includes("Palindrome")));
  check("context parameters remain visible",global.explicit_new_context.donor==="DonorNongrowingRows T L q z y x r 0 1 1 1");
  check("pending source35 fifth dependency status explicit",cl.nodes.find(n=>n.module===NS+"Source35FifthColumnConstraint").status==="REVIEWED_SOURCE_SYNTAX_REPAIR_NATIVE_PENDING");
  check("runtime and pending supplier qualification",Object.values(api.runtime_authority).slice(0,4).every(x=>x===null)&&api.runtime_authority.source_only_unresolved_suppliers.length===5);
  check("all new runtime fields null",Object.values(contract.new_runtime).every(x=>x===null));
  check("operations remain source-only",Object.values(input.operations).every(x=>x===0)&&Object.values(contract.operations).every(x=>x===0));
  check("full contract scope",eq(contract.scope,{new_modules:3,full_endpoints:4,total_explicit_arguments:46,argument_counts:[14,9,10,13],retained_selected_donor_facts:38}));
  const inv=input.complete_inverse;
  check("complete inverse identity",eq(identity(JSON.stringify(inv,null,2)+"\n"),input.complete_inverse_identity));
  check("thirteen complete inverse pairs",inv.pair_count===13&&inv.pairs.length===13);
  let stageCount=0,positionCount=0;
  for(const pair of inv.pairs){
    const f=input.files[pair.key];
    check("whole-file endpoints "+pair.key,pair.before===""&&pair.after===f.content&&pair.path===f.path&&eq(pair.final_identity,identity(f.content)));
    let current=pair.before;
    for(const [i,s]of pair.stages.entries()){
      check("forward whole-file stage "+pair.key+"/"+i,s.before===current&&eq(s.before_identity,identity(s.before))&&eq(s.after_identity,identity(s.after)));
      if(s.kind==="whole_file_creation"){
        check("literal creation stage "+pair.key+"/"+i,s.before===""&&s.positions===1);
      } else {
        check("literal single-span preparation "+pair.key+"/"+i,occ(s.before,s.span.before)===s.positions&&s.positions===1&&s.before.replace(s.span.before,s.span.after)===s.after);
      }
      current=s.after;stageCount++;positionCount+=s.positions;
    }
    check("complete forward output "+pair.key,current===f.content);
    check("complete inverse boundary "+pair.key,pair.full_inverse.before===f.content&&pair.full_inverse.after==="");
    for(const [i,s]of pair.full_inverse.stages.entries()){
      check("inverse whole-file stage "+pair.key+"/"+i,s.before===current&&eq(s.before_identity,identity(s.before))&&eq(s.after_identity,identity(s.after)));
      if(s.span)check("literal inverse replacement "+pair.key+"/"+i,occ(s.before,s.span.before)===s.positions&&s.before.replace(s.span.before,s.span.after)===s.after);
      current=s.after;
    }
    check("inverse returns empty "+pair.key,current==="");
  }
  check("exact sixteen stages and positions",stageCount===16&&positionCount===16&&inv.stage_count===16&&inv.position_count===16);
  check("historical mutation count zero",inv.historical_files_modified===0);
  check("generic preparation matches whole history",input.construction.generic_preparation.before===inv.pairs.find(p=>p.key==="generic_source").stages[0].after&&input.construction.generic_preparation.after===g);
  check("actual preparation matches whole history",input.construction.actual_preparation.before===inv.pairs.find(p=>p.key==="actual_source").stages[0].after&&input.construction.actual_preparation.after===a);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-source35-fourteen-parent-fifth-source-checks-v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,qualification:"Pure JavaScript complete-source/interface/inverse checks; no Lean compilation, kernel verification, original intake or automatic original12 projection.",checks};
}
