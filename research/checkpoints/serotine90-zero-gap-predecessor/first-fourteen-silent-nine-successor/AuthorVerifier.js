function verifySilentFourteenPacket(input) {
  const U = Function(input.utility_factory)();
  const checks = [];
  const id = s => U.rawIdentity(U.utf8Encode(s));
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  function check(name, ok, detail) {
    checks.push({name, passed:!!ok, ...(detail===undefined?{}:{detail})});
    if (!ok) throw new Error(name + (detail===undefined?"":": "+JSON.stringify(detail)));
  }
  function imports(raw) { return [...raw.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]); }
  function splitHeader(header) {
    let depth=0;
    for (let n=0;n<header.length;n++) {
      const c=header[n];
      if ("([{".includes(c)) depth++;
      else if (")]}".includes(c)) depth--;
      else if (c===":" && depth===0) return {binders:header.slice(0,n),result:header.slice(n+1).trim()};
    }
    throw new Error("missing top-level result colon");
  }
  function argumentsOf(header) {
    const s=splitHeader(header).binders, args=[];
    let depth=0, start=-1;
    for(let n=0;n<s.length;n++){
      if(s[n]==="("){if(depth===0)start=n+1;depth++;}
      else if(s[n]===")"){
        depth--;
        if(depth===0){
          const binder=s.slice(start,n), colon=binder.indexOf(":");
          if(colon<0)throw new Error("untyped public binder");
          args.push(...binder.slice(0,colon).trim().split(/\s+/));
        }
      }
    }
    return args;
  }
  function splitTop(s,delimiter) {
    let depth=0,start=0,out=[];
    for(let n=0;n<s.length;n++){
      if("([{".includes(s[n]))depth++;
      else if(")]}".includes(s[n]))depth--;
      else if(depth===0&&s.startsWith(delimiter,n)){
        out.push(s.slice(start,n).trim());start=n+delimiter.length;n+=delimiter.length-1;
      }
    }
    out.push(s.slice(start).trim());return out;
  }
  function existsBody(s) {
    let depth=0;
    for(let n=0;n<s.length;n++){
      if("([{".includes(s[n]))depth++;
      else if(")]}".includes(s[n]))depth--;
      else if(s[n]===","&&depth===0)return s.slice(n+1).trim();
    }
    throw new Error("missing existential body");
  }
  function facts(s) {
    s=s.trim();if(s.startsWith("∃"))s=existsBody(s);
    const parts=splitTop(s,"∧");
    return parts.length-1+(parts.at(-1).startsWith("∃")?facts(parts.at(-1)):1);
  }
  function tupleNames(raw,which) {
    const key=which==="obtain"?"  obtain ⟨":"  exact ⟨";
    const at=which==="obtain"?raw.indexOf(key):raw.lastIndexOf(key);
    if(at<0)throw new Error("missing "+which+" tuple");
    const start=at+key.length, end=raw.indexOf("⟩",start);
    return raw.slice(start,end).split(",").map(x=>x.trim());
  }
  function verifyPair(pair,label) {
    let current=pair.before;
    check(label+" before identity",same(id(current),pair.before_identity));
    for(let n=0;n<pair.stages.length;n++){
      const s=pair.stages[n];
      check(label+" forward span "+n,current.slice(s.offset,s.offset+s.before_text.length)===s.before_text);
      current=current.slice(0,s.offset)+s.after_text+current.slice(s.offset+s.before_text.length);
    }
    check(label+" complete forward",current===pair.after);
    check(label+" after identity",same(id(current),pair.after_identity));
    for(let n=pair.stages.length-1;n>=0;n--){
      const s=pair.stages[n];
      check(label+" inverse span "+n,current.slice(s.offset,s.offset+s.after_text.length)===s.after_text);
      current=current.slice(0,s.offset)+s.before_text+current.slice(s.offset+s.after_text.length);
    }
    check(label+" complete inverse",current===pair.before);
  }
  check("input status",input.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("known utility identity",id(input.utility_factory).computed_git_blob==="d4ec6c0305d42a82cbc634343405d2c4b66499eb");
  const files=input.files, api=JSON.parse(files["PublicAPI.json"]), types=JSON.parse(files["FullTypes.json"]),
    closure=JSON.parse(files["ImportClosure.json"]), scope=JSON.parse(files["NoveltyScope.json"]);
  const genericModule="P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor";
  const actualModule="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine";
  const parentGeneric="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture";
  const parentActual="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture";
  const foundation="P196.Foundations.LychrelDigitSums";
  const g=files["ZeroGapFirstFourteenSilentNineSuccessor.lean.txt"];
  const a=files["ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean.txt"];
  check("exact nine complete files",Object.keys(files).length===9);
  for(const [name,raw] of Object.entries(files)){
    check(name+" nonempty",typeof raw==="string"&&raw.length>0);
    check(name+" complete identity",same(id(raw),input.file_identities[name]));
  }
  check("selected frozen generic",id(g).computed_git_blob==="b07936a74528e567586536d967627390a55c33ea");
  check("selected frozen actual",id(a).computed_git_blob==="32f999dd4fd116deecc83315763c5e621a2666ed");
  check("generic import boundary",same(imports(g),[parentGeneric]));
  check("actual import boundary",same(imports(a),[genericModule,parentActual]));
  check("two new modules, three endpoints, fifty-one inputs",api.fresh_modules===2&&api.full_endpoints===3&&api.total_explicit_arguments===51);
  check("arity order",same(api.endpoints.map(r=>r.arity),[22,20,9]));
  check("full types use exactly the API type fields",same(types.endpoints,api.endpoints.map(r=>({module:r.module,endpoint:r.endpoint,arity:r.arity,explicit_arguments:r.explicit_arguments,full_header:r.full_header,full_example_header:r.full_example_header,full_result:r.full_result}))));
  check("full support definitions equal",same(types.full_support_definitions,api.full_support_definitions));
  for(const [name,definition] of Object.entries(api.full_support_definitions)){
    check(name+" nonempty complete definition",typeof definition==="string"&&definition.trim().startsWith("def "+name)&&definition.length>70);
    check(name+" exact source definition",g.includes(definition));
  }
  check("exact three support definitions",same(Object.keys(api.full_support_definitions),["MirrorNineState","MirrorNineColumn","FourteenSilentNextProfile"]));
  const audits=[files["ImportedGenericAudit.lean.txt"],files["ImportedActualAudit.lean.txt"]];
  check("two generic full examples",(audits[0].match(/^example\b/gm)||[]).length===2);
  check("one actual full example",(audits[1].match(/^example\b/gm)||[]).length===1);
  check("generic audit import",same(imports(audits[0]),[genericModule]));
  check("actual audit import",same(imports(audits[1]),[actualModule]));
  for(const [n,audit] of audits.entries()){
    check("audit "+n+" opens old raw definitions",audit.includes("open "+parentGeneric+"\n"));
    check("audit "+n+" opens new support definitions",audit.includes("open "+genericModule+"\n"));
  }
  check("raw audit does not open unreachable Clock",!audits[0].includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"));
  check("actual audit opens reachable Clock",audits[1].includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\n"));
  for(const [n,row] of api.endpoints.entries()){
    const source=n<2?g:a, audit=n<2?audits[0]:audits[1];
    check("endpoint "+n+" FQN",row.endpoint===row.module+"."+row.theorem_name);
    check("endpoint "+n+" canonical path",row.path==="lean/"+row.module.replace(/\./g,"/")+".lean");
    check("endpoint "+n+" all typed binders",same(argumentsOf(row.full_header),row.explicit_arguments));
    check("endpoint "+n+" explicit count",row.explicit_arguments.length===row.arity);
    check("endpoint "+n+" full source boundary",source.includes(row.full_header+" := by"));
    check("endpoint "+n+" full result",splitHeader(row.full_header).result===row.full_result.trim());
    check("endpoint "+n+" complete example header",row.full_example_header===row.full_header.replace("theorem "+row.theorem_name,"example"));
    check("endpoint "+n+" complete imported boundary",audit.includes(row.full_example_header+" := by"));
    check("endpoint "+n+" all imported application arguments",audit.includes("  exact "+row.endpoint+" "+row.explicit_arguments.join(" ")));
    check("endpoint "+n+" source identity",row.source.git_blob===id(source).computed_git_blob&&row.source.bytes===id(source).bytes&&row.source.sha256===id(source).sha256);
    check("endpoint "+n+" audit identity",row.audit.git_blob===id(audit).computed_git_blob&&row.audit.bytes===id(audit).bytes&&row.audit.sha256===id(audit).sha256);
    check("endpoint "+n+" source axiom observation",source.includes("#print axioms "+row.theorem_name));
  }
  const old=input.parent_header, fresh=api.endpoints[2].full_header;
  check("old actual header is literal",input.sources[parentActual].includes(old+" := by"));
  check("old actual source binding",id(input.sources[parentActual]).computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320");
  check("old raw source binding",id(input.sources[parentGeneric]).computed_git_blob==="0fe57aee29e7423938d8b60a2af8adb9fea6de10");
  check("same nine caller variables",same(argumentsOf(old),argumentsOf(fresh))&&argumentsOf(fresh).length===9);
  const renamed=old.replace("theorem actual196_five_two_seven_nine_first_departure","theorem "+api.endpoints[2].theorem_name);
  check("complete parent type prefix is literal",fresh.startsWith(renamed+" ∧\n"));
  check("sole appended guard is exact",fresh.slice(renamed.length)===input.appended_guard);
  check("parent result65",facts(splitHeader(old).result)===65);
  check("current result66",facts(splitHeader(fresh).result)===66);
  check("complete original obtain tuple",same(tupleNames(a,"obtain"),input.parent_terms)&&input.parent_terms.length===76);
  check("complete original result tuple plus one proof",same(tupleNames(a,"exact"),[...input.parent_terms,"hNext"]));
  check("actual calls parent once",(a.match(/\.actual196_five_two_seven_nine_first_departure\n/g)||[]).length===1);
  check("actual parent uses supplied k d W",a.includes("      k d W hd hW h0 h1 h2 h3\n"));
  check("actual raw call preserves all SAME rows",a.includes("(columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W i\n      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd\n      (by omega) hProfile hFourteen hNine hNextNine"));
  check("actual room inherited",fresh.includes("i+4 < V ∧ 2*i < V"));
  check("actual no representative reselection",!/\bcanonical_exists\b|\bClassical\.choose\b|\bchoose\b/.test(a));
  check("actual keeps clock for final result",a.includes("have hClockCopy := hclock")&&tupleNames(a,"exact").includes("hclock"));
  check("scalar guards are result-only",!splitHeader(fresh).binders.includes("hNextNine")&&input.appended_guard.includes("columnSum d W (i+1) = 9 →"));
  check("retention metadata matches",api.retention.same_parent_facts===65&&api.retention.actual_result_facts===66&&api.retention.old_constructor_components===76&&api.retention.new_constructor_components===77);
  check("native operations zero",api.native_executions===0&&api.scalar_searches===0&&api.provider_acquisitions===0&&api.ref_writes===0&&api.runtime_admission===null);
  check("no unsafe proof escape",![g,a,...audits].some(s=>/\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|^\s*axiom\s/m.test(s)));
  check("ordinary inherited proof options",[g,a].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")));
  const required=[
    "have hCuts := hProfile",
    "dsimp only [FirstDepartureProfile] at hCuts",
    "have hNextIndex : (i+1)+1 = i+2 := by omega",
    "have hVPreviousReflect : V-1-i = V-(i+1) := by omega",
    "have hVReflect : V-1-(i+1) = V-(i+2) := by omega",
    "have hWReflect : W-1-(i+1) = W-(i+2) := by omega",
    "extended v V (V-(i+1)) = 4 + carry v (V-(i+1))",
    "rw [hFourteen, hVPreviousReflect] at h",
    "rw [hvq (i+1) hjW, hVL, hDelay] at hEmission",
    "rw [hNextIndex, hVL] at hVLow",
    "rw [hVReflect] at hVHigh",
    "rw [hNextIndex, hQL] at hQLow",
    "rw [hWReflect, hQHighZero] at hQHigh",
    "rw [hNextIndex, hPLowZero] at hPLow",
    "rw [hWReflect, hPHighOne] at hPHigh",
    "have hPCases : p (i+1) = 9 ∨ p (i+1) = 14 := by omega",
    "have hMirror : MirrorNineState v q p V W (i+2)",
    "have hOriginal := hState",
    "change (0 : Nat) = 1 at hImpossible",
    "have hPreviousReflect : V-1-(i-1) = V-i := by omega",
    "rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h",
    "have hNextPrevious : v ((i+1)-1) = 9 := by"
  ];
  required.forEach((s,n)=>check("explicit proof normalization "+n,g.includes(s)));
  for(const name of ["hDeltaBound","hEtaBound","hThetaBound","hVLNextBound","hPLNextBound"]){
    check("physical bounded carry "+name,g.includes("have "+name+" := carry_bounded"));
  }
  check("actual gamma and delta in result",api.full_support_definitions.FourteenSilentNextProfile.includes("let γ := carry v (V-(i+1))")&&api.full_support_definitions.FourteenSilentNextProfile.includes("let δ := carry v (V-(i+2))"));
  check("public actual delta remains bounded",api.full_support_definitions.FourteenSilentNextProfile.includes("δ ≤ 1"));
  check("mirror entry is i+2",api.full_support_definitions.FourteenSilentNextProfile.includes("MirrorNineState v q p V W (i+2)"));
  check("transitional q4 retained",api.full_support_definitions.FourteenSilentNextProfile.includes("q (i+1) = 4"));
  check("mirror seven cut clauses",facts(api.full_support_definitions.MirrorNineState.split(":=").slice(1).join(":="))===7);
  check("mirror transfer retains old and new states",api.full_support_definitions.MirrorNineColumn.includes("MirrorNineState v q p V W i ∧")&&api.full_support_definitions.MirrorNineColumn.includes("MirrorNineState v q p V W (i+1)"));
  check("mirror caller has no extra positivity premise",!argumentsOf(api.endpoints[1].full_header).includes("hi0")&&g.includes("have hi0 : 0 < i := by"));
  check("no infinite-corridor or realizability claim",api.scope.independent_realizability_claim===false&&api.scope.infinite_mirror_corridor_claim===false&&api.scope.new_mirror_exit_claim===false&&api.scope.global_exclusion===false);
  check("closure exact seventeen",Object.keys(input.sources).length===17&&closure.rows.length===17&&closure.ordered.length===17);
  check("closure no missing input",same(closure.missing,[]));
  check("closure roots exact",same(closure.roots,[genericModule,actualModule]));
  const seen=new Set();
  for(const row of closure.rows){
    const raw=input.sources[row.module];
    check("closure source "+row.module,!!raw&&same(id(raw),{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
    check("closure imports "+row.module,same(imports(raw),row.imports));
  }
  for(const m of closure.ordered){
    const deps=imports(input.sources[m]).filter(x=>x!=="Std");
    check("topological imports "+m,deps.every(x=>seen.has(x)));
    seen.add(m);
  }
  check("new source copies identical",input.sources[genericModule]===g&&input.sources[actualModule]===a);
  check("Foundation exact",id(input.sources[foundation]).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("effective generic21134 repair exact",id(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]).computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
  for(const law of ["folded_delay_update","folded_emission_overflow","folded_carry_transition","next_column_no_overflow","carry_bounded"]){
    check("existing Foundation declaration "+law,new RegExp("\\b(?:theorem|lemma) "+law+"\\b").test(input.sources[foundation]));
    check("existing Foundation law used "+law,g.includes(law));
  }
  check("prior corrected source peer",closure.parent_peer==="62bb40d49760845805c1e58ee84c8d744da0874d"&&api.source_peers.first_departure===closure.parent_peer);
  check("current accepted native5 is attribution only",closure.accepted_native5_reference==="f5571b5441e501e695ca2d763489a736720087bd"&&closure.runtime_admission===null);
  check("owned issue scope announced",scope.announcement.issue===505&&scope.announcement.comment_id===8070813629&&scope.announcement.root_confirmed===true);
  check("recorded bounded issue snapshot count",input.issue_snapshot_evidence.comment_ids.length===scope.current_issue_comment_count&&input.issue_snapshot_evidence.comment_count===138&&scope.current_issue_comment_count===138);
  check("two bounded searches had no returned matches",input.searches.length===2&&input.searches.every(s=>s.structuredContent.results.length===0));
  check("existing R129 complete source identity",id(input.r129_source).computed_git_blob==="3671ef590a197ec91a4988b81296b898a36a8df1");
  for(const r of scope.existing_supplier.public_interfaces.headers){
    check("existing R129 full interface "+r.name,input.r129_source.includes(r.header+" := by"));
  }
  check("R129 extra ports are explicit",scope.existing_supplier.public_interfaces.headers[0].header.includes("hR0")&&scope.existing_supplier.public_interfaces.headers[0].header.includes("hTTwo")&&scope.existing_supplier.public_interfaces.headers[0].header.includes("hPrevious")&&scope.existing_supplier.public_interfaces.headers[0].header.includes("hTerminal"));
  check("R129 source excluded from new import closure",!closure.rows.some(r=>r.computed_git_blob==="3671ef590a197ec91a4988b81296b898a36a8df1"));
  check("only fixed symbolic rows, no scalar census",scope.operations.scalar_census===0&&input.fixed_rows.length===5);
  for(const [n,r] of input.fixed_rows.entries()){
    const mod=(x,y)=>x%y, div=(x,y)=>Math.floor(x/y);
    check("fixed successor "+n+" actual delayed emission",r.q===mod(r.v+1,10)+4+r.gamma);
    check("fixed successor "+n+" reflected v recurrence",r.gamma===div(r.v+r.delta,10));
    check("fixed successor "+n+" low v recurrence",r.v_low_next===div(r.v+1,10));
    check("fixed successor "+n+" q high/low recurrences",0===div(r.q+r.eta,10)&&r.q_low_next===div(r.q,10));
    check("fixed successor "+n+" nongrowing q emission",r.p===2*r.q+r.eta);
    check("fixed successor "+n+" p high/low recurrences",1===div(r.p+r.theta,10)&&r.p_low_next===div(r.p,10));
    check("fixed successor "+n+" nongrowing p emission",9+10*(r.p_low_next+1)===2*r.p+r.theta);
  }
  const mirror=input.mirror_fixed_row;
  check("fixed mirror transition is prescribed",same(mirror,{previous:9,v:9,q:9,p:9,d:9,v_low:1,v_high:0,q_low:0,q_high:1,p_low:0,p_high:1}));
  check("fixed mirror growing emission",mirror.q===(mirror.v+mirror.v_low)%10+(mirror.previous+mirror.v_high)%10);
  check("fixed mirror q emission",mirror.p+10*(0+1)===2*mirror.q+0+1);
  check("fixed mirror p emission",mirror.d+10*(0+1)===2*mirror.p+0+1);
  check("nine creation inverse pairs",input.inverse.files.length===9&&input.inverse.header_correspondences.length===4);
  for(const pair of input.inverse.files){
    check(pair.name+" inverse selects complete file",pair.before===""&&pair.after===files[pair.name]&&pair.stages.length===1);
    verifyPair(pair,pair.name);
  }
  for(const [n,pair] of input.inverse.header_correspondences.entries())verifyPair(pair,"header "+n);
  check("whole creation count exact",same(input.inverse.counts,{files:9,creation_stages:9,header_pairs:4,header_stages:5}));
  check("no source correction hidden",input.inverse.source_corrections.length===0&&input.inverse.native_execution===false);
  return {schema:"p196-first-fourteen-silent-nine-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",passed:checks.length,failed:0,
    scope:{new_modules:2,full_endpoints:3,arities:[22,20,9],explicit_arguments:51,source_nodes:17,retained_facts:65,current_facts:66,old_tuple_components:76,new_tuple_components:77,
      fixed_successor_evaluations:5,mirror_evaluations:1,new_candidate_positions:0,native_executions:0,provider_acquisitions:0,ref_writes:0},
    limitations:["Pure JavaScript source, exact-data, fixed-algebra and inverse verification; not Lean elaboration.","The five fixed successor assignments are prescribed formula checks, not a candidate enumeration or a proof of realizability.","No new native allocation or acceptance is claimed."],
    checks};
}