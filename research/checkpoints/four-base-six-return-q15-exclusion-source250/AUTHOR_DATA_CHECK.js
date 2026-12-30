function verifySource250(ctx) {
  const rows=[], add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const occurrences=(s,t)=>s.split(t).length-1;
  const source=ctx.source,audit=ctx.audit;
  const defs=makeDefinitions([ctx.source228,ctx.source242,ctx.source244,ctx.source246,ctx.source247,ctx.source248,ctx.source249,source]);
  const names=["same_matched_six_eighteen_return_not_fifteen","same_small_low110_four_six_eleven_base_six_fifteen_exclusion"];
  const used=new Set(), interfaceRows=[];
  for(const name of names){
    const d=literalDeclaration(source,name),l=literalDeclaration(audit,"literal_"+name);
    const a=binders(d.header),b=binders(l.header);
    add("public/full literal17 "+name,a.length===17&&b.length===17);
    for(let i=0;i<a.length;i++){
      add(name+" literal binder name "+i,a[i].name===b[i]?.name);
      add(name+" complete literal input "+a[i].name,!!b[i]&&eq(expand(a[i].type,defs,used),b[i].type));
    }
    const expanded=expand(parseLean(d.result),defs,used),literal=parseLean(l.result);
    add(name+" complete expanded literal result",eq(expanded,literal));
    const call="exact "+name+" "+a.map(x=>x.name).join(" ");
    add(name+" complete ordered literal application",occurrences(audit,call)===1);
    interfaceRows.push({name,arity:a.length,input_names:a.map(x=>x.name),input_type_fingerprints:a.map(x=>({name:x.name,...fingerprint(JSON.stringify(canonicalAst(expand(x.type,defs)))+"\n")})),result_fingerprint:fingerprint(JSON.stringify(canonicalAst(expanded))+"\n"),literal_result_fingerprint:fingerprint(JSON.stringify(canonicalAst(literal))+"\n")});
  }
  const parent=literalDeclaration(ctx.source249,"same_small_low110_four_six_eleven_base_seven_controlled_reentry");
  const current=literalDeclaration(source,names[1]);
  const pb=binders(parent.header),cb=binders(current.header);
  add("original17 header byte-exact after declaration name",parent.header.slice(parent.header.indexOf("\n"))===current.header.slice(current.header.indexOf("\n")));
  for(let i=0;i<pb.length;i++)add("original249 input retained "+pb[i].name,cb[i]?.name===pb[i].name&&eq(pb[i].type,cb[i].type));
  const mainAst=parseLean(current.result);
  add("whole249 result is first conjunction",mainAst.k==="op"&&mainAst.op==="∧"&&eq(mainAst.a,parseLean(parent.result)));
  add("whole249 expanded result retained",eq(expand(mainAst.a,defs),expand(parseLean(parent.result),defs)));
  add("original guarded full successor",eq(mainAst.b,parseLean("nextColumns (nextColumns (nextColumns U L) L) L i=4 → U (i+1)=6 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 → LowerFourFirstMatchedExitWithBaseTwoSixExclusion P U W L ((i+1)+1)")));
  const gb=binders(literalDeclaration(source,names[0]).header);
  for(let i=0;i<16;i++)add("generic original global type "+i,eq(gb[i].type,pb[i].type));
  add("generic endpoint is exact selected base6",eq(gb[16].type,parseLean("EighteenMatchedReturnEndpoint P U W L i 6")));
  add("generic full endpoint retained",eq(parseLean(literalDeclaration(source,names[0]).result),parseLean("EighteenMatchedReturnEndpoint P U W L i 6 ∧ SixReturnFifteenExcluded U L i")));
  function retainedPrefix(ast,n){if(n===0){if(ast.k!=="op"||ast.op!=="∧")throw Error("not prefix");return ast.a;}if(ast.k!=="∃")throw Error("not existential");return {...ast,body:retainedPrefix(ast.body,n-1)};}
  for(const pair of [
    ["BaseTwoExhaustiveFiniteReturnWithSixExclusion","BaseTwoExhaustiveFiniteReturnWithSevenReentry",2],
    ["LowerFourFirstMatchedExitWithBaseTwoSixExclusion","LowerFourFirstMatchedExitWithBaseTwoSevenReentry",1]
  ]){
    const a=defs[pair[0]],b=defs[pair[1]];
    add(pair[0]+" complete old existential prefix",eq(retainedPrefix(a.ast,pair[2]),b.ast));
    add(pair[0]+" expanded complete old existential prefix",eq(expand(retainedPrefix(a.ast,pair[2]),defs),expand(b.ast,defs)));
    add(pair[0]+" exact parameter list",JSON.stringify(a.params)===JSON.stringify(b.params));
  }
  const innerTail=defs.BaseTwoExhaustiveFiniteReturnWithSixExclusion.ast.body.body.b;
  const outerTail=defs.LowerFourFirstMatchedExitWithBaseTwoSixExclusion.ast.body.b;
  add("inner original Q18 and selected base6 guard",eq(innerTail,parseLean("nextColumns (nextColumns (nextColumns U L) L) L k=18 → base=6 → SixReturnFifteenExcluded U L finish")));
  add("outer original first-witness exact U12 bridge",eq(outerTail,parseLean("U (finish+1)=12 → BaseTwoExhaustiveFiniteReturnWithSixExclusion P U W L ((finish+1)+1)")));
  add("new support exact range and actual reflected bits",eq(defs.SixReturnFifteenExcluded.ast,parseLean("8≤nextColumns (nextColumns (nextColumns U L) L) L finish ∧ nextColumns (nextColumns (nextColumns U L) L) L finish≤14 ∧ nextColumns (nextColumns (nextColumns U L) L) L finish≠15 ∧ (carry U (L-(finish+1))=1 → carry (nextColumns U L) (L-(finish+1))=1 → carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1 → False)")));
  add("both new witness constructors retain exact selected binders",source.includes("refine ⟨finish,base,⟨parentBody,atSeven⟩,?_⟩")&&source.includes("refine ⟨finish,⟨parentBody,atBaseTwo⟩,?_⟩"));
  add("same actual later state taken from old guard",source.includes("hcU hcT hcR (atBaseTwo uTwelve)"));
  add("middle tag excluded only by original Q18",source.includes("middle_not_eighteen (Q i) middle.1 initialEighteen"));
  add("endpoint extracted from same original eighteen tag",source.includes("have current := eighteen.2.2.2\n      simpa only [baseSix] using current"));
  add("whole parent called exactly once",occurrences(source,"have previous := same_small_low110_four_six_eleven_base_seven_controlled_reentry")===1);
  add("no finite existence call added",!source.includes("same_lower_head_ten_finite_matched_return")&&!source.includes("same_lower_four_low010_has_finite_matched_exit"));
  add("sole project import249",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FourBaseSevenLowerSixReentry"]));
  add("literal sole current import",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FourBaseSixFifteenExclusion"]));
  add("new public declaration inventory",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names));
  add("two full literal declarations",JSON.stringify([...audit.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names.map(x=>"literal_"+x)));
  for(const [label,text,ns] of [["source",source,names],["audit",audit,names.map(x=>"literal_"+x)]]){
    add(label+" exact4 ordered query commands",JSON.stringify(text.match(/^#(?:check|print axioms) .+$/gm))===JSON.stringify(ns.flatMap(n=>["#check "+n,"#print axioms "+n])));
    for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])add(label+" option "+option,text.includes("set_option "+option));
    add(label+" no admitted proof escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(text));
    add(label+" explicit uncompiled status",text.includes("SOURCE_ONLY_UNCOMPILED"));
  }
  for(const name of Object.keys(defs))add("audit expands custom predicate "+name,!new RegExp("\\b"+name+"\\b").test(audit));
  for(const h of ctx.reused){
    const donor=h.source==="84b574e79d09d958bdc715fc0daf71cb069405b0"?ctx.source220:ctx.source249;
    add("exact helper donor and copy "+h.name,donor.includes(h.text.trimEnd())&&occurrences(source,h.text.trimEnd())===1);
  }
  add("six private reused helpers exactly",ctx.reused.length===6);
  add("high111 scalar used at SAME next actual row",source.includes("high111_at_most_sixteen (U j) (T j) (R j) a b c\n      uBound aBit bBit cBit highU highT highR nextT nextR"));
  add("no differing public220 inlet substituted",!source.includes("FifteenLow011Entry")&&!source.includes("same_matched_six_fifteen_current_ten_impossible"));
  add("accepted13 call exact SAME P U j",source.includes("same_head_ten_upper_reflected_zero P U W L j\n        hP hU hLW hGrowP hPU hP0 room upper"));
  add("accepted13 exact declared arity",binders(literalDeclaration(ctx.reflected,"same_head_ten_upper_reflected_zero").header).length===13);
  add("actual admitted reflected source tuple",ctx.reflectedAdmission.includes("00ca1b40ccd21f4dea21788051cce2846d9bb1dd"));
  add("phase call actual SAME base6",source.includes("same_matched_ancestor_phase_step P U W i 6 hP room\n      hGrowP hPU (by decide) matched"));
  add("retained endpoint room used internally",source.includes("inside_extended j W L hLW room"));
  add("actual next reflected cuts from folded rows",["change x=(U j+a)/10 at step","change y=(T j+b)/10 at step","change z=(R j+c)/10 at step"].every(x=>source.includes(x)));
  add("U and T low11 equations use exact rows",source.includes("row_ng U L j hU jL hcU")&&source.includes("row_ng T L j hT jL hcT"));
  add("no caller endpoint Q15 hypothesis",!gb.some(x=>eq(x.type,parseLean("nextColumns (nextColumns (nextColumns U L) L) L i=15"))));
  add("original and endpoint Q18 remain different",!literalDeclaration(source,names[0]).header.includes("=18"));
  const scalarNames=["six_endpoint_q_balance","six_normal_bound","six_lower_bound","six_upper_bound","below_sixteen_contradiction","six_nonfifteen_bounds"];
  for(const name of scalarNames){
    const d=literalDeclaration(source,name);
    const bs=binders(d.header.replace(/^(theorem \w+)\s*\(/,"$1\n    ("));
    const free=JSON.stringify(bs.map(x=>x.type));
    add("new isolated Nat scalar "+name,!/\b(?:Admissible|Matched|LowerMismatch|UpperMismatch|carry|nextColumns|Exists)\b/.test(d.header+d.result)&&free.includes('"Nat"'));
  }
  const genericStart=source.indexOf("theorem "+names[0]),genericEnd=source.indexOf("\nprivate theorem existing_exhaustive_six_attachment",genericStart);
  add("no contextual omega in generic endpoint proof",!/\bomega\b/.test(source.slice(genericStart,genericEnd)));
  const attachStart=source.indexOf("private theorem existing_exhaustive_six_attachment");
  add("no contextual omega in original witness composition",!/\bomega\b/.test(source.slice(attachStart)));
  const peer=JSON.parse(ctx.peer249),admission=JSON.parse(ctx.admission242);
  add("actual parent249 genuine peer source join",peer.source.git_blob_sha1===fingerprint(ctx.source249).git_blob_sha1);
  add("actual parent249 genuine peer full audit join",peer.full_literal_audit.git_blob_sha1===fingerprint(ctx.audit249).git_blob_sha1);
  add("parent249 genuine218 observations reused without run",peer.current_comparisons.total===218&&peer.current_comparisons.failed===0);
  add("late242 actual status",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
  add("late242 source join",JSON.stringify(admission.exact_source).includes(fingerprint(ctx.source242).git_blob_sha1));
  add("late242 full audit join",JSON.stringify(admission.exact_audit).includes(fingerprint(ctx.audit242).git_blob_sha1));
  for(const [key,pin] of Object.entries({
    source:"23e2795e6ee6999086adcc708db7fa6652bcec14",audit:"b763e83e98cb4e329590550e3fab6f0ef3422bac",
    source249:"e225cf4046df0ac5a4a0779147b4a1ae3f668b4e",audit249:"becc846e17469afda3270455e320b722b4bfffe2",
    source220:"84b574e79d09d958bdc715fc0daf71cb069405b0",phase:"fdceba699779055a93892e2d2d2a0c128eace654",
    reflected:"00ca1b40ccd21f4dea21788051cce2846d9bb1dd",reflectedAdmission:"4563518cf46a65120576a05a03315e7960a10ccb",
    source246:"3f47eaec2ef8caf970e951b6c40a0fc91b5b69bf",source247:"716d027673929351b1de6e45813204d058aa414a",
    source248:"482e12fb7ca59cc0ccda570905d92b19295a28a0",source244:"6c04cdedb7d3da0b90777f196c97627826108d24",
    source228:"1a17abdd414655d401c1c4517140ec49e3f2457f",source242:"c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6",
    audit242:"9863d0448f8d9a08f93f9981ccc2a5afb8ff3365",admission242:"aa8844dd7d8aab885697078bc2a7f87892b9eb10",
    peer249:"4722418eac7d56ffba4f624805e15456af850a09"
  }))add("whole exact body "+key,fingerprint(ctx[key]).git_blob_sha1===pin);
  return {schema:"p196-source250-current-author-data-result-v1",status:rows.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"AUTHOR_DATA_FINDING",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,interfaces:interfaceRows,used_definitions:[...used].sort(),source_only:true,native:0,provider:0,old_suite_runs:0};
}
