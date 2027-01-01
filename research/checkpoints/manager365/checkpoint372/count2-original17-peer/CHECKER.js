function run(input,files,helperText){
  const {H,P}=Function(helperText)(),checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ok=(name,value,detail)=>{const x={name,pass:value===true};if(detail!==undefined)x.detail=detail;checks.push(x);};
  const body=role=>{const id=input.roles[role];if(!id||typeof files[id.git_blob]!=="string")throw Error("missing required "+role);return files[id.git_blob];};
  const json=role=>JSON.parse(body(role));
  ok("helper identity",same(H.ident(helperText),input.helper));
  for(const [role,id] of Object.entries(input.roles)){
    ok("required body "+role,typeof files[id.git_blob]==="string");
    const got=H.ident(files[id.git_blob]);
    for(const k of ["bytes","sha256","git_blob"])ok("identity "+role+" "+k,got[k]===id[k]);
  }
  const source=body("SOURCE"),api=json("API"),pa=json("PARENT_API"),ga=json("GENERIC_API"),gen=json("GENERATOR"),iv=json("INVERSE");
  const contracts=json("REVIEW_CONTRACTS"),math=json("REVIEW_MATH"),hist=json("REVIEW_HISTORY");
  const own=api.declarations,oldEnd=pa.declarations.at(-1),end=own.at(-1),data=own[1],point=own[0];
  const scan=P.scanLean(source);
  const names=[...scan.matchAll(/^(?:(?:private|protected)\s+)?(?:def|theorem|lemma|abbrev|structure|inductive)\s+([^\s(]+)/gm)].map(x=>x[1]);
  ok("three exact declaration names",same(names,own.map(x=>x.name)));
  ok("no admission escape",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(scan));
  for(const d of own){
    const got=P.apiDecl(source,d.name,input.roles.SOURCE.git_blob);
    for(const k of Object.keys(d))ok("own full record "+d.name+" "+k,same(got[k],d[k]));
    ok("own source offset "+d.name,source.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
    ok("full own contract "+d.name,same(contracts.fresh.find(x=>x.qualified===d.qualified),d));
  }
  ok("own arities12 12 17",same(own.map(d=>d.arity),[12,12,17]));
  ok("original17 exact binders",end.binders===oldEnd.binders);
  ok("whole original17 type first",end.type==="("+oldEnd.type+") ∧\n    "+data.name+" L W P a r u v q h p g b");
  ok("point whole parent first",point.body.startsWith(pa.declarations[0].name+" L W P a r u v q h p g s ∧\n"));
  ok("point exact guards",point.body.includes("(q (s - 8) = 1 → q (s - 9) = 12 →"));
  ok("point complete generic result",point.body.includes("EarlierSeventeenOneTwelveOneEightExcludedAt L W P a r u v q h p g (s - 6)"));
  let adapted=pa.declarations[2].declaration;
  for(const[from,to]of iv.parent_data_replacements)adapted=adapted.split(from).join(to);
  ok("two ordered data substitutions",iv.parent_data_replacements.length===2&&adapted===data.declaration);
  for(const[from,to]of [...iv.parent_data_replacements].reverse())adapted=adapted.split(to).join(from);
  ok("data reverse literal parent",adapted===pa.declarations[2].declaration);
  const rebuilt=iv.source_parts.map(part=>{
    if(part.kind==="literal")return part.text;
    const d=pa.declarations.find(x=>x.name===part.name);if(!d)throw Error("inverse parent missing");
    if(part.kind==="parent_field")return d[part.field];
    if(part.kind!=="parent_declaration_replace")throw Error("unknown inverse part");
    let s=d.declaration;for(const[from,to]of part.replacements)s=s.split(from).join(to);return s;
  }).join("");
  ok("seven part source reconstruction",iv.source_parts.length===7&&rebuilt===source);
  ok("inverse source identity",same(iv.source,input.roles.SOURCE));
  ok("inverse parent identity",same(iv.parent_source,input.roles.PARENT));
  for(const d of pa.declarations){
    ok("parent declaration exact "+d.name,P.apiDecl(body("PARENT"),d.name,input.roles.PARENT.git_blob).declaration===d.declaration);
    ok("parent full contract "+d.name,same(contracts.parent_direct.find(x=>x.qualified===d.qualified),d));
  }
  ok("344 inherited refs literal",same(api.inherited_contract_refs.slice(0,344),pa.inherited_contract_refs));
  for(let j=0;j<344;j++)ok("closed parent ref "+j,same(api.inherited_contract_refs[j],pa.inherited_contract_refs[j]));
  const refs=new Map(api.inherited_contract_refs.map(r=>[r.qualified,r]));
  for(const [kind,ds]of [["parent",pa.declarations],["generic",ga.declarations],["shared",ga.used_contracts]]){
    for(const d of ds){const r=refs.get(d.qualified);ok(kind+" owner "+d.qualified,!!r&&r.owner===d.owner);ok(kind+" complete record identity "+d.qualified,!!r&&same(r.record_identity,H.ident(JSON.stringify(d))));}
  }
  ok("59 shared inherited",ga.used_contracts.length===59&&ga.used_contracts.every(d=>pa.inherited_contract_refs.some(r=>r.qualified===d.qualified&&r.owner===d.owner&&same(r.record_identity,H.ident(JSON.stringify(d))))));
  ok("counts3 356 359 78",api.counts.own===3&&api.counts.inherited===356&&api.counts.total===359&&new Set([...own,...api.inherited_contract_refs].map(x=>x.owner)).size===78);
  ok("selected generic contracts literal",same(contracts.selected_generic,ga.declarations));
  ok("review inherited inventory literal",same(contracts.inherited_refs,api.inherited_contract_refs));
  for(const d of contracts.projection_contracts){
    const ref=refs.get(d.qualified);
    ok("projection contract identity "+d.name,!!ref&&same(H.ident(JSON.stringify(d)),ref.record_identity));
    if(typeof files[d.owner]==="string"){
      const got=P.apiDecl(files[d.owner],d.name,d.owner);
      for(const k of ["header","type","body","declaration","offset"])ok("projection defining source "+d.name+" "+k,same(got[k],d[k]));
    }else ok("closed ff325 record reused",d.owner==="ff325335fc29ab0b33dd9df0243105ff175a6a5c");
  }
  const rec=n=>contracts.projection_contracts.find(d=>d.name===n);
  ok("projection backward lower",rec("KappaZeroCountTwoBackwardPhaseAt").body.includes("EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (s - 6)")&&rec("EarlierQOneBackwardBoundaryAt").body.startsWith("7 ≤ w ∧"));
  ok("incoming exact last window",rec("HighEighteenAncestralCutAt").body.includes("ActualAGrowingWindow L W a r (s - 1) ∧\n  ActualAGrowingWindow L W a r s ∧"));
  ok("window actual upper room",rec("ActualAGrowingWindow").body.startsWith("0 < s ∧ s + 1 < L ∧"));
  ok("same system first carry datum",rec("EightSeventeenCarryData").body.startsWith("EightEntrySystem L W P a r u v q h p g ∧"));
  const anchors=[
    "have retained := "+oldEnd.name,
    "refine ⟨retained, ?_⟩",
    "supplied.2 count positive bounded walk eighteen",
    "refine ⟨sameExit, incoming, ?_⟩",
    "intro regularNine uOutZero vOutOne nextVFourteen kappaZero",
    "refine ⟨known.1, known.2.1, ?_⟩",
    "have exactEntry := known.2.2 countTwo",
    "refine ⟨exactEntry.2, ?_⟩",
    "have bands := exactEntry.2.2 earlierOne qTwelve",
    "have base := exactEntry.2.1.1.1.1",
    "have lower : 7 ≤ i + 2 * count - 6 := base.2.2.1.1",
    "old.1.1.1 lower bands",
    "have lastA := incoming.1.1.2.2.1",
    "have room : i + 2 * count + 1 < L := lastA.2.1",
    "have sBefore : i + 2 * count - 14 < k := by omega",
    "have sIndex : 3 + (i + 2 * count - 14) = i + 2 * count - 11 := by omega",
    "have wSIndex : i + 2 * count - 6 - 5 = i + 2 * count - 11 := by omega",
    "have atS := before (i + 2 * count - 14) sBefore",
    "rw [sIndex] at atS",
    "old.1.1.1 lowerNine (by omega) bands",
    "(by simpa only [wSIndex] using atS)"
  ];
  for(const x of anchors)ok("source join "+x,end.body.includes(x));
  ok("one parent call",end.body.split(oldEnd.name).length-1===1);
  ok("one original before call",(end.body.match(/\bbefore\s*\(/g)||[]).length===1);
  ok("no generic20 call",!end.body.includes(ga.declarations.at(-1).name));
  ok("intrinsic lower before original before",end.body.indexOf("have lowerNine")<end.body.indexOf("have atS := before"));
  ok("room before local17",end.body.indexOf("have room")<end.body.indexOf("exact actual_earlier_seventeen_one_twelve_one_eight_excluded"));
  ok("exact source print list",same([...scan.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),own.map(x=>x.qualified)));
  ok("namespace opener and end",source.includes("namespace "+own[0].namespace+"\n")&&source.trimEnd().endsWith("end "+own[0].namespace));
  for(const imp of api.direct_imports){
    ok("direct module import "+imp.module,scan.includes("import "+imp.module+"\n"));
    ok("direct namespace opener "+imp.namespace,scan.includes("open "+imp.namespace+"\n"));
  }
  const opens=new Set([...scan.matchAll(/^open\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)));
  for(const ref of api.inherited_contract_refs){
    const k=ref.qualified.lastIndexOf("."),name=ref.qualified.slice(k+1),ns=ref.qualified.slice(0,k);
    const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
    if(new RegExp("(?<![.A-Za-z0-9_])"+escaped+"(?![A-Za-z0-9_])").test(scan))ok("direct unqualified owner visible "+ref.qualified,opens.has(ns)||ns===own[0].namespace);
  }
  for(const [role,text]of [["SOURCE",source],["PUBLIC",body("PUBLIC")],["FULL",body("FULL")]]){
    ok("autoImplicit false "+role,text.includes("set_option autoImplicit false"));
    ok("Elab.async false "+role,text.includes("set_option Elab.async false"));
    const lines=P.scanLean(text).split("\n");let begun=false,late=0;
    for(const line of lines){if(/^\s*import\b/.test(line)){if(begun)late++;}else if(line.trim()&&!/^\s*prelude\b/.test(line))begun=true;}
    ok("no late imports "+role,late===0);
  }
  ok("public full own namespace",gen.public_prefix.includes("open "+own[0].namespace+"\n")&&gen.full_suffix.indexOf("open "+own[0].namespace+"\n")<gen.full_suffix.indexOf("example"));
  ok("public exact regeneration",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix===body("PUBLIC"));
  ok("full exact regeneration",gen.full_prefix+body("PARENT_FULL")+gen.full_suffix===body("FULL"));
  const pubBlocks=P.assertionBlocks(body("PUBLIC")),fullBlocks=P.assertionBlocks(body("FULL")),parentBlocks=P.assertionBlocks(body("PARENT_FULL"));
  ok("parent assertions literal and ordered",same(fullBlocks.slice(0,parentBlocks.length),parentBlocks));
  for(const d of own)ok("full own assertion "+d.name,pubBlocks.includes(P.publicExample(d))&&fullBlocks.includes(P.publicExample(d)));
  for(const d of ga.declarations.slice(3))ok("full selected generic assertion "+d.name,fullBlocks.includes(P.publicExample(d)));
  ok("exact appended8 assertions",same(fullBlocks.slice(parentBlocks.length),[...ga.declarations.slice(3),...own].map(P.publicExample)));
  const countAudit=function countAudit(body){
 const blocks=P.assertionBlocks(body);let argumentsCount=0,terminal=0,recursive=0,constructor=0;
 for(const b of blocks){
  const t=P.scanLean(b);argumentsCount+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
  if(at<0)throw Error("assertion proof boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 const scan=P.scanLean(body),lines=scan.split("\n");let started=false,leading=0,late=0;
 for(const l of lines){if(/^\s*import\b/.test(l)){if(started)late++;else leading++;}else if(l.trim()&&!/^\s*prelude\b/.test(l))started=true;}
 return{assertions:blocks.length,arguments:argumentsCount,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor,leading_imports:leading,late_imports:late,axiom_queries:(scan.match(/^#print axioms /gm)||[]).length};
};
  const pc=countAudit(body("PUBLIC")),fc=countAudit(body("FULL"));
  ok("public3 41 2",pc.assertions===3&&pc.arguments===41&&pc.complete_bodies===2);
  ok("full696 7986 399",fc.assertions===696&&fc.arguments===7986&&fc.complete_bodies===399);
  ok("complete body conventions",fc.terminal===393&&fc.recursive===5&&fc.constructor===1);
  ok("115 leading imports and1092 axiom queries",fc.leading_imports===115&&fc.late_imports===0&&fc.axiom_queries===1092);
  const supply=json("SUPPLY");
  ok("exact original input supply",supply.bindings.old_endpoint_inputs===end.binders);
  ok("zero new caller inputs",supply.new_endpoint_inputs===0&&supply.new_before_binders===0);
  ok("exact single original history supplier",supply.existing_before_calls===1&&supply.generic20_calls===0);
  for(const d of supply.selected_contracts)ok("complete supplied contract "+d.name,[...pa.declarations,...ga.declarations].some(x=>same(x,d)));
  ok("22 independent topics",math.topics.length===22&&math.candidate_findings.length===0);
  ok("observer events preserved source unchanged",hist.candidate_changes===0&&hist.candidate_findings.length===0);
  const ac=json("AUTHOR_COMPLETE"),ar=json("AUTHOR_RECEIPT"),ad=json("AUTHOR_DECISION"),ap=json("AUTHOR_REPORT");
  ok("13 author members",ac.members.length===13&&ar.members.length===13);
  ok("author complete receipt",same(ar.complete,input.roles.AUTHOR_COMPLETE));
  ok("author selected source",same(ac.source,input.roles.SOURCE)&&same(ad.source,input.roles.SOURCE));
  for(let j=0;j<ac.members.length;j++){const m=ac.members[j];ok("author embedded "+m.path,same(H.ident(m.body),m.identity));ok("author whole published "+m.path,files[m.identity.git_blob]===m.body);ok("author receipt member "+m.path,same(ar.members[j],{path:m.path,identity:m.identity}));}
  const replay=Function("helperSource","inputText","files",body("AUTHOR_CHECKER"))(body("AUTHOR_HELPER"),body("AUTHOR_INPUTS"),files);
  ok("author151 byte-exact reproduction",replay===body("AUTHOR_REPORT")&&ap.passed===151&&ap.total===151&&ap.failed.length===0);
  ok("author pending label retained",ar.peer_status==="PENDING_AT_AUTHOR_SEAL");
  const gp=json("GENERIC_PEER_DECISION"),pp=json("PARENT_PEER_DECISION");
  ok("closed selected generic peer",gp.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED"&&same(gp.selected.source,input.roles.GENERIC)&&same(gp.selected.api,input.roles.GENERIC_API));
  ok("parent mathematical peer retained",pp.decision==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  ok("corrected dependency resolution additive",gp.resolution.includes("unchanged-source ff325 和8aec")&&api.parents.original17.api.git_blob===input.roles.PARENT_API.git_blob);
  for(const [role,obj]of [["api",api],["math",math],["author_decision",ad],["author_report",ap],["supply",supply]]){
    for(const key of ["native","lean","host","provider","ref","enumeration"])ok("required numeric zero "+role+" "+key,Object.prototype.hasOwnProperty.call(obj.execution,key)&&obj.execution[key]===0);
  }
  const failed=checks.filter(c=>!c.pass);
  return{schema:"p196-faea89-independent-report-v1",status:failed.length?"FINDINGS_OPEN_SOURCE_ONLY":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",source:input.roles.SOURCE,passed:checks.length-failed.length,total:checks.length,failed,checks,mathematical_topics:22,fresh_contracts:3,inherited_contracts:356,total_contracts:359,projection_contracts:11,public:pc,full:fc,author_reproduction:{passed:151,total:151,byte_exact:replay===body("AUTHOR_REPORT")},scope:"Independent immutable source/API/supply/custody review. Closed generic mathematics reused; no Lean elaboration.",execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
