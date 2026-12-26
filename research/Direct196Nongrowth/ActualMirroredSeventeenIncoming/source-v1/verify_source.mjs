export function verify(files,pin,build) {
  const get=p=>typeof files[p]==="string"?files[p]:files[p].content,checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const spec=JSON.parse(get("BUILD_SPEC.json")),meta=JSON.parse(get("ENDPOINTS.json"));
  const r=JSON.parse(get("context/ReturnedNine.independent_review.json"));
  const prov=JSON.parse(get("PROVENANCE.json")),source=get(meta.source.path),audit=get("ImportedAudit.lean.txt");
  const out=build(Object.fromEntries(Object.entries(files).map(([k,v])=>[k,typeof v==="string"?v:v.content])));
  const args=r.public_arguments,proof=out.proof,physical=get("context/AcceptedE17.lean.txt");
  const ph=get("context/AcceptedE17.public.lean.txt"),pa=get("context/AcceptedE17.ImportedAudit.lean.txt");
  const eqpin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  function binders(s){let d=0,a=0,z=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(d===0)a=i+1;d++;}if(s[i]===")"){d--;if(d===0){const t=s.slice(a,i),j=t.indexOf(":");if(j>=0)z.push(...t.slice(0,j).trim().split(/\s+/));}}}return z;}
  function terms(s){let d=0,a=-1,z=[];for(let i=0;i<s.length;i++){if(!/\s/.test(s[i])&&a<0)a=i;if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(d===0&&/\s/.test(s[i])&&a>=0){z.push(s.slice(a,i));a=-1;}}if(a>=0)z.push(s.slice(a));return z;}
  function balanced(s){const z=[],p={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))z.push(c);else if(p[c]&&z.pop()!==p[c])return false;}return z.length===0;}
  ck("generator.source.exact",source===out.source);
  ck("generator.audit.exact",audit===out.audit);
  ck("source.metadata.pin",eqpin(pin(source),meta.source));
  ck("audit.metadata.pin",eqpin(pin(audit),meta.audit));
  ck("source.pre-reset.identity",pin(source).bytes===999152&&pin(source).sha256==="6c7feae9f6e65aef305f85efd8614ee87033c03ac61860cb741a8ae099ce0be9");
  ck("audit.pre-reset.identity",pin(audit).bytes===1822347&&pin(audit).sha256==="22bb293950a86f7c6c80f0596ae5de3024a15728beb75e83f7cdd9de6c58b6ec");
  for(const[k,path]of [["source","context/ReturnedNine.lean.txt"],["audit","context/ReturnedNine.ImportedAudit.lean.txt"]])ck("parent."+k+".exact",eqpin(pin(get(path)),prov.parent[k]));
  ck("parent.review.exact",pin(get("context/ReturnedNine.independent_review.json")).git_blob==="cb225bb1afd162eaf1a1c5244fb9cc1eedc51145");
  ck("physical.source.exact",eqpin(pin(physical),prov.accepted_physical.source));
  ck("physical.audit.exact",eqpin(pin(pa),prov.accepted_physical.audit));
  ck("physical.header.literal",physical.includes(ph.trimEnd()+" := by"));
  ck("public13.arguments.literal",binders(args).length===13&&JSON.stringify(binders(args))===JSON.stringify(spec.argument_names)&&source.includes("\n"+args+" :\n"));
  ck("audit13.arguments.literal",audit.includes("example\n"+args+" :\n"));
  ck("whole.parent.first.conjunct",out.goal.startsWith("    ("+out.parent_goal+") ∧ ("));
  ck("whole.parent.audit.first.conjunct",out.expanded_goal.startsWith("    ("+out.parent_expanded_goal+") ∧ ("));
  ck("latest.same-witness.parent.retained",out.goal.includes("("+r.full_new_consequence+") ∧ ("+out.consequence+")"));
  ck("new.consequence.only.terminal.changed",out.consequence===r.full_new_consequence.replace(r.full_new_profile,spec.new_terminal_profile));
  ck("same.selected.certificate.literal",out.consequence.includes(r.same_selected_certificate));
  ck("source.goal.delimiters",balanced(out.goal));
  ck("audit.goal.delimiters",balanced(out.expanded_goal));
  ck("proof.delimiters",balanced(proof));
  ck("one.public.endpoint",source.split("\ntheorem ").length-1===1&&meta.endpoints.length===1&&meta.endpoints[0]===spec.endpoint);
  ck("one.expanded.audit",audit.split("\nexample\n").length-1===1&&meta.type_examples.length===1);
  ck("exact.imports",JSON.stringify(source.split("\n").filter(s=>s.startsWith("import ")))===JSON.stringify(["import "+spec.parent_module,"import "+spec.physical_module]));
  ck("no.unproved.or.native.code",!/(^|\n)\s*(axiom|opaque|unsafe)\b|\b(sorry|admit|native_decide)\b|#eval/.test(source));
  ck("no.public.omega",!proof.includes("omega"));
  ck("native.audit.renderer",meta.audit_header+meta.type_examples.join("\n")+"\n#print axioms "+spec.endpoint+"\n"===audit);
  ck("canonical.audit.renderer",meta.audit_header+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n#print axioms "+spec.endpoint+"\n"===audit);
  ck("qualified.audit.predicate",audit.includes("simpa only ["+spec.row_predicate_full+"]"));
  for(const[n,v]of Object.entries(out.copied_helpers)){ck("copy."+n,get("context/ReturnedNine.lean.txt").includes(v)&&get("copied/"+n+".lean.txt")===v&&source.includes(v));}

  const pGoalStart=ph.lastIndexOf(" :\n"),pArgs=ph.slice(ph.indexOf("\n")+1,pGoalStart),pGoal=ph.slice(pGoalStart+3).trimEnd();
  const aPrefix="example\n"+pArgs+" :\n",pExpanded=pa.slice(pa.indexOf(aPrefix)+aPrefix.length,pa.lastIndexOf(" := by\n"));
  const subst=s=>s.replace(/\b(a|e|m)\b/g,n=>({a:"(columnSum a A)",e:"(columnSum e E)",m:"(cNext+6)"})[n]);
  ck("physical33.binders",binders(pArgs).length===33);
  ck("physical.full.conclusion.specialization",spec.new_terminal_profile.includes(subst(pGoal).replace(/\bMirroredSeventeenRows\b/g,spec.row_predicate)));
  ck("physical.full.expanded.specialization",spec.new_terminal_expanded_profile.includes(subst(pExpanded)));
  const rd=physical.indexOf("def MirroredSeventeenRows"),re=physical.indexOf("\nprivate ",rd),decl=physical.slice(rd,re),rb=decl.slice(decl.indexOf(" : Prop :=\n")+11).trim();
  const rn=["x","t","r","q","eta","theta","phi","ul","tl","rl"],rr=rb.split(/\s+∨\s+/);
  const matrix=[[9,9,9,9,1,0,1,0,1,0],[12,4,9,9,0,0,1,1,0,0],[13,6,14,9,0,1,1,1,0,1],[13,7,15,10,1,0,0,1,0,1],[13,7,15,11,1,0,1,1,0,1],[14,8,17,14,0,0,0,1,0,1],[14,9,9,9,1,0,1,1,1,0]];
  ck("accepted.rows.count",rr.length===7);
  for(let i=0;i<7;i++){const row=rn.map(n=>Number(rr[i]?.match(new RegExp("\\b"+n+"=(\\d+)"))?.[1]));ck("accepted.row."+i,JSON.stringify(row)===JSON.stringify(matrix[i]),{fields:rn,values:row});}
  const av=["u (cNext+7)","T (cNext+7)","R (cNext+7)","Q (cNext+7)","carry u (L-((cNext+7)+1))","carry T (L-((cNext+7)+1))","carry R (L-((cNext+7)+1))","carry u ((cNext+7)+1)","carry T ((cNext+7)+1)","carry R ((cNext+7)+1)"];
  const rm=Object.fromEntries(rn.map((n,i)=>[n,"("+av[i]+")"])),exp="("+rb.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,n=>rm[n])+")",clean=s=>s.replace(/\s/g,"");
  ck("all7.rows.actual.output",clean(spec.new_terminal_profile).includes(clean(spec.row_predicate+" "+av.map(x=>"("+x+")").join(" "))));
  ck("all7.rows.explicit.audit",clean(spec.new_terminal_expanded_profile).includes(clean(exp)));
  const callName=spec.physical_module.split(".").pop()+"."+spec.physical_endpoint.split(".").pop(),cs=proof.indexOf(callName),ce=proof.indexOf("\n        have hRows",cs),call=terms(proof.slice(cs,ce));
  const expected=["(columnSum a A)","(columnSum e E)","u","A","E","L","(cNext+6)","haAdm","heAdm","huAdm","hEA","hLE","hag","heg","hae","heu","hcU","hcT","hcR","hExtraRoom.1","hESeventeen","hEPreviousBack","hELow","hAPrevious","hAPreviousBack","hABack","hALow","hUL","hUB","hTL","hTB","hRL","hRB"];
  ck("one.physical33.call",call.length===34&&call[0]===callName&&proof.split(callName).length-1===1);
  for(let i=0;i<33;i++)ck("physical.argument."+i+"."+binders(pArgs)[i],call[i+1]===expected[i]);
  ck("whole.provider.result.returned",proof.includes("hSelected.1,hPhysical,hRows"));
  ck("conditional.rows.discharged",proof.includes("hPhysical.2.2.2.2.2.2.2.2 hSelected.1"));
  ck("no.row.filter",!proof.includes("rcases hRows"));
  ck("original.low2.supplier",proof.includes("initial_successor_low_two u L huAdm hL hcU")&&proof.includes("hFirstPrefix.1 hSecondPrefix.1"));
  ck("actual.room.supplier",proof.includes("returned_twelve_room T A E L (cNext+6)\n          hEA hLE hCurrentRoom hTLowTwo hTB"));
  ck("selected.next.bound",proof.includes("have hNextLe : cNext+7≤selected := Nat.succ_le_of_lt hCurrentBefore"));
  ck("same.selected.prefix",proof.includes("hSeedLe hNextLe hExitAt hSelectedPrefix"));
  ck("both.selected.positions",proof.includes("hSelected.2.1,hSelected.2.2"));
  ck("actual.clock.aliases",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(x=>proof.includes(x)));
  ck("same.actual.canonical.rows",["(orbit 196 (t-2)) a A ha","(orbit 196 (t-1)) e E he","(orbit 196 t) d L hd"].every(x=>proof.includes(x)));
  ck("guard.only.in.conclusion",spec.new_terminal_profile.startsWith("(u (cNext+5)=9 →\n      (columnSum e E) (cNext+6)=17 →")&&!binders(args).includes("hESeventeen"));
  ck("all.E8.history.retained",out.goal.includes(r.full_new_profile)&&r.full_new_profile.includes("(columnSum e E) k=8"));
  ck("all.equality.exits.retained",proof.includes("· exact Or.inl hAtQ")&&proof.includes("· exact Or.inl hAt"));
  ck("old.P.data.retained",proof.includes("Or.inr ⟨hPBefore,hPData,?_⟩"));

  let inv=proof.slice(0,proof.indexOf("    rcases hPBranch with hAt |"));
  for(const[a,b]of [...spec.proof_transformations].reverse())inv=inv.replace(b,a);
  ck("parent.proof.prefix.inverse",inv===r.full_new_proof.slice(0,r.full_new_proof.indexOf("    rcases hPBranch with hAt |")));
  ck("old.newest.field.obtained",proof.includes("hIncomingModes,hSevenFive,hTwelveExit,hReturnedNine⟩"));
  ck("old.newest.field.retained",proof.includes("hIncomingModes,hSevenFive,hTwelveExit,hReturnedNine,?_⟩"));
  ck("same.original.guards.applied",proof.includes("hReturnedNine hFive hQFour hQNine selected"));
  const indices=[["j","(i+1)+1",2],["m","j+1",3],["k","m+1",4],["p","k+1",5],["q","p+1",6],["v","q+1",7],["s","v+1",8],["w","s+1",9],["z","w+1",10],["y","z+1",11],["b","y+1",12],["c","b+1",13],["cNext","c+1",14]];
  for(const[n,v,offset]of indices)ck("index."+n,proof.includes("let "+n+" := "+v),{offset_from_i:offset});
  ck("seed.to.next.index",proof.includes("change i+4≤i+21"));
  ck("source.only.consumer",meta.status==="SOURCE_ONLY_UNCOMPILED");
  ck("source.only.parent",prov.parent.status==="INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING");
  ck("genuine.physical.original.authority",prov.accepted_physical.acceptance_blob==="f93b69f1ed46931473590e7d7ee4aa929a54ff2d"&&prov.accepted_physical.original_run===51951524217&&prov.accepted_physical.accepted_number===174);
  ck("bounded.parent.recovery.disclosed",prov.parent.recovery.full_packet_reconstructed===false&&prov.parent.recovery.complete_source_and_audit_verified===true);
  ck("no.native.or.provider.or.ref",prov.execution.native_processes===0&&prov.execution.original_provider_reads===0&&prov.execution.ref_mutations===0);
  const findings=[
    "All thirteen original actual-orbit parameters and every original carry and palindrome premise remain literal.",
    "The entire returned-nine parent is the first conjunct; every E8 alternative and equality exit remains.",
    "The strengthened second conclusion retains the same x, r, n and selected certificate instead of choosing another exit.",
    "The previous first-U9 guard is unchanged; the E17 equality is a conclusion-side condition only.",
    "The current input column is cNext+6=i+20; the new physical output is cNext+7=i+21.",
    "The old all-nine point supplies the exact actual low010/back101 input ports.",
    "The E17 branch supplies A9 with both reflected A carries one and the next A low carry zero.",
    "The original [1,7,...] prefix supplies T-low2=1 through a literal existing helper.",
    "The zero reflected T carry and L=A+2 derive next-column A/E room internally.",
    "The old strict selected bound gives next<=selected; the same prefix and terminal certificate give Q in 9/10/11/14.",
    "The accepted original E17 theorem is called once with all 33 original arguments on the same A/E/U rows.",
    "Its entire conclusion is returned, including E<=8, U=E+8, A=E+10 and all outgoing A/E carries.",
    "All seven U/T/R/Q rows and their six actual outgoing carry coordinates are retained without filtering.",
    "A next Q9 value is strictly before the same selected exit.",
    "A next Q10, Q11 or Q14 value equals the selected exit; no extra half-width claim is made.",
    "Five existing helper bodies are copied literally, while the three new helpers only handle index and selected-value logic.",
    "The full audit preserves the parent expanded type and expands the new imported row predicate.",
    "The executable and canonical metadata renderers agree byte for byte on the full1 audit.",
    "After runtime replacement, exact immutable inputs regenerated the previously recorded source, audit, metadata, proof and helper hashes.",
    "This is static author verification only. The actual parent and consumer remain native-pending despite physical E17 acceptance #174."
  ];
  return {schema:"p196-author-source-api-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",
    module:spec.module,endpoint:spec.endpoint,checks,check_count:checks.length,findings,finding_count:findings.length,
    source:meta.source,audit:meta.audit,public_arguments:spec.argument_names,
    physical_call_arguments:expected,accepted_row_transcription:matrix,full_endpoints:1,
    executed:"pure JavaScript exact-source/API/reproduction checks",
    runtime_history:"The earlier unfinished checker was lost at runtime replacement. This fresh complete checker is the executed basis.",
    native:false,assignment_search:false,original_provider_acquisition:false};
}
