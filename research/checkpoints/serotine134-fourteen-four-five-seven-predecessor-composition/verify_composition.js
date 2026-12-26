function verifySevenComposition(input,H,P) {
const checks=[],mapping=[];
const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
const norm=s=>s.replace(/\s+/g,"");
const fields=type=>{
 const at=type.indexOf("Canonical (orbit 196 (k-1))");
 if(at<0)throw Error("Missing canonical history");
 const tail=type.slice(at),out=[];let depth=0,from=0;
 for(let i=0;i<tail.length;i++){
  const c=tail[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;
  if(depth<0)throw Error("Unbalanced history");
  if(c==="∧"&&depth===0){out.push(tail.slice(from,i).trim());from=i+1;}
 }
 if(depth!==0)throw Error("Unbalanced history end");
 out.push(tail.slice(from).trim());return out;
};
const alpha=(s,map)=>s.replace(new RegExp("\\b("+Object.keys(map).join("|")+")\\b","g"),x=>map[x]);
const {identity,source,audit}=input,ds=P.declarations(source),as=P.auditExamples(audit);
const main=ds.find(x=>x.name===identity.endpoint);
check("one public theorem and no private copied proof",ds.length===1&&!!main&&!main.private&&main.kind==="theorem");
if(!main)throw Error("Missing public theorem");
check("exact two direct provider imports",JSON.stringify(Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify(identity.imports));
check("audit imports the proposed module only",JSON.stringify(Array.from(audit.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify([identity.module]));
check("exact namespace",source.includes("\nnamespace "+identity.module+"\n")&&source.endsWith("end "+identity.module+"\n"));
check("one literal imported audit example",as.length===1);
check("raw public type equals audit",as.length===1&&main.raw_type===as[0].raw_type);
check("stored raw API equals actual source",main.raw_type===input.raw_type);
check("thirteen explicit caller arguments",P.explicitArguments(main.raw_type).length===13);
check("exact caller order",JSON.stringify(P.explicitArguments(main.raw_type))===JSON.stringify(identity.argument_order));
for(const s of ["(hk : 7 ≤ k)","(hW : 5 ≤ W)","(hab : a ≤ 1) (hbb : b ≤ 1)","a = 1 ∧ b ≤ 1 ∧ 8 ≤ W ∧","∃ p1 p2 p3 p4 p5 p6 p7 : Nat → Nat, ∃ hFirst hLast : Nat,","hFirst ≤ 1 ∧ hLast ≤ 1 ∧"])check("public premise/result "+s,main.raw_type.includes(s));
const options=["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"];
check("strict compatible source options",JSON.stringify(Array.from(source.matchAll(/^set_option (.+)$/gm),m=>m[1]))===JSON.stringify(options));
check("same audit options",JSON.stringify(Array.from(audit.matchAll(/^set_option (.+)$/gm),m=>m[1]))===JSON.stringify(options));
check("no unproved or unsafe constructs",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(source));
check("no new scalar proof or predecessor reconstruction",!/\b(NgCell|GrowingHead|actual_predecessor|next_column_transition|rcases|interval_cases|fin_cases)\b/.test(main.body));
check("no subst or simp_all",!/\b(subst|simp_all)\b/.test(main.body));
const fqn=identity.module+"."+identity.endpoint;
check("source axioms command exact and inside namespace",Array.from(source.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join("\n")===fqn&&source.indexOf("#print axioms "+fqn)<source.indexOf("\nend "+identity.module));
check("audit axioms command exact",Array.from(audit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join("\n")===fqn);
check("audit direct application keeps caller order",as.length===1&&norm(as[0].body)===norm("exact "+fqn+" "+identity.argument_order.join(" ")));

const pt=[];
for(let i=0;i<input.providers.length;i++){
 const p=input.providers[i],pd=P.declarations(p.source.content).find(x=>x.name===p.endpoint.split(".").pop()),r=JSON.parse(p.review.content);
 for(const role of ["source","audit","review"])check("provider"+(i+1)+" "+role+" exact byte/digest pins",JSON.stringify(H(p[role].content))===JSON.stringify(p[role].pin));
 check("provider"+(i+1)+" exact paired origins",p.source.commit===p.expected_pair&&p.audit.commit===p.expected_pair);
 check("provider"+(i+1)+" genuine review binding",r.reviewed_commit===p.expected_pair&&r.checks_failed===0&&r.blockers.length===0);
 check("provider"+(i+1)+" full API matches actual source and review",!!pd&&pd.raw_type.trim()===r.full_public_types[p.endpoint]&&p.full_type===r.full_public_types[p.endpoint]);
 check("provider"+(i+1)+" called exactly once",main.body.split(p.endpoint.replace("P196.Actual196NongrowthAdjacency.","")).length-1===1);
 if(!pd)throw Error("Missing provider");pt.push(pd.raw_type.trim());
}
check("exactly two public providers",input.providers.length===2);
const a=fields(pt[0]),b=fields(pt[1]),actual=fields(main.raw_type);
check("first provider returns16 fields",a.length===16);
check("second provider returns40 fields",b.length===40);
check("composition returns56 fields",actual.length===56);
check("stored56-field inventory matches source",JSON.stringify(actual.map(norm))===JSON.stringify(input.fields.map(norm)));
const m1={r:"p1",s:"p2",h:"hFirst"},m2={k:"(k-2)",W:"(W-1)",u:"(2+5*b)",d:"p2",r:"p3",s:"p4",t:"p5",v:"p6",z:"p7",h:"hLast"};
for(let i=0;i<56;i++){
 const provider=i<16?1:2,j=i<16?i:i-16,before=i<16?a[j]:b[j],map=i<16?m1:m2;
 let after=norm(alpha(before,map));const rewrites=[];
 if(i>=16){
  for(let n=1;n<=5;n++){const from="((k-2)-"+n+")",to="(k-"+(n+2)+")";if(after.includes(from)){after=after.split(from).join(to);rewrites.push({from,to});}}
  if(j>=32){const from="((W-1)-1)",to="(W-2)";if(after.includes(from)){after=after.split(from).join(to);rewrites.push({from,to});}}
 }
 const pass=after===norm(actual[i]);
 check("field"+(i+1)+" exact provider mapping",pass,{row:Math.floor(i/8)+1,field:i%8+1});
 mapping.push({index:i+1,row:Math.floor(i/8)+1,field:i%8+1,provider,provider_index:j+1,provider_field:before,alpha_map:map,normalizations:rewrites,expected_normalized:after,current_field:actual[i],exact_after_mapping:pass});
}
check("second provider receives SAME actual p2/canonical witness",norm(main.body).includes(norm("(k-2) (W-1) (2+5*b) p2 (by omega) hc2 hInnerW (by omega) hp20 hp21 hp22")));
check("first provider exact caller frame",norm(main.body).includes(norm("k W a b d (by omega) hcanon hW hab hbb h0 h1 h2")));
for(const s of ["(List.cons.inj hprefix2).1","(List.cons.inj (List.cons.inj hprefix2).2).1","(List.cons.inj (List.cons.inj (List.cons.inj hprefix2).2).2).1"])check("SAME prefix projection "+s,main.body.includes(s));
check("derived W6 supplies inner width guard explicitly",norm(main.body).includes(norm("have hInnerW : 4 ≤ W-1 := Nat.le_trans (by decide : 4 ≤ 5) (Nat.sub_le_sub_right hW6 1)")));
check("standard Nat monotonicity signature authenticated",input.core_nat_basic.content.includes("protected theorem sub_le_sub_right {n m : Nat} (h : n ≤ m) :")&&input.core_nat_basic.content.includes("∀ k, n - k ≤ m - k"));
check("official Nat source Git pin",H(input.core_nat_basic.content).git_blob===input.core_nat_basic.reported_git);

check("W8 is derived",main.body.includes("have hW8 : 8 ≤ W := by omega"));
for(let j=3;j<=7;j++)check("actual time p"+j+" normalized",main.body.includes("have htime"+j+" : (k-2)-"+(j-2)+" = k-"+j+" := by omega\n  rw [htime"+j+"] at hc"+j));
check("final width identity explicit",main.body.includes("have hwidthFinal : (W-1)-1 = W-2 := by omega"));
check("final width applies to all8 last-row facts",main.body.includes("simp only [hwidthFinal] at hc7 had7 hclock7 hwidth7 hjoin7 hprefix7 hlow7 hhigh7"));
check("simp locations stay on one physical line",!/\bat\s*\n/.test(main.body));
const finalTerms=["haOne","hbb","hW8","p1","p2","p3","p4","p5","p6","p7","hFirst","hLast","hFirstBound","hLastBound"];
for(let row=1;row<=7;row++)for(const name of ["hc","had","hclock","hwidth","hjoin","hprefix","hlow","hhigh"])finalTerms.push(name+row);
check("final constructor preserves all56 proof fields in order",norm(main.body).endsWith(norm("exact ⟨"+finalTerms.join(",")+"⟩")));
check("all14 actual cut arrays retained",mapping.filter(x=>x.field===7||x.field===8).length===14&&mapping.filter(x=>x.field===7||x.field===8).every(x=>x.exact_after_mapping));
check("bounded ownership result retained",input.occupancy.comments_read===141&&JSON.stringify(input.occupancy.exact_default_results)==="[0,0]"&&input.occupancy.root_explicit_disjoint_ownership===true&&input.occupancy.repository_wide_absence_claimed===false);
check("no native/original/ref/census action",Object.values(input.operations).every(x=>x===0));

const sourceChecks=checks.length;
const sr=input.saved_provider_acceptance,receipt=JSON.parse(sr.content),provider=input.providers[0],module=provider.module;
const accepted=receipt.accepted.filter(x=>x.module===module),stages=receipt.stages.filter(x=>x.module===module);
check("saved provider receipt complete immutable identity",JSON.stringify(H(sr.content))===JSON.stringify(sr.pin));
check("saved provider receipt is Root verified full result",receipt.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&receipt.full_cohort_native_acceptance===true);
check("saved original run identity is fixed",receipt.identity.run_id===51978201218&&receipt.identity.job_id===160708341596&&receipt.identity.head==="d9e88079dab5227496c6b6d4f5de5edb4e7d059f"&&receipt.identity.run_attempt===1);
check("saved original parser reports429/0",receipt.checks_passed===429&&receipt.checks_failed===0&&receipt.blockers.length===0);
check("exactly one accepted Five provider record",accepted.length===1&&accepted[0].status==="STANDALONE_ACCEPTED_MODULE");
const ac=accepted[0];
check("saved accepted source equals actual provider source",ac.source_sha256===provider.source.pin.sha256&&ac.source_bytes===provider.source.pin.bytes);
check("saved provider full2 includes composed endpoint",ac.explicit_imported_types===2&&ac.endpoints.length===2&&ac.endpoints.includes(provider.endpoint));
check("saved provider axioms are standard only",ac.endpoints.every(e=>JSON.stringify([...ac.observed_axioms[e]].sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"].sort())));
check("three exact saved provider stage receipts",JSON.stringify(ac.stage_receipts.map(x=>[x.name,x.status]))===JSON.stringify([["04-compile","PASS"],["04-replay","PASS"],["04-audit","PASS"]]));
check("three saved stages completed successfully",stages.length===3&&stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.timed_out&&!x.interrupted&&!x.warning_seen));
check("same source in every saved stage",stages.every(x=>x.source_hashes_before[module]===provider.source.pin.sha256&&x.source_hashes_after[module]===provider.source.pin.sha256));
check("same accepted object in every saved stage",ac.object.bytes===3061984&&ac.object.sha256==="fe69e6977cc2109a914f60dd6cbbfc25893fdc8d1391a3bf361852029a02ba58"&&stages.every(x=>JSON.stringify(x.object_hashes_after[module])===JSON.stringify(ac.object)));
check("accepted old imports were not rebuilt or replayed",ac.old_module_builds===0&&ac.old_module_replays===0&&ac.canonical_verifier_invoked===false&&ac.ledger_written===false);

return {source_api_checks:sourceChecks,saved_provider_receipt_checks:checks.length-sourceChecks,schema:"p196-pure-composition-author-static-check-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,mapping,full_type_bytes:H(main.raw_type).bytes,trimmed_type_bytes:H(main.raw_type.trim()).bytes,source_pin:H(source),audit_pin:H(audit),native_acceptance:false,independent_source_review:false,operations:input.operations};
}
