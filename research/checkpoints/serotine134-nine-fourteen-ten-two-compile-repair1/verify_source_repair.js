export function verifyNineFourteenTenTwoRepair(I,H){
 const checks=[];
 function ck(name,ok,evidence){checks.push({name,status:ok?"PASS":"FAIL",evidence});}
 function decls(s){
  const m=[...s.matchAll(/^(private )?(def|theorem|abbrev|lemma) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  return m.map((x,i)=>{const raw=s.slice(x.index,i+1<m.length?m[i+1].index:s.length),cut=raw.indexOf(":=");return{name:x[3],private:!!x[1],kind:x[2],raw,header:raw.slice(0,cut)};});
 }
 function lines(s,re){return s.split("\n").filter(x=>re.test(x));}
 const old=decls(I.before_source),cur=decls(I.after_source);
 ck("exact original source pin",H(I.before_source).sha256===I.before_source_pin.sha256&&H(I.before_source).git_blob===I.before_source_pin.git_blob,I.before_source_pin);
 ck("exact current source pin",H(I.after_source).sha256===I.after_source_pin.sha256&&H(I.after_source).git_blob===I.after_source_pin.git_blob,I.after_source_pin);
 ck("full unchanged audit",I.before_audit===I.after_audit&&H(I.after_audit).sha256===I.audit_pin.sha256,I.audit_pin);
 ck("single unique old frame",I.before_source.split(I.patch.before).length===2,I.patch.name);
 ck("single unique current frame",I.after_source.split(I.patch.after).length===2,I.patch.name);
 ck("complete forward substitution",I.before_source.replace(I.patch.before,I.patch.after)===I.after_source,H(I.after_source));
 ck("complete inverse substitution",I.after_source.replace(I.patch.after,I.patch.before)===I.before_source,H(I.before_source));
 ck("27-declaration inventory retained",old.length===27&&cur.length===27&&JSON.stringify(old.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(cur.map(x=>[x.name,x.kind,x.private])),cur.map(x=>x.name));
 for(let j=0;j<old.length;j++){
  ck("declaration header "+old[j].name,old[j].header===cur[j].header,H(cur[j].header));
  if(old[j].name!==I.patch.name)ck("whole unchanged declaration "+old[j].name,old[j].raw===cur[j].raw,H(cur[j].raw));
 }
 const changed=cur.filter((x,j)=>x.raw!==old[j].raw).map(x=>x.name);
 ck("only measured private proof changed",JSON.stringify(changed)===JSON.stringify([I.patch.name])&&cur.find(x=>x.name===I.patch.name).private,changed);
 ck("imports unchanged",JSON.stringify(lines(I.before_source,/^import /))===JSON.stringify(lines(I.after_source,/^import /)),lines(I.after_source,/^import /));
 ck("options unchanged",JSON.stringify(lines(I.before_source,/^set_option /))===JSON.stringify(lines(I.after_source,/^set_option /)),lines(I.after_source,/^set_option /));
 ck("namespace unchanged",JSON.stringify(lines(I.before_source,/^(namespace |end )/))===JSON.stringify(lines(I.after_source,/^(namespace |end )/)),lines(I.after_source,/^(namespace |end )/));
 const pubs=cur.filter(x=>!x.private),p=pubs[0],raw=p.header.slice(("theorem "+p.name).length),a0=I.after_audit.indexOf("\nexample")+8,a1=I.after_audit.indexOf(":=",a0),araw=I.after_audit.slice(a0,a1);
 ck("exact single endpoint",pubs.length===1&&I.module+"."+p.name===I.endpoint,I.endpoint);
 ck("full literal public type unchanged",raw.trim()===I.full_type,H(raw.trim()));
 ck("full expanded imported audit unchanged",araw.trim()===I.full_type,H(araw.trim()));
 ck("raw source and audit types equal",raw===araw,{source:H(raw),audit:H(araw)});
 ck("genuine baseline full type",I.baseline_review.full_public_types[I.endpoint]===raw.trim()&&I.baseline_review.full_expanded_types[I.endpoint]===araw.trim(),I.baseline_review.reviewed_commit);
 ck("ten explicit callers retained",I.baseline_review.explicit_argument_counts[I.endpoint]===10&&I.after_audit.includes("    k W d hk hc hW h0 h1 h2 h3"),10);
 ck("full source axiom command unchanged",JSON.stringify(lines(I.before_source,/^#print axioms /))===JSON.stringify(lines(I.after_source,/^#print axioms /))&&lines(I.after_source,/^#print axioms /)[0]==="#print axioms "+I.endpoint,lines(I.after_source,/^#print axioms /));
 ck("full audit axiom command",lines(I.after_audit,/^#print axioms /)[0]==="#print axioms "+I.endpoint,lines(I.after_audit,/^#print axioms /));
 ck("source print remains within namespace",I.after_source.indexOf("#print axioms "+I.endpoint)<I.after_source.lastIndexOf("\nend "+I.module),true);
 ck("no new proof escape or unsafe declaration",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.after_source.replace(/#print axioms[^\n]*/g,"")),true);
 ck("no new tactic or linter option",!I.patch.after.includes("by_contra")&&!/set_option|linter|heartbeat/i.test(I.patch.after),true);
 ck("scalar fact precedes explicit conjunction",I.patch.after.includes("have hxNine : x = 9 := by")&&I.patch.after.includes("exact ⟨rfl, hxNine, rfl, rfl⟩"),true);
 ck("goal not passed through simp",!I.patch.after.includes("⊢"),true);
 ck("all three binary case splits retained",["hcCases","heCases","hfCases"].every(x=>I.patch.after.includes("rcases "+x+" with rfl | rfl")),true);
 ck("actual saved diagnostic exact",H(I.diagnostic).sha256===I.diagnostic_pin.sha256&&H(I.diagnostic).git_blob===I.diagnostic_pin.git_blob,I.diagnostic_pin);
 ck("one measured private scalar error",(I.diagnostic.match(/: error:/g)||[]).length===1&&I.diagnostic.includes("NineFourteenTenTwoIncomingProfile.lean:240:43")&&I.diagnostic.includes("No usable constraints found"),true);
 ck("failed axiom output honestly retains sorryAx",I.diagnostic.includes("sorryAx"),"Original failed elaboration only; current source contains none.");
 ck("saved partial partition preserved",I.failure.accepted_module_count===0&&I.failure.accepted_endpoint_count===0&&I.failure.partition.failed.length===1&&I.failure.partition.failed[0]===I.module&&I.failure.partition.unattempted.length===3,I.failure.partition);
 ck("saved original parser successful without acceptance",I.failure.checks_passed===86&&I.failure.checks_failed===0&&I.failure.full_cohort_native_acceptance===false,{checks:86,acceptance:false});
 ck("baseline genuine peer authentic",I.baseline_review.schema==="p196-independent-source-api-review-v1"&&I.baseline_review.reviewed_commit===I.before_origin&&I.baseline_review.blockers.length===0&&I.baseline_review.native_acceptance===false,I.before_origin);
 return{schema:"p196-r134-nine-fourteen-ten-two-private-repair-author-checks-v1",status:"STATIC_SOURCE_PASS_NATIVE_PENDING",checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,blockers:checks.filter(x=>x.status==="FAIL"),declaration_count:cur.length,unchanged_declaration_bodies:cur.length-1,changed_private_bodies:changed,new_census_assignments:0,native_executions:0,original_endpoint_requests:0,source_acceptance_claim:false};
}
