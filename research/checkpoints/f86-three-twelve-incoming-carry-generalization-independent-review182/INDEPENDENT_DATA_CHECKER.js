
function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
   const end=endRel<0?s.length:start+m[0].length+endRel;
   return {name:m[3],kind:m[2],private:!!m[1],header,body:s.slice(start+m[0].length,end).trimEnd(),block:s.slice(start,end).trimEnd()};
 });
}
function telescope(header) {
 const first=header.search(/\b(?:theorem|def) [^\s(:]+/);
 let s=header.slice(first).replace(/^(?:theorem|def) [^\s(:]+/,""),i=0,args=[],groups=[];
 while(i<s.length){
  while(/\s/.test(s[i]||""))i++;
  if(!"([{".includes(s[i]||"\0"))break;
  const start=i,stack=[s[i++]];while(i<s.length&&stack.length){let ch=s[i++];if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch))stack.pop();}
  const group=s.slice(start,i),inner=group.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("binder colon");
  const names=inner.slice(0,colon).trim().split(/\s+/);args.push(...names);groups.push(group);
 }
 while(/\s/.test(s[i]||""))i++;
 if(s[i]!==":")throw Error("result colon");
 return {args,groups,telescope:s.slice(0,i),result:s.slice(i+1).trim()};
}
function balanced(s){const stack=[];for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(ch))return false;}}return stack.length===0;}
function compact(s){return s.replace(/\s+/g," ").trim();}

function verifyIncomingCarryRemoval(input,H) {
 const checks=[], ok=(name,pass)=>checks.push({name,pass:!!pass}), eq=(a,b)=>H.canon(a)===H.canon(b), fp=s=>H.fingerprint(s);
 const {files:f,descriptor:d,readback:rb,parent_descriptor:pd,parent_readback:prb,parent_source:ps,parent_audit:pa,parent_report:pr,raw_commit:rc,raw_tree:rt,parent_raw_commit:pc,parent_raw_tree:pt}=input;
 const old=f["reference/CheckedThreeTwelveTenSamePredecessorReturn.lean"], now=f["source/ThreeTwelveCarryBalanceReturn.lean"], oldAudit=f["reference/CheckedThreeTwelveTenSamePredecessorReturnAudit.lean"], audit=f["source/ThreeTwelveCarryBalanceReturnAudit.lean"], scope=JSON.parse(f["SOURCE_SCOPE.json"]), binding=JSON.parse(f["reference/CHECKED_PARENT_BINDING.json"]), report=JSON.parse(f["reference/CHECKED_PARENT_NATIVE_REPORT.json"]);
 const oldD=decls(old),newD=decls(now),od=oldD.at(-1),nd=newD.at(-1),ad=decls(audit),oa=decls(oldAudit);
 const ot=telescope(od.header),nt=telescope(nd.header),at=telescope(ad[0].header);
 const beforeNS="ThreeTwelveTenSamePredecessorReturn",afterNS="ThreeTwelveCarryBalanceReturn";
 const oldProof="  have pl : carry P (i+1)=P i/10 := by\n    simpa only [hPl,Nat.add_zero] using row_low P i";
 const newProof="  have pl : carry P (i+1)=P i/10 := by\n    have bit := row_bit P W i hP (by omega)\n    have low := row_low P i\n    rcases hPi with p3 | p12 <;> omega";
 const count=(s,t)=>s.split(t).length-1;
 ok("source-namespace-count-two",count(old,beforeNS)===2&&count(now,afterNS)===2);
 ok("source-binder-count-one",count(old," (hPl : carry P i=0)")===1);
 ok("proof-step-count-one",count(old,oldProof)===1&&count(now,newProof)===1);
 const forward=old.split(beforeNS).join(afterNS).replace(" (hPl : carry P i=0)","").replace(oldProof,newProof);
 ok("exact-source-forward",forward===now);
 const inverse=now.replace(newProof,oldProof).replace("(hPi : P i=3 ∨ P i=12)\n","(hPi : P i=3 ∨ P i=12) (hPl : carry P i=0)\n").split(afterNS).join(beforeNS);
 ok("exact-source-inverse",inverse===old);
 ok("decl-counts",oldD.length===11&&newD.length===11);
 ok("same-declaration-order",eq(oldD.map(x=>[x.name,x.kind,x.private]),newD.map(x=>[x.name,x.kind,x.private])));
 for(let i=0;i<10;i++){ok("private-whole:"+oldD[i].name,oldD[i].private&&newD[i].private&&oldD[i].block===newD[i].block);}
 ok("one-public-theorem",newD.filter(x=>!x.private).length===1&&nd.name==="same_three_twelve_low011_high000_return");
 ok("old-arity25",ot.args.length===25);ok("new-arity24",nt.args.length===24);
 ok("only-hPl-removed",eq(nt.args,ot.args.filter(x=>x!=="hPl")));
 ok("complete-telescope-deletion",ot.telescope.replace(" (hPl : carry P i=0)","")===nt.telescope);
 ok("full-conclusion-exact",ot.result===nt.result);
 ok("remaining-public-body-exact",od.body.replace(oldProof,newProof)===nd.body);
 ok("no-incoming-zero-reference",!/\bhPl\b/.test(now));
 ok("same-foundation-import",now.startsWith("import P196.Foundations.LychrelDigitSums\n")&&old.startsWith("import P196.Foundations.LychrelDigitSums\n"));
 ok("options-exact",eq([...old.matchAll(/^set_option .*$/gm)].map(x=>x[0]),[...now.matchAll(/^set_option .*$/gm)].map(x=>x[0])));
 ok("carry-bounded-api-exact",newD[0].block===oldD[0].block&&newD[0].block.includes("carry_bounded X N hX.2.2.1 i hi"));
 ok("low-recurrence-exact",newD[2].block===oldD[2].block&&newD[2].block.includes("carry X (i + 1) = (X i + carry X i) / 10 := rfl"));
 ok("new-step-uses-only-retained-facts",newProof.includes("row_bit P W i hP (by omega)")&&newProof.includes("row_low P i")&&newProof.includes("rcases hPi"));
 ok("room-premise-retained",nt.groups.includes("(hi : i+1<W)"));
 ok("digit-alternatives-retained",nt.groups.includes("(hPi : P i=3 ∨ P i=12)"));
 ok("no-additional-premise",scope.replacement_premise===null&&scope.old_arity===25&&scope.new_arity===24);
 ok("audit-one-literal",ad.length===1&&ad[0].name==="literal_same_three_twelve_low011_high000_return");
 ok("audit-full-telescope",nt.telescope===at.telescope);
 ok("audit-full-conclusion",nt.result===at.result);
 ok("audit-arguments-all24",ad[0].body.trim()==="P196.Research."+afterNS+"."+nd.name+"\n    "+nt.args.join(" "));
 ok("audit-exact-forward",oldAudit.split(beforeNS).join(afterNS).replace(" (hPl : carry P i=0)","").replace(" hi hPi hPl hUl "," hi hPi hUl ")===audit);
 ok("audit-axiom-query",count(audit,"#print axioms literal_same_three_twelve_low011_high000_return")===1);
 ok("source-query-exact",count(now,"#print axioms same_three_twelve_low011_high000_return")===1);
 ok("source-no-admission",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(now));
 ok("literal-no-admission",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(audit));
 for(const [path,body] of Object.entries(f)){
   ok("whole-current:"+path,eq(fp(body),d.candidate.files[path]));
   ok("author-readback:"+path,eq(fp(body),rb.files[path]));
   const row=rt.tree.find(x=>x.path===path);
   ok("raw-current:"+path,row&&row.type==="blob"&&row.mode==="100644"&&row.size===fp(body).bytes&&row.sha===fp(body).git_blob_sha1);
 }
 ok("raw-current-commit",rc.sha===d.candidate.commit&&rc.tree.sha===d.candidate.tree&&rc.parents.length===1&&rc.parents[0].sha===d.candidate.parent);
 ok("raw-current-tree",!rt.truncated&&rt.sha===d.candidate.raw.packet_tree&&rt.tree.filter(x=>x.type==="blob").length===7);
 ok("parent-source-whole-exact",ps===old);ok("parent-audit-whole-exact",pa===oldAudit);ok("parent-report-whole-exact",pr===f["reference/CHECKED_PARENT_NATIVE_REPORT.json"]);
 ok("parent-source-receipt",eq(report.sources.generic_source.binding,fp(old)));
 ok("parent-audit-receipt",eq(report.sources.generic_audit.binding,fp(oldAudit)));
 ok("parent-binding-source",eq(binding.source,fp(old))&&eq(scope.old_source,fp(old)));
 ok("parent-binding-audit",eq(binding.audit,fp(oldAudit))&&eq(scope.old_audit,fp(oldAudit)));
 ok("parent-binding-report",eq(binding.report,fp(pr)));
 ok("current-scope-source",eq(scope.new_source,fp(now)));
 ok("current-scope-audit",eq(scope.new_audit,fp(audit)));
 ok("parent-raw-commit",pc.sha===pd.candidate.commit&&pc.tree.sha===pd.candidate.tree&&pc.parents.length===1&&pc.parents[0].sha===pd.candidate.parent);
 ok("parent-raw-tree",pt.sha===pd.candidate.packet_tree&&!pt.truncated);
 for(const [path,body] of [["source/ThreeTwelveTenSamePredecessorReturn.lean",old],["source/ThreeTwelveTenSamePredecessorReturnAudit.lean",oldAudit],["LEAN_VERIFICATION.json",pr]]){
   const q=fp(body),row=pt.tree.find(x=>x.path===path),saved=prb.all_actual_rows.find(x=>x.path===path);
   ok("parent-actual-leaf:"+path,row&&row.mode==="100644"&&row.size===q.bytes&&row.sha===q.git_blob_sha1);
   ok("parent-readback-leaf:"+path,saved&&saved.mode==="100644"&&saved.bytes===q.bytes&&saved.git_blob_sha1===q.git_blob_sha1);
 }
 const stages=report.stages.filter(x=>x.module===beforeNS);
 ok("saved-generic-three-pass",stages.length===3&&eq(stages.map(x=>x.stage),["compile","official_replay","literal_audit"])&&stages.every(x=>x.returncode===0&&!x.timed_out));
 ok("saved-generic-object",stages.every(x=>eq(x.object,binding.object))&&eq(report.generated_objects[beforeNS],binding.object));
 ok("saved-query-axioms",stages[0].query_reports.length===1&&stages[2].query_reports.length===1&&stages[0].query_reports[0].axioms.every(x=>["propext","Quot.sound"].includes(x))&&stages[2].query_reports[0].axioms.every(x=>["propext","Quot.sound"].includes(x)));
 ok("no-current-native-claim",scope.native_runs===0&&scope.status==="SOURCE_ONLY_INCOMING_CARRY_ASSUMPTION_REMOVED"&&scope.peer_pending===true);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-independent-incoming-carry-removal-data-v1",status:failed.length?"FAIL":"PASS",checks,total:checks.length,passed:checks.length-failed.length,failed:failed.length,native_runs:0,old_suite_runs:0};
}