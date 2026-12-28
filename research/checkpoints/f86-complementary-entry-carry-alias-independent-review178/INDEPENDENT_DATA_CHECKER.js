
function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|end )/);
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

function verifyComplementaryCarryAliasRepair(files,H){
 const checks=[],c=(name,ok)=>checks.push({name,status:ok?"PASS":"FAIL"}),J=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b),pin=(s,p)=>{const f=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1"].every(k=>f[k]===p[k]);};
 const scope=J("candidate/SOURCE_SCOPE.json"),delta=J("candidate/PROOF_DELTA.json"),rb=J("author_readback/SOURCE_READBACK.json"),prior=J("prior_review/INDEPENDENT_SOURCE_REVIEW.json"),prb=J("prior_review/SOURCE_READBACK.json"),pub=J("prior_review/PRIOR_PUBLICATION_COMPLETE.json");
 const s=files["candidate/source/NormalSixteenHighBoundaryComplementaryEntry.lean"],a=files["candidate/source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"],b=files["candidate/reference/BEFORE.lean.txt"],log=files["candidate/reference/COMPILE_ERRORS.log"];
 c("current-source-identity",pin(s,scope.source));c("before-source-identity",pin(b,scope.old_source));c("current-audit-identity",pin(a,scope.audit));
 c("before-is-genuine-prior-reviewed-source",pin(b,prior.source));c("audit-is-genuine-prior-audit",pin(a,prior.audit));
 c("prior-genuine-status",prior.status==="PASS_UNCOMPILED_CURRENT_SOURCE_REVIEW"&&prior.native_acceptance===false);
 c("prior-genuine-exact-locators",pub.candidate.commit==="4c728c8eb44bd71dc24543a57b1c24e41414bd91"&&pub.readback.commit==="57524186f989216265f5c9cb7d517c7044b18c00");
 c("prior-complete-readback-body",pin(files["prior_review/SOURCE_READBACK.json"],pub.readback));
 c("exact-two-operations",delta.changes.length===2);
 let forward=b,inverse=s;
 delta.changes.forEach((op,i)=>{c("unique-before-span:"+i,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);c("insertion-only:"+i,op.after.replace("  change carry B (i + 1) = 0 at blNext\n","")===op.before);});
 for(const[i,op]of Array.from(delta.changes.entries()).reverse()){c("unique-after-span:"+i,inverse.split(op.after).length===2);inverse=inverse.replace(op.after,op.before);}
 c("complete-forward-exact",forward===s);c("complete-inverse-exact",inverse===b);c("exact78-byte-addition",H.fingerprint(s).bytes-H.fingerprint(b).bytes===78);
 c("two-current-normalizations",(s.match(/  change carry B \(i \+ 1\) = 0 at blNext\n/g)||[]).length===2);
 c("normalizations-absent-before",!b.includes("  change carry B (i + 1) = 0 at blNext\n"));
 const ds=decls(s),db=decls(b),da=decls(a);c("eleven-declarations",ds.length===11&&db.length===11);c("all-declaration-names",same(ds.map(x=>x.name),db.map(x=>x.name)));
 const changed=["high_future_nine_keeps_lower_one","high_future_two_nines_enter_complementary"];
 for(let i=0;i<ds.length;i++){const d=ds[i],p=db[i];c("unchanged-header:"+d.name,d.header===p.header);if(!changed.includes(d.name))c("unchanged-complete-declaration:"+d.name,d.block===p.block);else c("only-carry-alias-insertion:"+d.name,d.body.replace("  change carry B (i + 1) = 0 at blNext\n","")===p.body);}
 const publics=ds.filter(d=>d.kind==="theorem"&&!d.private);
 c("exact-public-arities",same(publics.map(d=>telescope(d.header).args.length),[13,14,51]));
 c("exact-literal-arities",same(da.map(d=>telescope(d.header).args.length),[13,14,51]));
 c("actual51-entire-proof-unchanged",publics[2].block===db.find(x=>x.name===publics[2].name).block);
 c("imports-and-options-unchanged",s.slice(0,s.indexOf(ds[0].block))===b.slice(0,b.indexOf(db[0].block)));
 for(const d of publics){
  const old=prior.complete_public_interfaces.find(x=>x.name===d.name),lit=da.find(x=>x.name==="literal_"+d.name);
  c("genuine-complete-source-header:"+d.name,old?.complete_source_type===d.header);
  c("genuine-complete-literal-header:"+d.name,old?.complete_literal_type===lit?.header);
  c("genuine-argument-names:"+d.name,same(old?.args,telescope(d.header).args));
 }
 for(const name of changed){const d=ds.find(x=>x.name===name);c("local-B-definition:"+name,d.body.includes("let B := nextColumns q L"));c("existing-zero-fact-normalized:"+name,d.body.includes("change carry B (i + 1) = 0 at blNext"));c("same-zero-fact-used:"+name,d.body.includes("blNext,Nat.add_zero] using"));c("not-a-new-assumption:"+name,!telescope(d.header).args.includes("blNext"));}
 c("first-fix-after-supplier-obtain",s.includes(delta.changes[0].after));
 c("second-fix-after-supplier-obtain",s.includes(delta.changes[1].after));
 c("prior-bUpper-normalization-retained",s.includes("change B (i + 1) ≤ 6 at bUpper"));
 c("two-preserved-error-locations",log.includes(".lean:205:4: error: type mismatch")&&log.includes(".lean:268:6: error: type mismatch")&&(log.match(/error: type mismatch/g)||[]).length===2);
 c("first-error-is-row-ng",log.includes("row_ng B (L + 1) (i + 1)"));
 c("second-error-is-row-low",log.includes("row_low B (i + 1)"));
 c("both-errors-retain-unrewritten-carry",log.includes("(B (i + 1) + carry B (i + 1)) % 10")&&log.includes("(B (i + 1) + carry B (i + 1)) / 10"));
 c("old-line205-correspondence",b.split("\n")[204].includes("simpa only [C,Nat.add_assoc,Nat.reduceAdd,blNext,Nat.add_zero]"));
 c("old-line268-correspondence",b.split("\n")[267].includes("simpa only [Nat.add_assoc,Nat.reduceAdd,blNext,Nat.add_zero]"));
 c("failed-sorryAx-output-preserved",(log.match(/sorryAx/g)||[]).length===3);
 c("source-no-forbidden-terms",!/\b(?:sorry|admit|unsafe|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 c("audit-no-forbidden-terms",!/\b(?:sorry|admit|unsafe|axiom)\b/.test(a.replace(/^#print axioms.*$/gm,"")));
 c("source-audit-balanced",balanced(s)&&balanced(a));
 c("no-current-native-claim",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.no_native_run===true);
 c("failure-cost-preserved",scope.prior_consumed_seconds==="16.360649335");
 c("failure-locators-preserved",scope.actual_failure==="527b8aa4e6d7a437637a92202f87829e261fcc96"&&scope.actual_failure_readback==="d6229fae6b2cdb42507acdaa4f521b6f89ffb876");
 const commit=J("RAW_SOURCE_COMMIT.json"),packet=J("RAW_SOURCE_PACKET.json"),side=J("RAW_AUTHOR_READBACK_COMMIT.json");
 c("actual-source-commit",commit.sha==="c1cca49e9a479dcf31e85f6f8ced37f3ca5159aa"&&commit.tree.sha===rb.publication.tree);
 c("actual-sole-failure-parent",commit.parents.length===1&&commit.parents[0].sha===scope.actual_failure_readback);
 c("actual-source-packet-complete",packet.sha===rb.publication.packet_tree&&packet.truncated===false&&packet.tree.filter(x=>x.type==="blob").length===6);
 c("actual-author-readback-commit",side.sha==="fab966781fe5a032d257ca3edcdc02d5f4f0dca3"&&side.parents.length===1&&side.parents[0].sha===commit.sha);
 for(const[path,p]of Object.entries(rb.files)){const actual=packet.tree.find(x=>x.path===path);c("whole-current-body:"+path,pin(files["candidate/"+path],p));c("actual-current-leaf:"+path,actual?.sha===p.git_blob_sha1&&actual.size===p.bytes&&actual.mode===p.mode);}
 return{schema:1,status:checks.every(x=>x.status==="PASS")?"PASS_BOUNDED_CURRENT_CARRY_ALIAS_REPAIR":"FAIL",checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length,old_source_suites_rerun:0,author_suites_rerun:0,native_runs:0,finite_enumerations:0};
}
