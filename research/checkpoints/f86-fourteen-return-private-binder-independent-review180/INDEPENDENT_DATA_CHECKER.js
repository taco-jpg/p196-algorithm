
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

function verifyReturnBinderRepair(input,H){
 const checks=[],ok=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const f=input.files,scope=JSON.parse(f["SOURCE_SCOPE.json"]),old=f["PRIOR_GENERIC_SOURCE.lean.txt"],now=f["source/EightSeventeenFourteenMatchedReturn.lean"];
 const ds=decls(old),ns=decls(now),rd=input.readback,fail=input.failure;
 ok("exact-current-commit",input.candidate.commit==="28fbeb409e4977fa9ee91ffd2f66a0f1fbc12bf0");
 ok("actual-raw-tree",input.raw.packet.sha===input.candidate.packet_tree&&input.raw.packet.truncated===false);
 ok("actual-seven-leaves",input.raw.packet.tree.filter(x=>x.type==="blob").length===7);
 ok("actual-sole-failure-parent",input.raw.commit.parents.length===1&&input.raw.commit.parents[0].sha===scope.failure_readback);
 for(const[p,s]of Object.entries(f)){const fp=H.fingerprint(s),r=input.raw.packet.tree.find(x=>x.path===p&&x.type==="blob");ok("actual-leaf:"+p,!!r&&r.sha===fp.git_blob_sha1&&r.size===fp.bytes&&r.mode===fp.mode);ok("author-readback:"+p,eq(rd.files[p],fp));}
 ok("author-readback-current",rd.candidate.commit===input.candidate.commit&&rd.candidate.tree===input.candidate.tree);
 ok("whole-old-source-held",old===input.prior["draft/EightSeventeenFourteenMatchedReturn.lean"]);
 ok("old-source-pin",eq(H.fingerprint(old),scope.source_before));
 ok("new-source-pin",eq(H.fingerprint(now),scope.source_after));
 let forward=old,inverse=now;
 for(let i=0;i<scope.edits.length;i++){const x=scope.edits[i];ok("unique-before:"+i,forward.split(x.before).length===2);ok("unique-after:"+i,inverse.split(x.after).length===2);forward=forward.replace(x.before,x.after);inverse=inverse.replace(x.after,x.before);}
 ok("exact-two-whole-forward-edits",scope.edits.length===2&&forward===now);
 ok("exact-two-whole-inverse-edits",inverse===old);
 ok("exact-two-byte-increase",H.fingerprint(now).bytes===H.fingerprint(old).bytes+2);
 ok("same-declaration-count",ds.length===22&&ns.length===22);
 const changed=[];
 for(let i=0;i<ds.length;i++){const a=ds[i],b=ns[i];ok("same-declaration-name:"+a.name,a.name===b.name&&a.kind===b.kind&&a.private===b.private);ok("exact-proof-body:"+a.name,a.body===b.body);if(a.header!==b.header)changed.push({before:a,after:b});else ok("unchanged-header:"+a.name,a.header===b.header);}
 ok("only-two-private-headers",changed.length===2&&changed.every(x=>x.before.private));
 ok("exact-private-names",eq(changed.map(x=>x.before.name),["matched_eight_not_head","next_base_nonhead"]));
 for(const x of changed){const from=x.before.name==="matched_eight_not_head"?"hb":"bit",to="_"+from,a=telescope(x.before.header),b=telescope(x.after.header);ok("private-alpha-header:"+x.before.name,x.after.header.replace(new RegExp("\\b"+to+"\\b"),from)===x.before.header);ok("private-argument-types:"+x.before.name,a.groups.length===b.groups.length&&a.groups.every((g,i)=>g.slice(g.indexOf(":"))===b.groups[i].slice(b.groups[i].indexOf(":"))));ok("private-result:"+x.before.name,a.result===b.result);ok("private-arity:"+x.before.name,a.args.length===b.args.length);ok("no-renamed-name-body-reference:"+x.before.name,!new RegExp("\\b"+from+"\\b").test(x.before.body));ok("no-named-caller:"+from,!new RegExp("\\("+from+"\\s*:=").test(old));}
 for(const name of ["EightSeventeenFourteenMatchedReturnAudit.lean","SeventeenOneU26OneFourteenMatchedReturn.lean","SeventeenOneU26OneFourteenMatchedReturnAudit.lean"])ok("other-file-whole-exact:"+name,f["source/"+name]===input.prior["draft/"+name]);
 const publics=ns.filter(x=>!x.private&&x.kind==="theorem").concat(decls(f["source/SeventeenOneU26OneFourteenMatchedReturn.lean"]).filter(x=>!x.private&&x.kind==="theorem"));
 ok("public-arities-unchanged",eq(publics.map(d=>telescope(d.header).args.length),[24,19,31,50]));
 ok("no-linter-disable",!now.includes("linter.unusedVariables false"));
 ok("no-new-axiom-or-hole",!/\b(?:sorry|admit|axiom|unsafe|sorryAx|native_decide)\b/.test(now));
 const errors=f["FIRST_COMPILE.log"].split("\n").filter(x=>x.includes(": error:"));
 ok("exact-two-observed-errors",errors.length===2&&errors[0].includes(":89:5: error: unused variable `hb`")&&errors[1].includes(":202:5: error: unused variable `bit`"));
 ok("line89-binder-correspondence",old.split("\n")[88].includes("(hb : back≤1)"));
 ok("line202-binder-correspondence",old.split("\n")[201].includes("(bit : back≤1)"));
 ok("failure-log-alias-exact",H.fingerprint(f["FIRST_COMPILE.log"]).git_blob_sha1===input.failure_log_git_sha);
 ok("failure-one-compile",fail.status==="FAILED"&&fail.stages.length===1&&fail.stages[0].stage==="compile"&&fail.stages[0].returncode===1&&!fail.stages[0].timed_out);
 ok("no-produced-object",Object.keys(fail.generated_objects).length===0);
 ok("failure-source-bf170",fail.source_commit===scope.prior_source);
 ok("prior-failure-cost-retained",fail.current_charge_seconds==="28.975760215"&&fail.all_column50_seconds===scope.current_column_seconds&&scope.current_column_seconds==="1313.9144862089926");
 ok("separate-phaseb-retained",scope.separate_phase_b_seconds==="191.541972642");
 ok("reused-prior-genuine-review",input.prior_review.source.commit===scope.prior_source&&input.prior_review.status==="PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING");
 ok("current-source-only",scope.native_runs===0&&scope.status==="ROOT_AUTHORED_EXACT_TWO_PRIVATE_BINDER_RENAMES_UNCOMPILED");
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-independent-private-binder-repair-data-v1",status:failures.length?"FAIL":"PASS",checks,passed:checks.length-failures.length,failed:failures.length,total:checks.length,native_runs:0,old_suite_runs:0};
}
