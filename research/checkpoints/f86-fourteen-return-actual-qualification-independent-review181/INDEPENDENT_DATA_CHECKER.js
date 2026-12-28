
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


function verifyActualQualification(input,H){
 const checks=[],ok=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const f=input.files,s=JSON.parse(f["SOURCE_SCOPE.json"]),r=JSON.parse(f["RAW_NATIVE_REPORT.json"]);
 const old=f["PRIOR_ACTUAL_SOURCE.lean.txt"],now=f["source/SeventeenOneU26OneFourteenMatchedReturn.lean"],edit=s.edits[0];
 ok("actual-nine-leaves",input.raw_tree.tree.filter(x=>x.type==="blob").length===9&&!input.raw_tree.truncated);
 ok("actual-commit-tree",input.raw_commit.sha===input.candidate.commit&&input.raw_commit.tree.sha===input.candidate.tree);
 ok("actual-sole-parent",input.raw_commit.parents.length===1&&input.raw_commit.parents[0].sha===input.candidate.parent);
 for(const[p,v]of Object.entries(f)){const b=fp(v),row=input.raw_tree.tree.find(x=>x.path===p);ok("raw-whole:"+p,!!row&&row.type==="blob"&&row.mode===b.mode&&row.size===b.bytes&&row.sha===b.git_blob_sha1);ok("descriptor-whole:"+p,eq(b,input.candidate.files[p]));}
 ok("single-edit",s.edits.length===1);
 ok("unique-before",old.split(edit.before).length===2);
 ok("unique-after",now.split(edit.after).length===2);
 ok("full-forward",old.replace(edit.before,edit.after)===now);
 ok("full-inverse",now.replace(edit.after,edit.before)===old);
 ok("old-whole-pin",eq(fp(old),s.source_before));
 ok("new-whole-pin",eq(fp(now),s.source_after));
 ok("prior-actual-whole-held",old===input.prior["source/SeventeenOneU26OneFourteenMatchedReturn.lean"]);
 ok("exact-prefix-50-byte-addition",fp(now).bytes-fp(old).bytes===50);
 const od=decls(old),nd=decls(now);ok("same-declaration-count",od.length===nd.length);
 const changed=[];
 for(let i=0;i<od.length;i++){ok("same-declaration:"+od[i].name,od[i].name===nd[i].name&&od[i].kind===nd[i].kind&&od[i].private===nd[i].private);ok("whole-proof-unchanged:"+od[i].name,od[i].body===nd[i].body);if(od[i].header!==nd[i].header)changed.push({before:od[i],after:nd[i]});}
 ok("only-public-header-spelling",changed.length===1&&!changed[0].before.private);
 const d=changed[0];ok("same-fifty-caller-telescope",telescope(d.before.header).telescope===telescope(d.after.header).telescope&&telescope(d.after.header).args.length===50);
 ok("header-exact-single-name-resolution",d.before.header.replace(edit.before,edit.after)===d.after.header);
 for(const p of ["source/EightSeventeenFourteenMatchedReturn.lean","source/EightSeventeenFourteenMatchedReturnAudit.lean","source/SeventeenOneU26OneFourteenMatchedReturnAudit.lean"])ok("other-whole-file-exact:"+p,f[p]===input.prior[p]);
 const generic=f["source/EightSeventeenFourteenMatchedReturn.lean"],definition=decls(generic).find(x=>x.name==="FourteenSuccessorRows");
 ok("public-existing-definition",!!definition&&!definition.private&&definition.kind==="def");
 ok("exact-definition-namespace",generic.includes("namespace P196.Research.EightSeventeenFourteenMatchedReturn"));
 ok("direct-existing-module-import",/^import EightSeventeenFourteenMatchedReturn$/m.test(now));
 ok("qualification-target",s.qualification_target==="P196.Research.EightSeventeenFourteenMatchedReturn.FourteenSuccessorRows"&&edit.after.includes(s.qualification_target));
 ok("definition-unchanged",definition.block===decls(input.prior["source/EightSeventeenFourteenMatchedReturn.lean"]).find(x=>x.name==="FourteenSuccessorRows").block);
 const errorLines=f["ACTUAL_COMPILE_FAILURE.log"].split("\n").filter(x=>x.includes(": error:"));
 ok("exact-one-observed-error",errorLines.length===1&&errorLines[0].includes(":516:4: error: unknown identifier 'FourteenSuccessorRows'"));
 ok("exact-failed-source-line",old.split("\n")[515].startsWith(edit.before));
 ok("exact-current-source-line",now.split("\n")[515].startsWith(edit.after));
 ok("failed-actual-no-object",r.status==="FAILED"&&r.stages.length===4&&r.stages[3].stage==="compile"&&r.stages[3].returncode===1&&r.stages[3].object===null&&!r.generated_objects.SeventeenOneU26OneFourteenMatchedReturn);
 ok("saved-generic-three-stages",eq(r.stages.slice(0,3).map(x=>x.stage),["compile","official_replay","literal_audit"])&&r.stages.slice(0,3).every(x=>x.returncode===0&&x.module==="EightSeventeenFourteenMatchedReturn"));
 ok("saved-generic-object-identity",r.stages.slice(0,3).every(x=>x.object.bytes===3259488&&x.object.sha256==="5e7090f9819df06ba9b04045d1be055d7f8d7a385d7aef3d1c605dd75bc6e430"));
 ok("reported-failed-sorry-not-accepted",f["ACTUAL_COMPILE_FAILURE.log"].includes("sorryAx")&&r.stages[3].returncode===1&&r.stages[3].object===null);
 ok("current-source-no-hole",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(now));
 ok("current-failed-cost-retained",r.current_charge_seconds==="120.197098800"&&r.all_column50_seconds===s.current_column_seconds&&s.current_column_seconds==="1434.1115850089926");
 ok("separate-phaseb-retained",s.separate_phase_b_seconds==="191.541972642");
 ok("source-only-scope",s.native_runs===0&&s.status==="ROOT_AUTHORED_ONE_IDENTIFIER_QUALIFICATION_UNCOMPILED");
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-independent-actual-qualification-data-v1",status:failed.length?"FAIL":"PASS",checks,total:checks.length,passed:checks.length-failed.length,failed:failed.length,native_runs:0,old_suite_runs:0};
}