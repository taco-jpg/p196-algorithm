function reviewTenFourFiveDelimiterRepair(input,hashText){
 const checks=[],check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {old_source,old_audit,current_source,current_audit,baseline_review}=input;
 for(const [key,r] of Object.entries({old_source,old_audit,current_source,current_audit,baseline_review})){const h=hashText(r.content);check("complete authenticated bytes "+key,eq(h,r.pin)&&(!r.reported_git||r.reported_git===h.git_blob));}
 check("exact source-only baseline pair",old_source.commit==="53d296e9c92cee368cd59ed8de22092559aba526"&&old_audit.commit===old_source.commit);
 check("exact current paired origin",current_source.commit==="ba06d35439e541c9f93c1344960830221da1a52b"&&current_audit.commit===current_source.commit);
 const base=JSON.parse(baseline_review.content);
 check("historical genuine review bound",baseline_review.commit==="05d1011528c3900a3c1f99138bfa71ac200a5f79"&&base.reviewed_commit===old_source.commit&&base.schema==="p196-independent-source-api-review-v1"&&base.status==="SOURCE_API_PASS_NATIVE_PENDING"&&base.native_acceptance===false);
 const splitSource=s=>{const ms=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];if(ms.length!==1)throw Error("public theorem cardinality");const m=ms[0],start=m.index+m[0].length,stop=s.indexOf(":=",start);return{name:m[1],raw:s.slice(start,stop),prefix:s.slice(0,start),body:s.slice(stop)};};
 const splitAudit=s=>{const ms=[...s.matchAll(/^example\b/gm)];if(ms.length!==1)throw Error("audit cardinality");const m=ms[0],start=m.index+m[0].length,stop=s.indexOf(":=",start);return{raw:s.slice(start,stop),prefix:s.slice(0,start),body:s.slice(stop)};};
 const scan=s=>{const stack=[],bad=[];for(let i=0;i<s.length;i++){if(s[i]==="(")stack.push(i);else if(s[i]===")"){if(stack.length)stack.pop();else bad.push(i);}}return{unclosed:stack,unexpected:bad,balanced:stack.length===0&&bad.length===0};};
 const delimiters=s=>{const stack=[],errors=[],close={")":"(","]":"[","}":"{"};for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))stack.push({c,i});else if(c in close){const p=stack.pop();if(!p||p.c!==close[c])errors.push({i,c,previous:p||null});}}return{balanced:stack.length===0&&errors.length===0,unclosed:stack,errors};};
 const diff=(a,b)=>{let i=0;while(i<a.length&&i<b.length&&a[i]===b[i])i++;let e=0;while(e<a.length-i&&e<b.length-i&&a[a.length-1-e]===b[b.length-1-e])e++;return{offset:i,before:a.slice(i,a.length-e),after:b.slice(i,b.length-e),prefix:a.slice(0,i),suffix:a.slice(a.length-e)};};
 const os=splitSource(old_source.content),ns=splitSource(current_source.content),oa=splitAudit(old_audit.content),na=splitAudit(current_audit.content);
 const oldScan=scan(os.raw),newScan=scan(ns.raw);
 check("old public exact unmatched opening",eq(oldScan,{unclosed:[500],unexpected:[],balanced:false}));
 check("old audit shares exact finding",eq(scan(oa.raw),oldScan)&&os.raw===oa.raw);
 check("new public parentheses balanced",newScan.balanced);
 check("new audit parentheses balanced",scan(na.raw).balanced);
 check("new public all ASCII delimiters balanced",delimiters(ns.raw).balanced);
 check("new audit all ASCII delimiters balanced",delimiters(na.raw).balanced);
 const frames=[];
 for(const [role,before,after]of[["source",old_source.content,current_source.content],["audit",old_audit.content,current_audit.content]]){
  const d=diff(before,after);
  check("sole closing parenthesis insertion "+role,d.before===""&&d.after===")"&&hashText(after).bytes===hashText(before).bytes+1);
  check("whole forward reconstruction "+role,d.prefix+d.after+d.suffix===after);
  check("whole inverse reconstruction "+role,d.prefix+d.before+d.suffix===before);
  frames.push({role,offset:d.offset,before:d.before,after:d.after,complete_before:before,complete_after:after});
 }
 check("all code before public type exact",os.prefix===ns.prefix);
 check("complete public proof and commands exact",os.body===ns.body);
 check("audit prefix exact",oa.prefix===na.prefix);
 check("complete imported proof and commands exact",oa.body===na.body);
 check("current raw source and audit equal",ns.raw===na.raw);
 check("exact raw and trimmed byte lengths",hashText(ns.raw).bytes===2368&&hashText(ns.raw.trim()).bytes===2362);
 check("historical raw maps authenticate old types",base.raw_public_types[base.endpoints[0]]===os.raw&&base.raw_expanded_types[base.endpoints[0]]===oa.raw);
 check("historical trimmed maps authenticate old types",base.full_public_types[base.endpoints[0]]===os.raw.trim()&&base.full_expanded_types[base.endpoints[0]]===oa.raw.trim());
 const rd=diff(os.raw,ns.raw);check("only intended header delimiter changes",rd.before===""&&rd.after===")");
 const decls=s=>{const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:abbrev|def|lemma|theorem)\s+([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.length,whole=s.slice(m.index,end),stop=whole.indexOf(":=");return{name:m[1],whole,header:whole.slice(0,stop),body:whole.slice(stop)};});};
 const od=decls(old_source.content),nd=decls(current_source.content);
 check("all seventeen declarations retain order",od.length===17&&eq(od.map(x=>x.name),nd.map(x=>x.name)));
 for(let i=0;i<od.length;i++){const a=od[i],b=nd[i];check("unchanged proof or definition body "+a.name,a.body===b.body);if(i<16){check("unchanged private declaration "+a.name,a.whole===b.whole);check("unchanged private header "+a.name,a.header===b.header);}}
 const donors=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","same_canonical_columns","actual_predecessor","ng_0_0_10","growing_head_ten","ng_fourteen_four_second","ng_fourteen_five_third"];
 check("twelve original donor declarations retained",eq(od.slice(0,12).map(x=>x.name),donors));
 const args=raw=>{const groups=[];let depth=0,start=-1;for(let i=0;i<raw.length;i++){if(raw[i]===":"&&depth===0)break;if(raw[i]==="("){if(depth===0)start=i;depth++;}else if(raw[i]===")"){depth--;if(depth===0)groups.push(raw.slice(start+1,i));}}return groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/));};
 const names=args(ns.raw),expected=["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"];
 check("all thirteen public callers",eq(names,expected));check("all thirteen audit callers",eq(args(na.raw),expected));check("old callers exact",eq(args(os.raw),names)&&eq(args(oa.raw),names));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),commands=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("source imports only Foundation",eq(imports(current_source.content),["P196.Foundations.LychrelDigitSums"])&&eq(imports(old_source.content),imports(current_source.content)));
 check("audit sole exact module import",eq(imports(current_audit.content),[base.module]));
 check("source axiom command exact",eq(commands(old_source.content),commands(current_source.content)));
 check("audit full-FQN axiom command exact",eq(commands(old_audit.content),commands(current_audit.content))&&eq(commands(current_audit.content),base.endpoints));
 check("namespace exact",current_source.content.includes("namespace "+base.module+"\n")&&current_source.content.includes("end "+base.module));
 check("all options exact",eq([...old_source.content.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...current_source.content.matchAll(/^set_option .+$/gm)].map(m=>m[0])));
 check("no source proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(current_source.content)&&!/^\s*(?:axiom|unsafe|opaque)\b/m.test(current_source.content));
 check("no audit proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(current_audit.content));
 check("all four branch literals exact",["[5,2+4*a,2+10*a+5*c]","[9,14,0]","[9,14,9]","[9,14,18]"].every(x=>ns.raw.includes(x)&&os.raw.includes(x)));
 check("operation counters zero",Object.values(input.operations).every(x=>x===0));
 return{schema:"p196-ten-four-five-delimiter-independent-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,frames,old_scan:oldScan,current_scan:newScan,module:base.module,endpoints:base.endpoints,raw_public_type:ns.raw,raw_expanded_type:na.raw,public_type:ns.raw.trim(),expanded_type:na.raw.trim(),argument_names:names,declarations:nd.map(d=>({name:d.name,whole:hashText(d.whole),header:hashText(d.header),body:hashText(d.body)})),operations:input.operations,native_acceptance:false};
}
