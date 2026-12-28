function checkTask41Repair(I,B,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),can=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(can).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+can(x[k])).join(",")+"}",eq=(a,b)=>can(a)===can(b),A=JSON.parse(B.api),OA=JSON.parse(B.old_api),G=JSON.parse(B.old_review),delta=JSON.parse(B.delta),old=B.old_source,source=B.source,audit=B.audit;
 const pin=(x,r)=>["bytes","sha256","git_blob"].every(k=>H(x)[k]===r[k]);
 function dec(s){const m=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_']+)/gm)];return m.map((a,i)=>{let end=i+1<m.length?m[i+1].index:s.indexOf("\nend ",a.index);if(end<0)end=s.length;const body=s.slice(a.index,end).replace(/\n\/--[\s\S]*$/,"").trimEnd(),e=body.indexOf(":= by")<0?body.indexOf(":="):body.indexOf(":= by");return{name:a[3],private:!!a[1],body,header:body.slice(0,e),raw:body.slice(a[0].length,e),proof:body.slice(e)};});}
 const ds=dec(source),os=dec(old),by=Object.fromEntries(ds.map(d=>[d.name,d])),ob=Object.fromEntries(os.map(d=>[d.name,d]));
 ok("exact source/audit pins",pin(source,I.source_origin)&&pin(audit,I.audit_origin)&&pin(old,I.original_source));
 ok("exact delta pins",pin(source,delta.current_source)&&pin(old,delta.original_source));
 ok("original audit copy literal",B.audit_copy===audit);
 ok("exact26 declarations/order",ds.length===26&&eq(ds.map(d=>d.name),os.map(d=>d.name)));
 for(const d of ds)ok("literal header/"+d.name,d.header===ob[d.name].header);
 const changed=ds.filter(d=>d.body!==ob[d.name].body).map(d=>d.name);
 ok("exact four changed bodies",eq(changed,["incoming_ten_thirteen_seven_nine_profile","incoming_five_six_thirteen_fourteen_profile","incoming_two_thirteen_six_seven_profile","actual196_ten_four_seventeen_one_low_second_frontier"]));
 ok("exact22 literal bodies",ds.filter(d=>d.body===ob[d.name].body).length===22);
 ok("exact4 whole frames",delta.frames.length===4);
 let fwd=old;
 for(let i=0;i<delta.frames.length;i++){
  const f=delta.frames[i];ok("frame/"+i+"/uniqueBefore",fwd.split(f.before).length-1===1);fwd=fwd.replace(f.before,f.after);
  const proposition=i===3?"a = 0":"carry p L = 0",lines=f.after.split("\n"),before=f.before.split("\n"),idx=lines.findIndex(l=>l.includes("by_cases "));
  ok("frame/"+i+"/sameProposition",lines[idx].trim()==="by_cases hn : "+proposition);
  ok("frame/"+i+"/positiveBranch",lines[idx+1].trim()==="· exact hn");
  ok("frame/"+i+"/FalseElim",f.after.includes("exact False.elim ("));
  const oldTail=before.slice(before.findIndex(l=>l.includes("by_contra "))+1).join("\n").replace(/\s+/g," ").trim();
  const newTail=lines.slice(idx+2).join("\n").replace(/^\s*· /,"").replace("exact False.elim (","exact ").replace(/\)\s*$/,"").replace(/\s+/g," ").trim();
  ok("frame/"+i+"/completeNegativeArgument",oldTail===newTail);
 }
 ok("whole forward",fwd===source);let back=source;
 for(let i=delta.frames.length-1;i>=0;i--){const f=delta.frames[i];ok("frame/"+i+"/uniqueInverse",back.split(f.after).length-1===1);back=back.replace(f.after,f.before);}
 ok("whole inverse",back===old);ok("exact194byte growth",H(source).bytes-H(old).bytes===194);
 ok("removed4byContra",old.match(/\bby_contra\b/g).length===4&&!/\bby_contra\b/.test(source));
 ok("imports and options literal",eq(source.match(/^(?:import|set_option) .+$/gm),old.match(/^(?:import|set_option) .+$/gm)));
 ok("no proof escape",!/\b(?:sorry|admit|native_decide)\b/.test(source)&&!/^\s*(?:axiom|constant|unsafe|opaque)\b/m.test(source));
 const pubs=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];ok("two public/audit declarations",pubs.length===2&&ex.length===2);
 for(let i=0;i<2;i++){
  const d=pubs[i],ep=I.module+"."+d.name,start=ex[i].index+7,end=audit.indexOf(":= by",start),raw=audit.slice(start,end),args=[...d.raw.slice(0,d.raw.indexOf(":\n")).matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),proof=audit.slice(end+5,i+1<ex.length?ex[i+1].index:audit.indexOf("#print axioms",end)).trim().replace(/\s+/g," ");
  ok("api/"+i+"/raw public audit literal",d.raw===raw&&d.raw===ob[d.name].raw&&H(raw).bytes===[223,3329][i]);
  for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])ok("api/"+i+"/"+k,A[k][ep]===(k.startsWith("raw")?raw:raw.trim())&&A[k][ep]===OA[k][ep]&&A[k][ep]===G[k][ep]);
  ok("api/"+i+"/nine exact caller arguments",args.length===9&&eq(args,A.argument_order[ep])&&A.explicit_argument_counts[ep]===9&&proof==="exact "+ep+" "+args.join(" "));
 }
 ok("numeric imported2",A.explicit_imported_types===2&&typeof A.explicit_imported_types==="number");
 for(const [name,body]of [["source",source],["audit",audit]])ok("diagnostic/"+name,eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.endpoints));
 ok("original genuine exact source",G.reviewed_commit===I.original_source.commit&&pin(old,G.source)&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false&&G.checks_passed===232&&G.checks_failed===0);
 ok("entire original parent extension literal",G.parent_type_frame.after===pubs[1].raw&&H(G.parent_type_frame.before).bytes===3319&&H(G.parent_type_frame.after).bytes===3329);
 ok("SAME selector row/clock",by.actual196_ten_four_seventeen_one_low_second_frontier.proof.includes("((((k-1)-1)-1)-1) (W-1) s")&&by.actual196_ten_four_seventeen_one_low_second_frontier.proof.includes("hcanS (by omega) hs.1"));
 ok("unchanged actual3NG proof",by.actual196_ten_thirteen_seven_nine_impossible.proof===ob.actual196_ten_thirteen_seven_nine_impossible.proof);
 for(const key of ["review_task30","review_task39"]){const r=JSON.parse(B[key]);ok("dependency/"+key,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false);}
 ok("actual current commit/tree",I.metadata.core.sha===I.reviewed_commit&&I.metadata.core.tree.sha===I.source_tree);
 for(const [name,p]of [["TenThirteenSevenNineReturnObstruction.lean.txt",I.source_origin],["ImportedAudit.lean.txt",I.audit_origin]]){const row=I.metadata.pair.tree.find(x=>x.path===name);ok("actual leaf/"+name,!!row&&row.sha===p.git_blob&&row.size===p.bytes&&row.type==="blob"&&row.mode==="100644");}
 return{schema:"p196-task41-four-frame-independent-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,full_types:2,raw_type_bytes:[223,3329],callers:[9,9],old_suites_replayed:0,scalar_enumerations:0,lean_processes:0};
}