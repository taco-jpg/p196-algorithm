function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReview(I,H){
  const checks=[],by=new Map(I.references.map(r=>[r.alias,r])),txt=k=>{if(!by.has(k))throw Error(k);return by.get(k).text;},obj=k=>JSON.parse(txt(k));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(group,id,pass)=>checks.push({group,id,pass:!!pass});
  for(const r of I.references)ck("whole-inputs",r.alias,eq(H(r.text),r.pin));
  const S=txt("source"),B=txt("before"),A=txt("original-audit"),D=declarations(S),O=declarations(B),E=auditExamples(A),delta=obj("REPAIR_DELTA.json"),G=obj("baseline-genuine"),T=obj("FULL_PUBLIC_TYPES.json"),F=obj("NATIVE_FAILURE_BINDING.json"),status=obj("SOURCE_STATUS.json"),f=delta.frames[0],meta=obj("core-meta"),api=obj("current-api");
  ck("delta","single exact frame",delta.frames.length===1&&f.before==="  · simp only [hg]\n"&&f.after==="  · simp only [hg,a,b,c,t]\n"&&f.count===1);
  ck("delta","whole forward",B.split(f.before).length===2&&B.replace(f.before,f.after)===S);
  ck("delta","whole inverse",S.split(f.after).length===2&&S.replace(f.after,f.before)===B);
  ck("delta","eight-byte increase",H(S).bytes===22200&&H(B).bytes===22192&&H(S).bytes-H(B).bytes===8&&delta.byte_delta===8);
  ck("delta","current and previous pins",eq(H(S),delta.after_source_pin)&&delta.before_source.sha256===H(B).sha256&&delta.before_source.git_blob===H(B).git_blob);
  ck("delta","23 complete declarations",Object.keys(D).length===23&&eq(Object.keys(D),Object.keys(O)));
  let equal=0;
  for(const n of Object.keys(D)){
    ck("declarations",n+":header",D[n].body.split(":= by")[0]===O[n].body.split(":= by")[0]);
    if(n!==f.private_declaration){ck("declarations",n+":whole body",D[n].body===O[n].body);equal++;}
  }
  ck("declarations","22 unchanged declarations",equal===22&&delta.whole_declarations_unchanged===22);
  const changed=D.one_five_seven_twelve_growing_profile.body;
  ck("new-proof","exact private inverse",changed.replace(f.after.trimEnd(),f.before.trimEnd())===O.one_five_seven_twelve_growing_profile.body);
  for(const [n,i] of [["a",1],["b",2],["c",3],["t",4]])ck("new-proof","literal let "+n,changed.includes("let "+n+" := carry p (L-"+i+")"));
  ck("new-proof","same high vector",changed.includes("[carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =\n        [1,a,b,c,t]"));
  ck("new-proof","growth equality retained",changed.includes("have hg : carry p L = 1"));
  ck("new-proof","definitional unfolding only",changed.endsWith("  · simp only [hg,a,b,c,t]"));
  ck("new-proof","all residual guards",changed.includes("b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t)"));
  ck("new-proof","low vector retained",changed.includes("[0,1,a,b,c]"));
  for(const kind of ["import","set_option","#print axioms"])ck("source",kind+":literal",eq(S.split("\n").filter(l=>l.startsWith(kind+" ")),B.split("\n").filter(l=>l.startsWith(kind+" "))));
  ck("source","no holes or tactic workaround",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S));
  const eps=Object.values(D).filter(x=>!x.private).map(x=>I.module+"."+x.name);
  ck("API","three exact endpoints",eq(eps,G.endpoints)&&eq(eps,T.endpoints)&&eq(eps,api.endpoints)&&E.length===3);
  for(let i=0;i<eps.length;i++){
    const fq=eps[i],n=fq.split(".").at(-1),raw=rawType(D[n]),args=explicitArgs(raw);
    ck("API",n+":public proof literal",D[n].body===O[n].body);
    ck("API",n+":raw baseline",raw===rawType(O[n]));
    ck("API",n+":whole original audit",E[i].raw===raw&&E[i].call===fq+" "+args.join(" "));
    for(const m of ["full_public_types","full_expanded_types"])ck("API",n+":"+m,G[m][fq]===raw.trim()&&T[m][fq]===raw.trim()&&api[m][fq]===raw.trim());
    for(const m of ["raw_public_types","raw_expanded_types"])ck("API",n+":"+m,G[m][fq]===raw&&T[m][fq]===raw&&api[m][fq]===raw);
    ck("API",n+":nine exact callers",args.length===9&&eq(args,G.argument_order[fq])&&eq(args,api.argument_order[fq])&&T.explicit_argument_counts[fq]===9&&api.explicit_argument_counts[fq]===9);
  }
  ck("API","raw bytes947/1165/1902",eq(eps.map(fq=>H(rawType(D[fq.split(".").at(-1)])).bytes),[947,1165,1902]));
  ck("API","numeric count3",T.explicit_imported_types===3&&api.explicit_imported_types===3);
  ck("audit","current copy exactly original",txt("audit-copy")===A);
  ck("audit","original authority literal",eq(delta.original_audit,I.audit_origin)&&G.audit.commit===I.audit_origin.commit&&G.audit.path===I.audit_origin.path);
  ck("audit","original byte pin",H(A).git_blob===I.audit_origin.git_blob&&H(A).sha256===I.audit_origin.sha256&&H(A).bytes===5091);
  ck("baseline","same prior source",G.source.commit===delta.before_source.commit&&G.source.path===delta.before_source.path&&G.source.sha256===H(B).sha256);
  ck("baseline","historical genuine source-only",G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);
  ck("baseline","no prior-suite replay",Object.values(I.operations).every(v=>v===0));
  ck("actual-origin","exact current commit/tree",meta.sha===I.source_core&&meta.tree.sha===I.source_tree&&meta.parents.length===1);
  const dirs=[...obj("core-dir"),...obj("sources-dir")];
  for(const [alias,file] of [["source","sources/TwoTenFifteenFourReturnFrontier.lean.txt"],["audit-copy","sources/ImportedAudit.lean.txt"],...["FULL_PUBLIC_TYPES.json","NATIVE_FAILURE_BINDING.json","REPAIR_DELTA.json","SOURCE_STATUS.json"].map(n=>[n,n])]){
    const row=dirs.find(r=>r.path===I.source_prefix+"/"+file),pin=H(txt(alias));
    ck("actual-origin",file,row&&row.type==="file"&&row.sha===pin.git_blob&&row.size===pin.bytes);
  }
  const diff=obj("core-diff");
  ck("actual-origin","six source ADD",diff.files.length===6&&diff.files.every(r=>r.status==="added"));
  ck("actual-origin","bound source string",api.source_origin===I.source_core&&api.source_origin_commit===I.source_core&&api.source_origin_path===I.source_path&&api.source_sha256===H(S).sha256&&api.source_git_blob===H(S).git_blob);
  ck("actual-origin","bound original audit string",api.audit_origin===I.audit_origin.commit&&api.audit_origin_path===I.audit_origin.path&&api.audit_sha256===H(A).sha256&&api.audit_git_blob===H(A).git_blob);
  ck("actual-origin","author final actual",obj("author-final-meta").sha===I.author_final&&obj("author-final-meta").tree.sha===I.author_final_tree);
  ck("failure-binding","reported exact run",F.run_id===52337477934&&F.failed_source_line===365&&F.failed_module===I.module&&F.failed_stage==="compile");
  ck("failure-binding","reported residual goal",F.reported_remaining_goal==="[1,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [1,a,b,c,t]");
  ck("failure-binding","no original acquisition or parse",F.original_body_acquired_by_this_lane===false&&F.original_parser_invocations_by_this_lane===0&&F.parser_result_independently_consumed===false);
  ck("scope","current native pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&delta.native_acceptance===false&&T.native_acceptance===false);
  ck("actual-origin","author final source literal",txt("author-final-source")===S);
  ck("actual-origin","author final audit literal",txt("author-final-audit")===A);
  const groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
  return {schema:"p196-fourth-four-reflected-carry-independent-checks-v1",source_core:I.source_core,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,groups,checks,whole_reference_count:I.references.length,whole_reference_bytes:I.references.reduce((n,r)=>n+r.pin.bytes,0),old_review_executions:0,author_checker_executions:0,scalar_executions:0,native_processes:0,original_requests:0,parser_invocations:0};
}
