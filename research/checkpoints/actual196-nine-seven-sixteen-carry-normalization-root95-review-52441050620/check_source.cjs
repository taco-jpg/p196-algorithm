"use strict";
function delimiters(s){
 const pairs={"(":")","[":"]","{":"}"},closing=new Set(Object.values(pairs)),stack=[],errors=[];
 let line=false,block=0,str=false,escape=false;
 for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;continue;}
  if(block){if(c==="/"&&n==="-"){block++;i++;}else if(c==="-"&&n==="/"){block--;i++;}continue;}
  if(str){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c==='"')str=false;continue;}
  if(c==="-"&&n==="-"){line=true;i++;continue;}if(c==="/"&&n==="-"){block=1;i++;continue;}if(c==='"'){str=true;continue;}
  if(pairs[c])stack.push({c,i});else if(closing.has(c)){const t=stack.pop();if(!t||pairs[t.c]!==c)errors.push({i,c,top:t||null});}
 }
 return{balanced:!stack.length&&!errors.length&&!block&&!str,unclosed:stack,errors,block,str};
}
function declarations(s){const matches=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return matches.map((m,i)=>{const end=i+1<matches.length?matches[i+1].index:s.length,raw=s.slice(m.index,end),at=raw.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw,body:raw.slice(at),header:raw.slice(0,at)};});}
function verify(X,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=X.files,B=JSON.parse(F["ACTUAL_SOURCE_BINDING.json"]),A=JSON.parse(F["API_BINDINGS.json"]),I=JSON.parse(F["TYPE_INVENTORY.json"]),D=JSON.parse(F["REPAIR_DELTA.json"]),O=JSON.parse(F["ORIGINAL_AUTHORITY.json"]),E=JSON.parse(F["MEASURED_FAILURE_BINDING.json"]),M=X.metadata;
 const src=F["sources/NineSevenSixteenLargeFourthReturnFrontier.lean.txt"],aud=F["sources/ImportedAudit.lean.txt"],old=X.prior.source,R=JSON.parse(X.prior.result),T=JSON.parse(X.prior.types).modules[3];
 check("current_source",M.core.sha==="9d64a81658785b81838a685f84db20a6736a9f29"&&M.core.tree.sha===B.source_tree&&B.source_commit===M.core.sha);
 check("source_parent_actual_result",eq(M.core.parents.map(p=>p.sha),["5c1333bf249dd87d08f18a2360d6975eeb05eecf"]));
 check("actual_binding",M.binding.sha==="84ae5370afec3710aa3c74f7d41180526a85c13a"&&eq(M.binding.parents.map(p=>p.sha),[M.core.sha]));
 check("source_subtree",M.core_path.leaf.sha===B.source_subtree&&M.core_tree.sha===B.source_subtree&&M.core_tree.truncated===false);
 check("binding_subtree",M.binding_path.leaf.sha===M.binding_tree.sha&&M.binding_tree.truncated===false);
 check("author_final",M.final.sha==="020b565ae2e6dd29f762e0128757b18d7500016e"&&M.final.tree.sha==="f63ce38c472fc10f99a562db144c9d38496ed3b5"&&M.final_path.leaf.sha==="7ac4161e1b0805594e19c88ecdbf7b12a345eb1f"&&M.final_tree.truncated===false);
 for(const[n,s]of Object.entries(F)){const p=H(s),l=M.binding_tree.tree.find(l=>l.path===n),f=M.final_tree.tree.find(l=>l.path===n);check("bound_actual_leaf:"+n,!!l&&l.sha===p.git_blob&&l.size===p.bytes);check("final_literal_leaf:"+n,!!f&&f.sha===p.git_blob&&f.size===p.bytes);if(!["API_BINDINGS.json","ACTUAL_SOURCE_BINDING.json"].includes(n)){const c=M.core_tree.tree.find(l=>l.path===n);check("core_actual_leaf:"+n,!!c&&c.sha===p.git_blob&&c.size===p.bytes);}}
 check("source_complete_pin",eq(H(src),pin(A.source))&&eq(H(src),pin(B.source))&&eq(H(src),pin(D.after)));
 check("old_source_complete_pin",eq(H(old),pin(O.source))&&eq(H(old),pin(D.before)));
 check("audit_original_literal",aud===X.prior.audit&&eq(H(aud),pin(A.audit))&&eq(H(aud),pin(O.audit)));
 check("source_and_audit_origins",A.source_origin===M.core.sha&&A.source_origin_commit===M.core.sha&&A.audit_origin==="9244e4e053155b33583a17e88ae325a8bb634ffc"&&A.audit_origin_commit===A.audit_origin);
 check("exact_new_bytes",H(src).bytes===30560&&H(aud).bytes===6004&&H(src).bytes-H(old).bytes===71);
 check("one_frame_only",D.frames.length===1&&D.byte_delta===71&&D.changed_declaration==="two_six_eighteen_profile");
 const f=D.frames[0];check("exact_insertion_text",f.before===""&&f.after==="  change carry p 4 = 0 at hl4\n  change carry p (L-4) = (17+w)%2 at hh4\n");
 check("complete_forward",old.slice(0,f.at)+f.after+old.slice(f.at)===src);check("complete_inverse",src.slice(0,f.at)+src.slice(f.at+f.after.length)===old);
 const a=declarations(old),b=declarations(src);check("30declaration_order",a.length===30&&b.length===30&&eq(a.map(d=>[d.name,d.kind,d.private]),b.map(d=>[d.name,d.kind,d.private])));
 for(let i=0;i<a.length;i++){check("literal_header:"+a[i].name,a[i].header===b[i].header);if(a[i].name!=="two_six_eighteen_profile")check("literal_declaration:"+a[i].name,a[i].raw===b[i].raw);if(!a[i].private)check("literal_public_proof:"+a[i].name,a[i].body===b[i].body);}
 check("source_balanced",delimiters(src).balanced);check("audit_balanced",delimiters(aud).balanced);
 const pub=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:A.module+"."+m[1],raw:src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length))})),ex=[...aud.matchAll(/^example\b/gm)].map(m=>aud.slice(m.index+m[0].length,aud.indexOf(":=",m.index+m[0].length)));
 check("two_endpoint_order",eq(pub.map(p=>p.name),A.endpoints)&&pub.length===2&&ex.length===2);check("complete_raw1364_3731",eq(pub.map(p=>H(p.raw).bytes),[1364,3731]));
 for(let i=0;i<pub.length;i++){const p=pub[i];check("balanced_public:"+i,delimiters(p.raw).balanced);check("balanced_audit_type:"+i,delimiters(ex[i]).balanced);check("complete_type_equality:"+i,p.raw.trim()===ex[i].trim());for(const[label,q]of [["currentAPI",A],["coreInventory",I],["originalTypes",T]]){check(label+"_raw_public:"+i,q.raw_public_types[p.name]===p.raw);check(label+"_raw_expanded:"+i,q.raw_expanded_types[p.name]===ex[i]);check(label+"_public:"+i,q.full_public_types[p.name]===p.raw.trim());check(label+"_expanded:"+i,q.full_expanded_types[p.name]===ex[i].trim());check(label+"_11callers:"+i,q.explicit_argument_counts[p.name]===11&&eq(q.argument_order[p.name],["k","W","d","w","hcanon","hW","hw","h0","h1","h2","h3"]));}
 check("exact_audit_call:"+i,aud.includes("exact "+p.name+" k W d w hcanon hW hw h0 h1 h2 h3"));check("same_prints:"+i,src.split("#print axioms "+p.name).length===2&&aud.split("#print axioms "+p.name).length===2);}
 check("same_only_import",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming"]));
 check("whole_saved_result_pin",eq(H(X.prior.result),pin(E.result_origin)));check("whole_saved_diagnostic_pin",eq(H(X.prior.diagnostic),pin(E.diagnostic_origin))&&X.prior.diagnostic===E.diagnostic_text);
 check("authentic_result_identity",eq(R.identity,E.identity)&&R.transcript_valid===true&&R.checks_failed===0&&R.checks_passed===408);
 check("failed_fourth_not_accepted",eq(R.partition.failed,[A.module])&&!R.verified_accepted_modules.includes(A.module)&&eq(R.failed_stages,["04-compile"]));
 check("nine_prior_PASS",R.stages.filter(s=>s.status==="PASS").length===9&&R.accepted_endpoint_count===5);
 check("specific_measured_failures",eq(E.exact_failure_lines,[409,411,418])&&E.exact_failure_lines.every(n=>X.prior.diagnostic.includes(".lean:"+n+":")));
 check("failed_sorryAx_diagnostic_only",R.failed_stage_axiom_diagnostics.some(d=>d.contains_unapproved_axioms===true&&d.accepted===false)&&E.reacquired_original===false&&E.parser_reexecuted===false&&E.native_reexecuted===false);
 const clean=(src+"\n"+aud).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");for(const t of ["sorry","admit","native_decide","unsafe","implemented_by","extern"])check("no_"+t,!new RegExp("\\b"+t+"\\b").test(clean));
 check("no_new_axiom",!/^\s*(axiom|constant|opaque)\b/m.test(clean));check("native_pending",B.status==="SOURCE_ONLY_UNCOMPILED"&&B.native_acceptance===false);
 return{schema:"p196-root95-measured-nine-seven-sixteen-repair-review-v1",passed:rows.filter(q=>q.pass).length,failed:rows.filter(q=>!q.pass).length,checks:rows,qualification:"Exact local definition-normalization source/API review; no native acceptance or original/parser replay."};
}
module.exports={verify,delimiters};
