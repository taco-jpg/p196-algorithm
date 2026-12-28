function checkTask33Repair(B,I,H){
 const rows=[],add=(id,ok,detail)=>rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 for(const[k,r]of Object.entries(I.references))add("whole-input/"+k,typeof B[k]==="string"&&eq(H(B[k]),pin(r)));
 const D=JSON.parse(B.repair_delta),S=JSON.parse(B.status),R=JSON.parse(B.historical_review),Q=JSON.parse(B.recovery),N=JSON.parse(B.result);
 const old=B.baseline_source,cur=B.current_source;
 add("exact-two-frames",D.frames.length===2&&D.frame_count===2);
 let forward=old;for(const f of D.frames){add("before-occurrence/"+f.id,forward.split(f.before).length-1===1);add("before-pin/"+f.id,eq(H(f.before),f.before_pin));add("after-pin/"+f.id,eq(H(f.after),f.after_pin));forward=forward.replace(f.before,f.after);}
 add("whole-forward",forward===cur);
 let reverse=cur;for(const f of [...D.frames].reverse()){add("after-occurrence/"+f.id,reverse.split(f.after).length-1===1);reverse=reverse.replace(f.after,f.before);}
 add("whole-inverse",reverse===old);
 add("source-byte-delta",H(cur).bytes-H(old).bytes===319&&D.byte_delta===319);
 add("source-current-pin",eq(H(cur),pin(D.current_source)));
 add("source-baseline-pin",eq(H(old),pin(D.baseline_source)));
 add("original-audit-authority",eq(D.original_audit,I.original_audit_authority));
 add("audit-literal",B.audit_copy===B.original_audit);
 add("audit-current-copy-pin",eq(H(B.audit_copy),pin(D.audit_copy)));
 const decl=s=>{const a=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];return a.map((m,i)=>{const end=i+1<a.length?a[i+1].index:s.indexOf("\nend ",m.index),text=s.slice(m.index,end);return{name:m[3],private:!!m[1],kind:m[2],text,header:text.slice(0,text.indexOf(":="))};});};
 const A=decl(old),C=decl(cur),changed=D.frames.map(x=>x.declaration);
 add("26-declarations",A.length===26&&C.length===26);
 add("22-private-four-public",C.filter(x=>x.private).length===22&&C.filter(x=>!x.private).length===4);
 const literal=[];for(let k=0;k<A.length;k++){const a=A[k],c=C[k];add("declaration-identity/"+a.name,c.name===a.name&&c.private===a.private&&c.kind===a.kind);add("header-literal/"+a.name,c.header===a.header);add("body-frame-boundary/"+a.name,changed.includes(a.name)?c.text!==a.text:c.text===a.text);if(c.text===a.text)literal.push(a.name);}
 add("24-whole-declarations-literal",literal.length===24);
 const args=t=>{let p=0,out=[];while(/\s/.test(t[p]||"")&&p<t.length)p++;while(t[p]==="("){let start=++p,depth=1;while(p<t.length&&depth){if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}if(depth)throw Error("binder imbalance");let inside=t.slice(start,p-1),colon=inside.indexOf(":");if(colon<0)throw Error("binder type");out.push(...inside.slice(0,colon).trim().split(/\s+/));while(/\s/.test(t[p]||"")&&p<t.length)p++;}if(t[p]!==":")throw Error("result separator");return out;};
 const auditMatches=[...B.audit_copy.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)\n/gm)];
 add("four-full-audit-examples",auditMatches.length===4);
 const publicMap={},auditMap={},callerMap={};
 for(let k=0;k<I.endpoints.length;k++){
  const e=I.endpoints[k],n=e.split(".").at(-1),d=C.find(x=>x.name===n);
  const raw=d.header.slice(("theorem "+n).length),rawAudit=auditMatches[k]?.[1],call=auditMatches[k]?.[2].split(/\s+/);
  publicMap[e]=raw;auditMap[e]=rawAudit;callerMap[e]=args(raw);
  add("raw-public/"+n,raw===R.raw_public_types[e]&&raw===D.raw_public_types[e]);
  add("raw-audit/"+n,rawAudit===R.raw_expanded_types[e]&&rawAudit===D.raw_expanded_types[e]);
  add("whole-public-audit-equality/"+n,raw===rawAudit);
  add("trimmed-public/"+n,raw.trim()===R.full_public_types[e]&&raw.trim()===D.full_public_types[e]);
  add("trimmed-audit/"+n,rawAudit.trim()===R.full_expanded_types[e]&&rawAudit.trim()===D.full_expanded_types[e]);
  add("raw-byte-length/"+n,H(raw).bytes===I.raw_type_bytes[k]);
  add("public-caller-vector/"+n,eq(callerMap[e],D.argument_order[e])&&eq(callerMap[e],R.argument_order[e]));
  add("audit-caller-vector/"+n,call[0]===e&&eq(call.slice(1),callerMap[e]));
  add("caller-count/"+n,callerMap[e].length===I.argument_counts[k]&&D.explicit_argument_counts[e]===I.argument_counts[k]);
  add("public-declaration-literal/"+n,d.text===A.find(x=>x.name===n).text);
 }
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x));
 add("imports-literal",eq(lines(cur,/^import /),lines(old,/^import /)));
 add("exact-four-imports",lines(cur,/^import /).length===4);
 add("options-literal",eq(lines(cur,/^set_option /),lines(old,/^set_option /)));
 add("strict-auto-implicit",cur.includes("set_option autoImplicit false"));
 add("strict-async",cur.includes("set_option Elab.async false"));
 add("source-print-commands-literal",eq(lines(cur,/^#print axioms /),lines(old,/^#print axioms /)));
 add("source-four-print-commands",eq(lines(cur,/^#print axioms /).map(x=>x.slice(14)),I.endpoints));
 add("audit-four-print-commands",eq(lines(B.audit_copy,/^#print axioms /).map(x=>x.slice(14)),I.endpoints));
 add("no-admission-bypass",!/\b(sorry|admit|native_decide|unsafe)\b/.test(cur));
 const growing=C.find(x=>x.name===changed[0]).text,cell=C.find(x=>x.name===changed[1]).text;
 add("let-b-preserved",growing.includes("let b := carry p (L-2)"));
 add("three-original-let-bits-preserved",["a","b","c"].every((x,k)=>growing.includes("let "+x+" := carry p (L-"+(k+1)+")")));
 add("no-let-bound-rfl-substitution",!growing.includes("rcases hb01 with rfl"));
 add("two-named-equality-branches",growing.includes("rcases hb01 with hbZero | hbOne\n    · rw [hbZero]\n      omega\n    · rw [hbOne]\n      omega"));
 add("same-residue-lower-bound",growing.includes("have hr : 6 ≤ (7+9*b+c)%10 := by"));
 add("same-upper-bit-bound",growing.includes("have hcb : c ≤ 1 := carry_bounded"));
 add("value-derived-first",cell.includes("have hp1 : p 1 = 13 := by omega"));
 add("original-quotient-normalization",cell.includes("have hl2 : carry p 2 = 1 := by\n      simpa only [hp1,Nat.reduceAdd,Nat.reduceDiv] using hl"));
 add("exact-emission-normalization",cell.includes("have he' : 26 + 1 = 26 + carry p (L-2) := by\n      simpa only [hp1,Nat.reduceAdd,hl2,Nat.reduceMul] using he"));
 add("high-carry-exact-cancellation",cell.includes("exact ⟨hp1,hl2,(Nat.add_left_cancel he').symm⟩"));
 add("old-three-independent-omega-goals-removed",!cell.includes("refine ⟨?_,?_,?_⟩ <;> omega"));
 const scalar=C.find(x=>x.name==="five_seven_nine_third_scalar"),selector=C.find(x=>x.name==="actual196_one_six_fourteen_eight_impossible");
 add("scalar-rfl-binders-ordinary",scalar.header.includes("(x a b c : Nat)")&&!/\blet [abc]\b/.test(scalar.text));
 add("selector-rfl-binder-ordinary",selector.text.includes("obtain ⟨hW6,_hk,_hless,p,a,ha,")&&!/\blet a\b/.test(selector.text));
 add("remaining-rfl-sites-exact",lines(cur,/\brcases .*with rfl/).length===2);
 add("no-subst-on-any-local-let",!/\bsubst\s+(?:a|b|c|q)\b/.test(cur));
 add("no-unavailable-by-contra",!/\bby_contra\b/.test(cur));
 add("measured-subst-error-bound",B.diagnostics.includes(":285:21: error: tactic 'subst' failed")&&B.diagnostics.includes("b : Nat := carry p (L - 2)"));
 add("measured-two-omega-errors-bound",(B.diagnostics.match(/:363:26: error: omega/g)||[]).length===2);
 add("measured-failed-source",Q.failed_source.source_origin_commit===I.references.baseline_source.commit&&eq(pin(Q.failed_source.source_bytes===undefined?{}:{bytes:Q.failed_source.source_bytes,sha256:Q.failed_source.source_sha256,git_blob:Q.failed_source.source_git_blob}),pin(I.references.baseline_source)));
 add("original-audit-bound",Q.failed_source.audit_origin_commit===I.original_audit_authority.commit&&Q.failed_source.audit_origin_path===I.original_audit_authority.path);
 add("saved-result-valid-partial",N.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&N.transcript_valid===true&&N.checks_failed===0);
 add("accepted-task32-only",eq(N.partition.accepted,["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"]));
 add("failed-task33-only",eq(N.partition.failed,[I.module]));
 add("no-new-acceptance",S.native_acceptance===false&&D.native_acceptance===false);
 add("no-compiler-claim",D.lean_parse_verified===false&&D.independent_review_pending===true);
 add("task32-no-rebuild",S.accepted_task32.rebuild_or_replay_allowed===false&&D.accepted_task32_rebuilt===false);
 for(const k of ["original_endpoint_requests","original_log_body_reads","parser_invocations","opaque_body_reads","arithmetic_census_executions","native_processes","workflow_actions","ref_mutations"])add("zero-action/"+k,D[k]===0);
 add("derived-diagnostic-disclosure",D.saved_derived_diagnostic_reads===1);
 add("actual-core-chain",I.metadata.core.sha===I.core&&I.metadata.core.tree.sha===I.core_tree&&I.metadata.core.parents.length===1&&I.metadata.core.parents[0].sha===I.parent);
 add("actual-retired-parent",I.metadata.parent.sha===I.parent&&I.metadata.parent.tree.sha===I.parent_tree);
 const expectedPaths=["REPAIR_DELTA.json","STATUS.json","sources/ImportedAudit.lean.txt","sources/OneSixFourteenEightReturnObstruction.lean.txt"].map(x=>I.prefix+"/"+x).sort();
 add("exact-four-additions",eq(I.metadata.core_diff.files.map(x=>x.filename).sort(),expectedPaths)&&I.metadata.core_diff.files.every(x=>x.status==="added"));
 for(const k of ["current_source","audit_copy","repair_delta","status"]){const r=I.references[k],leaf=I.metadata.core_diff.files.find(x=>x.filename===r.path);add("actual-core-leaf/"+k,leaf?.sha===r.git_blob);}
 return{schema:"p196-task33-measured-carry-repair-author-checks-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",author:I.author,source_commit:I.core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,complete_ordinary_references:Object.keys(I.references).length,declaration_count:C.length,unchanged_headers:26,unchanged_complete_declarations:literal,raw_public_types:publicMap,raw_expanded_types:auditMap,argument_order:callerMap,source_only:true,independent_review:false,original_endpoint_requests:0,original_log_body_reads:0,saved_derived_diagnostic_reads:1,parser_invocations:0,old_scalar_census_executions:0,native_processes:0};
}
