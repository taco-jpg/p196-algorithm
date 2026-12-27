function verifyElevenTwelveSource(files,H){
 const source=files.source,audit=files.audit,parent=files.parent_source,parentAudit=files.parent_audit,B=JSON.parse(files.boundary),checks=[];
 const check=(name,passed)=>checks.push({name,passed:!!passed}),eq=(a,b)=>H.canon(a)===H.canon(b);
 check("source_identity",eq(H.fingerprint(source),B.source_identity));
 check("literal_audit_identity",eq(H.fingerprint(audit),B.audit_identity));
 check("parent_source_identity",eq(H.fingerprint(parent),B.parent_source.identity));
 check("parent_literal_audit_identity",eq(H.fingerprint(parentAudit),B.parent_audit.identity));
 check("exact_single_parent_import",source.match(/^import .+$/gm)?.join("\n")==="import "+B.parent_module);
 check("exact_audit_target_import",audit.match(/^import .+$/gm)?.join("\n")==="import "+B.module);
 check("complete_source_statement_present",source.includes(B.public_header+" := by\n"));
 check("complete_literal_audit_statement_present",audit.includes(B.literal_audit_header+" := by\n"));
 check("whole_parent_source_conclusion_retained",B.public_header.includes("    (\n"+B.source_old_conclusion+"\n    ) ∧\n"));
 check("whole_parent_literal_conclusion_retained",B.literal_audit_header.includes("    (\n"+B.audit_old_conclusion+"\n    ) ∧\n"));
 const parentPrefix=B.old_public_header.slice(0,B.old_public_header.indexOf(B.prefix_anchor)+B.prefix_anchor.length),nextPrefix=B.public_header.slice(0,B.public_header.indexOf(B.prefix_anchor)+B.prefix_anchor.length);
 check("original_binders_premises_five_implications_exact",nextPrefix===parentPrefix.replace("theorem "+B.parent_endpoint_name,"theorem "+B.endpoint_name));
 const ap=B.old_literal_audit_header.slice(0,B.old_literal_audit_header.indexOf(B.prefix_anchor)+B.prefix_anchor.length);
 check("literal_original_boundary_exact",B.literal_audit_header.startsWith(ap));
 const decls=[...source.matchAll(/^(?:private\s+)?(?:def|theorem|lemma|structure)\s+([^\s(:]+)/gm)].map(x=>({name:x[1],start:x.index}));
 for(const copy of B.copy_ledger){const i=decls.findIndex(x=>x.name===copy.name);const body=source.slice(decls[i].start,decls[i+1].start);check("literal_private_copy:"+copy.name,body===parent.slice(copy.source_start,copy.source_end)&&eq(H.fingerprint(body),{bytes:copy.bytes,sha256:copy.sha256,git_blob_sha1:copy.git_blob_sha1,mode:copy.mode}));}
 check("one_full_public_endpoint",(source.match(/^theorem /gm)||[]).length===1&&source.includes("theorem "+B.endpoint_name+"\n"));
 check("fourteen_private_theorems",(source.match(/^private theorem /gm)||[]).length===14);
 check("no_untrusted_proof_escape",!(/\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^axiom\s/m.test(source+"\n"+audit)));
 check("literal_full_endpoint_application",audit.includes("exact "+B.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 const rows=[];
 for(let x=2;x<=11;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
   const v=(x+1)%10+(x+a)%10,w=v%10+(v+b)%10,q=w%10+(w+c)%10;
   if(Math.floor((x+a)/10)===0&&Math.floor((v+b)/10)===1&&Math.floor((w+c)/10)===1&&![0,4,5,9,13,14].includes(q))rows.push([x,v,w,q,a,b,c]);
 }
 check("ten_row_scalar_exhaustion",eq(rows,B.rows)&&rows.length===10);
 let count=0,fail=0;
 for(const q of [0,4,5,9,13,14])for(let qh=0;qh<=1;qh++)for(let bh=0;bh<=1;bh++)for(let ch=0;ch<=1;ch++){
   const b=(q+1)%10+(12+Math.floor((q+qh)/10))%10,c=(b+1)%10+(b+bh)%10,d=c%10+(c+ch)%10;count++;if(d<=9)fail++;
 }
 check("six_future_exclusions_all48_local_ports",count===48&&fail===0);
 check("source_only_boundary",B.native_acceptance===false&&B.compiled===false&&B.original_binders===17&&B.original_premises===14&&B.conclusion_implications===5&&B.additional_public_premises===0);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_ELEVEN_TWELVE_SOURCE_DATA":"PASS_ELEVEN_TWELVE_SOURCE_DATA",check_count:checks.length,failed,checks,scalar_rows:rows,future_ports_checked:count,original_binders:17,original_premises:14,conclusion_implications:5,additional_public_premises:0,Lean_executions:0,native_acceptance:false,qualification:"Finite local equations and source/boundary provenance only. The Lean source, imports, full type audit, and kernel replay still require actual compilation and independent review."};
}
