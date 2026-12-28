function checkLowFourth(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=I.source,a=I.audit,A=I.api,D=I.delta,ep=A.endpoints[0],short=ep.slice(ep.lastIndexOf(".")+1);
 const ds=t=>[...t.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>({name:m[1],at:m.index}));
 const block=(t,n)=>{const q=ds(t),j=q.findIndex(x=>x.name===n);if(j<0)throw Error("missing "+n);let end=j+1<q.length?q[j+1].at:t.length;for(const sep of ["\n/--","\n#print axioms"]){const at=t.indexOf(sep,q[j].at);if(at>=0&&at<end)end=at;}return t.slice(q[j].at,end).trimEnd()+"\n";};
 ck("actual_source_core",I.actual_core.sha==="5364988b900c3eb40db4aa688ae0af0eee095ad7"&&I.actual_core.tree.sha==="df2095b28f3c58f4945eb301131ff3f77916b59d");
 ck("source_hash",eq(H(s),D.source));ck("audit_hash",eq(H(a),D.audit));
 ck("donor_hash",eq(H(I.donor),{bytes:D.donor.bytes,sha256:D.donor.sha256,git_blob:D.donor.git_blob}));
 ck("two_accepted_imports",eq(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),I.dependencies.dependencies.map(x=>x.module))&&I.dependencies.dependencies.length===2);
 ck("no_proof_escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|implemented_by|#eval/.test(s+a));
 ck("34_declarations",ds(s).length===34);
 ck("27_literal_helpers",D.literal_utilities.length===27);
 for(const r of D.literal_utilities)ck("literal_helper:"+r.name,block(s,r.name)===block(I.donor,r.name)&&eq(H(block(s,r.name)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 for(const r of D.changed_declarations){let after=r.after;for(const [old,n]of Object.entries(D.rename_map))after=after.replaceAll(old,n);ck("exact_adapted_declaration:"+r.new_name,block(s,r.new_name)===after);}
 ck("one_public_endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>A.module+"."+m[1]),A.endpoints)&&A.endpoints.length===1);
 const start=s.indexOf("theorem "+short)+("theorem "+short).length,raw=s.slice(start,s.indexOf(":= by",start));
 const st=a.indexOf("example")+7,araw=a.slice(st,a.indexOf(":= by",st));
 ck("complete_source_raw_type",raw===A.raw_public_types[ep]&&raw.trim()===A.full_public_types[ep]);
 ck("complete_audit_raw_type",araw===A.raw_expanded_types[ep]&&araw.trim()===A.full_expanded_types[ep]&&araw===raw);
 ck("explicit_13_callers",A.explicit_argument_counts[ep]===13&&A.argument_order[ep].length===13&&a.includes("    "+A.argument_order[ep].join(" ")+"\n"));
 ck("audit_one_example",(a.match(/^example\b/gm)||[]).length===1&&A.explicit_imported_types===1);
 ck("source_axiom_endpoint",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[short]));
 ck("audit_axiom_endpoint",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
 ck("three_same_clock_predecessors",(block(s,short).match(/actual_predecessor/g)||[]).length===3&&block(s,short).includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
 ck("existing_actual_fourth_bounds",block(s,short).includes("actual196_one_six_thirteen_fourth_ge_seven")&&block(s,short).includes("actual196_one_six_fourteen_fourth_ge_eight"));
 ck("new_scalar_evidence_saved_once",I.scalar.case_count===12&&I.scalar.state_count===912&&I.scalar.satisfying_assignments===11&&I.scalar.counterexamples.length===0);
 ck("native_pending",I.status.status==="SOURCE_ONLY_UNCOMPILED"&&I.status.native_acceptance===false);
 return C;
}
module.exports={checkLowFourth};
