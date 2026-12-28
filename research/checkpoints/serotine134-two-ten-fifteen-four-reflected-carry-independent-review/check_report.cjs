function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReport(R,I,H){
 const rows=[],c=(id,pass)=>rows.push({id,pass:!!pass}),by=new Map(I.references.map(x=>[x.alias,x.text])),D=declarations(by.get("source")),E=auditExamples(by.get("original-audit"));
 c("schema",R.schema==="p196-independent-source-api-review-v1");c("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 c("independent",R.independent_review===true&&R.reviewer_agent!==R.source_author);
 c("pending",R.native_acceptance===false&&R.lean_compiler_invoked===false&&R.kernel_verified===false&&R.observed_axioms===null);
 for(const k of ["reviewed_commit","source_commit","source_origin_commit","source_origin"])c(k,typeof R[k]==="string"&&R[k]===I.source_core);
 for(const k of ["audit_origin_commit","audit_origin"])c(k,typeof R[k]==="string"&&R[k]===I.audit_origin.commit);
 for(const k of ["source_origin_path","source_path"])c(k,R[k]===I.source_path);
 for(const k of ["audit_origin_path","audit_path"])c(k,R[k]===I.audit_origin.path);
 for(const side of ["source","audit"]){const pin=H(by.get(side==="source"?"source":"original-audit"));c(side+":sha",R[side+"_sha256"]===pin.sha256);c(side+":blob",R[side+"_git_blob"]===pin.git_blob);c(side+":record",R[side].sha256===pin.sha256&&R[side].git_blob===pin.git_blob&&R[side].bytes===pin.bytes);}
 c("numeric imported3",R.explicit_imported_types===3&&R.full_type_count===3&&R.full_endpoint_count===3);
 c("representations",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.explicit_imported_types_representation==="numeric-count");
 c("three endpoints",R.endpoints.length===3);
 for(let i=0;i<R.endpoints.length;i++){const fq=R.endpoints[i],n=fq.split(".").at(-1),raw=rawType(D[n]),args=explicitArgs(raw);for(const m of ["full_public_types","full_expanded_types"])c(n+":"+m,R[m][fq]===raw.trim());for(const m of ["raw_public_types","raw_expanded_types"])c(n+":"+m,R[m][fq]===raw&&E[i].raw===raw);c(n+":callers",R.explicit_argument_counts[fq]===9&&JSON.stringify(R.argument_order[fq])===JSON.stringify(args)&&JSON.stringify(R.audit_callers[fq])===JSON.stringify({name:fq,args}));}
 c("zero failed",R.checks_failed===0&&R.blockers.length===0);
 c("source author attribution",R.source_author==="/root/v1_minimal_review"&&R.reviewer_participation.root_participation.includes("not counted as independent"));
 c("no replay",Object.values(R.operations).every(x=>x===0));
 return {schema:"p196-current-source-review-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
