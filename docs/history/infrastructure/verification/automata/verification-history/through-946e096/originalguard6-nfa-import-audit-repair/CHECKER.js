function verify(ctx,H){
 const checks=[];const need=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const name of ["old","current","source","proof_receipt","proof_stdout","rejected_type_receipt","rejected_type_stdout"])need("full raw pin "+name,eq(H.textPin(ctx[name].raw),ctx[name].pin));
 need("complete inverse",ctx.current.raw.replace("noncomputable section\n\n","").replace(/\nend\n$/,"")===ctx.old.raw);
 need("single noncomputable section",(ctx.current.raw.match(/^noncomputable section$/gm)||[]).length===1);
 need("27 complete public types",ctx.rows.length===27);
 for(const n of ["old","current"])need("27 examples "+n,(ctx[n].raw.match(/^example\s*:/gm)||[]).length===27);
 for(const row of ctx.rows){
  need("old complete example "+row.name,ctx.old.raw.includes(row.example));
  need("new complete example "+row.name,ctx.current.raw.includes(row.example));
  need("source declaration header "+row.name,ctx.source.raw.includes(row.full_type));
 }
 const audit=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 need("seven ordered audits",audit(ctx.old.raw).length===7&&eq(audit(ctx.old.raw),audit(ctx.current.raw)));
 need("qualified source audit order",eq(audit(ctx.source.raw).map(n=>"P196.OriginalForwardImage."+n),audit(ctx.current.raw)));
 need("import unchanged",eq(ctx.old.raw.match(/^import .+$/gm),ctx.current.raw.match(/^import .+$/gm)));
 need("options unchanged",eq(ctx.old.raw.match(/^set_option .+$/gm),ctx.current.raw.match(/^set_option .+$/gm)));
 const old=JSON.parse(ctx.rejected_type_receipt.raw),p=JSON.parse(ctx.proof_receipt.raw);
 need("original imported audit REJECTED",old.status==="REJECTED"&&old.exit_code===1&&old.public_type_count===27);
 need("original driver receipt",eq(old.source,ctx.old.pin));
 need("original type streams",eq(old.stdout,ctx.rejected_type_stdout.pin)&&old.stderr.bytes===0);
 need("original proof PASS",p.status==="PASS"&&p.exit_code===0&&p.original_invocations===1);
 need("proof no dependency call",p.dependency_cache_compiler_invocations===0);
 need("proof source",eq(p.source,ctx.source.pin));
 need("quarantined exact object",p.candidate_object.git_blob==="f61e716a7151fae22bf64666023254f5606672d4"&&p.candidate_object.bytes===293552&&p.candidate_object.sha256==="8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d");
 need("proof stream",p.stdout.bytes===ctx.proof_stdout.pin.bytes&&p.stdout.sha256===ctx.proof_stdout.pin.sha256&&p.stderr.bytes===0);
 need("proof audit order",eq(p.printed_axioms.map(x=>x.declaration),audit(ctx.current.raw)));
 need("permitted axioms",p.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 const errors=[...ctx.rejected_type_stdout.raw.matchAll(/:(\d+):0: error: failed to compile definition, consider marking it as 'noncomputable' because it depends on '([^']+)'/g)];
 const names=["startMask","move","runMask","maskStates","encodeMask","decodeMask","determinize"];
 need("seven exact diagnostics",errors.length===7&&(ctx.rejected_type_stdout.raw.match(/: error:/g)||[]).length===7);
 need("exact diagnostic lines",eq(errors.map(x=>Number(x[1])),[51,54,58,77,83,86,92]));
 for(let i=0;i<7;i++){
  need("measured target "+names[i],errors[i][2]==="P196.OriginalForwardImage.NFA."+names[i]);
  need("noncomputable source "+names[i],ctx.source.raw.includes("noncomputable def "+names[i]+" "));
 }
 need("limits unchanged",eq(p.limits,old.limits)&&p.limits.address_space_bytes===6442450944&&p.limits.timeout_seconds===1200&&p.limits.jobs===1);
 return {schema:"P196_ORIGINALGUARD6_AUDIT_DRIVER_AUTHOR_CHECKS_V1",status:"STATIC_CHECKS_PASSED_NOT_NATIVE_AUDIT",count:checks.length,failures:0,checks,source_execution:0};
}