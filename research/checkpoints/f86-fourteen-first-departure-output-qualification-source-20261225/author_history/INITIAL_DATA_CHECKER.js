
function verifyOutputQualificationRepair(files,H){
 const rows=[];const check=(name,ok,details)=>{rows.push({name,passed:!!ok,details});if(!ok)throw Error(name);};
 const old=files["original/Source.lean.txt"],next=files["draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"],audit=files["draft/FullTypeAudit.lean.txt"],ops=JSON.parse(files["REPAIR_OPERATIONS.json"]);
 check("original.source",H.fingerprint(old).sha256==="ec060231d13966016d36cbe3814133848363ee749957b6b81da7b6ce227c0dbc",H.fingerprint(old));
 check("original.audit",H.fingerprint(audit).sha256==="2b09a25df596f913775c758ecd7352ea5f713228ef2ce257eb8377d464424757",H.fingerprint(audit));
 check("literal.audit.unchanged",audit===files["original/Audit.lean.txt"],"Full original literal audit.");
 check("three.bounded.operations",ops.length===3&&ops.filter(x=>x.kind==="identifier_qualification").length===2&&ops.filter(x=>x.kind==="provenance_comment").length===1,ops.map(x=>x.kind));
 let forward=old;for(let i=0;i<ops.length;i++){const op=ops[i];check("forward.unique."+i,forward.split(op.old).length===2,op.kind);forward=forward.replace(op.old,op.replacement);}
 check("whole.forward",forward===next,H.fingerprint(next));
 let inverse=next;for(let i=ops.length-1;i>=0;i--){const op=ops[i];check("inverse.unique."+i,inverse.split(op.replacement).length===2,op.kind);inverse=inverse.replace(op.replacement,op.old);}
 check("whole.inverse",inverse===old,H.fingerprint(inverse));
 const declarations=JSON.parse(files["original/PROOF_TYPES.json"]).declarations;
 check("original.declaration.count",declarations.length===30,declarations.length);
 for(const d of declarations){const header=d.name==="growth_identity"?d.header.replace("output q i","DecimalDigits.output q i"):d.header;check("declaration.header."+d.name,next.includes(header+" := "),{private:d.private,kind:d.kind,header});}
 const matches=Array.from(next.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)).map(x=>x[1]);
 check("no.added.declaration",H.canon(matches)===H.canon(declarations.map(d=>d.name)),matches);
 const copies=JSON.parse(files["original/EXACT_COPIES.json"]).copies;
 for(const c of copies){let text=c.text;if(c.name==="growth_identity")text=text.replace("output q i","DecimalDigits.output q i");if(c.name==="matched_e_step")text=text.replace("output e i","DecimalDigits.output e i");check("accepted.copy.or.qualified.inverse."+c.name,next.split(text).length===2,{original:H.fingerprint(c.text),current:H.fingerprint(text),qualified:["growth_identity","matched_e_step"].includes(c.name)});}
 check("same.imports",H.canon(old.match(/^import .+$/gm))===H.canon(next.match(/^import .+$/gm)),next.match(/^import .+$/gm));
 const stripped=next.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no.proof.escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(stripped),"Source is uncompiled; successful Lean audit is still required.");
 const run=JSON.parse(files["original/run.json"]);
 check("original.actual.head",run.source_commit==="efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a",run.source_commit);
 check("original.only.failed.compile",run.status==="failed"&&run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1&&run.native_processes_started===1&&run.targets.length===0,{status:run.status,stages:run.stages.length,accepted:run.targets.length});
 check("complete.compiler.log",H.fingerprint(files["original/compile.log"]).sha256===run.stages[0].log_sha256,H.fingerprint(files["original/compile.log"]));
 check("diagnostic.output.name",files["original/compile.log"].includes("output q")&&files["original/compile.log"].includes("application type mismatch"),"Actual compiler diagnostic, followed by dependent growth_identity failures.");
 return {schema:1,status:"PASS_DATA_ONLY_OUTPUT_QUALIFICATION_REPAIR",checks:rows.length,records:rows,source:H.fingerprint(next),audit:H.fingerprint(audit),full_original_contract_unchanged:true,native_execution:false,compiled:false};
}
