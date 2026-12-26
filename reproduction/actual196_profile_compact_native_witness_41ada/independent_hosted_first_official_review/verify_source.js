function reviewHosted(x,H,C){
 const checks=[],ck=(label,ok)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label)},eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),B=t=>unescape(encodeURIComponent(t)).length;
 const tree=new Map(x.tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 ck("Exact hosted source commit",x.commit.sha==="c1356bc6a0fe5d189c1a0f9ba9c1503bc22ce282"&&x.commit.parents.length===1&&x.commit.parents[0].sha==="9c7cc76d2d8b377923aadf652fee88aa2961c8ab");
 ck("Only owned hosted source additions",x.commit.files.length===70&&x.commit.files.every(r=>r.filename.startsWith(x.request.prefix+"/")));
 ck("Complete 70-file subtree",x.tree.truncated===false&&tree.size===70);
 for(const r of x.manifest.files){ck("Source identity "+r.path,tree.get(r.path)?.sha===r.git_blob&&tree.get(r.path)?.size===r.bytes);const t=x.raws[r.path];if(t!==undefined)ck("Retained raw pin "+r.path,H(t)===r.sha256&&B(t)===r.bytes);}
 let operations=0,substitutions=0;
 for(const a of x.derivatives){let t=a.parent;const d=a.record;ck("Accepted recipe parent "+a.name,H(t)===d.parent_sha256&&B(t)===d.parent_bytes);
  for(const e of d.operations){ck("Intermediate input "+a.name+":"+operations,H(t)===e.input_sha256);const pos=[];for(let q=0;(q=t.indexOf(e.from,q))>=0;q+=e.from.length)pos.push(q);ck("Exact replacement sites "+a.name+":"+operations,eq(pos,e.positions_in_input)&&pos.length===e.count);
   const out=t.split(e.from).join(e.to),outpos=pos.map((q,j)=>q+j*(e.to.length-e.from.length));ck("Intermediate output "+a.name+":"+operations,H(out)===e.output_sha256&&eq(outpos,e.positions_in_output));
   let back=out;for(let j=outpos.length-1;j>=0;j--){const q=outpos[j];ck("Exact inverse span "+a.name+":"+operations+":"+j,back.slice(q,q+e.to.length)===e.to);back=back.slice(0,q)+e.from+back.slice(q+e.to.length);}ck("Inverse recipe "+a.name+":"+operations,back===t);t=out;operations++;substitutions+=e.count;
  }ck("Whole derived file "+a.name,t===a.derived&&H(t)===d.output_sha256&&B(t)===d.output_bytes);
 }
 ck("Three operational derivatives 51 edits 91 substitutions",operations===51&&substitutions===91);
 ck("Reviewed wrapper only binds the plan digest",x.I.raw.template.split("__ACTUAL_PLAN_SHA__").length===2&&x.I.raw.template.replace("__ACTUAL_PLAN_SHA__",x.plan.official_plan_sha256)===x.I.raw.expected_wrapper);
 ck("Original compiled object and receipt adopted",x.plan.object_sha256==="26a41d2cc45e942f04b27bec13f9a8114bae2a5fc9ef5874cb418d8a21e6eebd"&&x.plan.compile_receipt_sha256==="2e8ccc5e5708f41efcfee3f4507ff2539b386257dd803f298876a7ba05cce757");
 ck("Existing independent gates exact",x.plan.freezer_source_review_sha256===H(x.I.raw.freezer_peer)&&x.plan.scope_template_review_sha256===H(x.I.raw.scope_peer)&&x.plan.independent_actual_strict_review_sha256===H(x.I.raw.strict_peer));
 ck("Strict receipt and no compile dispatch",JSON.parse(x.I.raw.strict_receipt).status==="COMPILER_SUCCESS"&&x.plan.source_recompiles===0&&x.plan.old_import_compiles===0&&x.plan.old_proof_replays===0&&x.plan.official_wrapper_invocation_limit===1);
 ck("Same accepted diagnostic source",x.plan.diagnostic_printer_sha256===H(x.I.raw.producer)&&x.plan.diagnostic_decoder_source_sha256==="6ebfb020b9311021b5e19a7ef716bf419894eb1ed25ed3e440d420b47c1c2d5b"&&x.plan.diagnostic_decoder_peer_sha256==="c1bbddfe5aef599bb918623d0d5d096d7fa61769bf19d8d28b96d4603ab74cdb");
 for(const[k,v]of Object.entries(x.request.expected_static_bindings)){const path=x.named[k];if(path)ck("Required binding "+k,H(x.raws[path])===v);else ck("Known accepted binding "+k,(x.plan[k]??x.plan[k==="plan_sha256"?"official_plan_sha256":k])===v);}
 ck("Author metadata audit independently reproduced",eq(x.reproduced,x.authorAudit)&&x.reproduced.checks===25049);
 return {schema:"p196-root-native-hosted-official-source-checks-v1",status:"PASS",checks,check_count:checks.length,operations,substitutions,adopted_metadata_audit_checks:25049,source_only:true,freezer_calls:0,compiler_calls:0,checker_calls:0,original_intakes:0};
}
