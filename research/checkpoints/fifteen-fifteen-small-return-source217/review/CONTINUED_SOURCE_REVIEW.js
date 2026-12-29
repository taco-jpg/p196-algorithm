function continue217CurrentSource(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()"),u=eval("(()=>{"+load("root198_literal_utilities_code")+";return {decls,telescope,compact,balanced,exactScopedTypeEqual,expandAliases,leanTypeAST,canonicalTypeAST};})()");
 const f=load("root217_q15_files"),refs=load("root217_review_reference_files"),hand=load("root217_q15_handoff"),checks=load("root217_initial_binder_selector_checks").filter(x=>x.pass),bindings=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root217_root_source_checks",checks);if(!pass)throw Error(name);};
 const core=f["source/OneEightLow111FifteenFifteenSmallReturn.lean"],wrapper=f["source/OneEightLow111Q4FifteenHighReturnReduction.lean"],cd=u.decls(core),wd=u.decls(wrapper),corePub=cd.filter(d=>d.kind==="theorem"&&!d.private),wrapPub=wd.filter(d=>d.kind==="theorem"&&!d.private);
 const currentLiteral=u.telescope(load("root217_new_wrapper_literal_decl").header),oldLiteral=u.telescope(load("root217_old_wrapper_literal_decl").header);
 for(let i=19;i<currentLiteral.groups.length;i++)ck("retained prior full26 literal binder "+i,u.compact(currentLiteral.groups[i])===u.compact(oldLiteral.groups[i]));
ck("complete18 literal result independently expanded",load("root217_core_literal_comparison").pass===true);
 ck("complete26 literal parent and same-witness appendix",load("root217_wrapper_literal_comparison").pass===true);
 const parentPub=u.decls(refs["OneEightLow111Q4FifteenNextReturnReduction.lean"]).find(d=>d.name==="same_low111_one_q_four_fifteen_next_return_reduction"),pt=u.telescope(parentPub.header),wt=u.telescope(wrapPub[0].header);
 ck("wrapper original26 telescope unchanged",u.compact(pt.telescope)===u.compact(wt.telescope));
 const wa=u.leanTypeAST(wt.result),pa=u.leanTypeAST(pt.result);
 ck("wrapper whole parent result structurally retained",wa.op==="∧"&&JSON.stringify(u.canonicalTypeAST(wa.left))===JSON.stringify(u.canonicalTypeAST(pa)));
 const oldDef=u.decls(refs["OneEightLow111Q4FifteenNextReturnReduction.lean"]).find(d=>d.name==="Q4FifteenReducedFirstReturn"),newDef=wd.find(d=>d.name==="Q4FifteenHighReducedFirstReturn");
 ck("selected same finish/base parent definition retained",newDef.body.startsWith(oldDef.body+" ∧"));
 ck("only supplied parent witness destructured",wrapPub[0].body.includes("obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,\n    profiles,ports,notSeven,previousReturns⟩ := previous.2 qFour")&&wrapPub[0].body.includes("refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,\n    profiles,ports,notSeven,previousReturns,?_⟩"));
 const old207=u.decls(refs["OneEightLow111FifteenNineRepeatLower.lean"]).find(d=>d.name==="same_fifteen_nine_repeat_frame");
 ck("core original18 context retained except final Q9 to Q15",u.telescope(corePub[0].header).groups.slice(0,-1).map(u.compact).join("\n")===u.telescope(old207.header).groups.slice(0,-1).map(u.compact).join("\n"));
 const refsAll=[...Object.values(refs),load("root215_peer_carrier").files["candidate/source/OneEightLow111FifteenFourteenBoundedReturn.lean"]];
 const copied=[];for(const d of [...cd,...wd].filter(d=>d.private)){for(const body of refsAll){const match=u.decls(body).find(x=>x.name===d.name&&u.compact(x.block)===u.compact(d.block));if(match){copied.push(d.name);break;}}}
 store("root217_exact_reused_private_helpers",copied);
 ck("five familiar core helpers credited as reuse",["row_bit","row_high","row_low","row_ng","room_after_nonhead"].every(n=>copied.includes(n)));
 ck("accepted upper existence called once",(cd.find(d=>d.name==="upper_one_finite_return").body.match(/same_head_ten_transient_finite_positive_exit/g)||[]).length===1);
 ck("accepted lower existence called once",(cd.find(d=>d.name==="lower_one_finite_return").body.match(/same_lower_head_ten_finite_matched_return/g)||[]).length===1);
 ck("accepted reflected lower consequence consumed",cd.find(d=>d.name==="base_five_lower_entry").body.includes("same_head_ten_lower_reflected_one"));
 const old=f["history/INITIAL_MISSING_LOWER_BASE.lean"],before="obtain ⟨exitIndex,after,inside,bounded,matched,emission,run⟩ := original",after="obtain ⟨exitIndex,base,after,inside,bounded,matched,emission,run⟩ := original";
 ck("exact5-byte author correction forward and inverse",old.split(before).length===2&&old.replace(before,after)===core&&core.replace(after,before)===old&&h.fingerprint(core).bytes-h.fingerprint(old).bytes===5);
 const scalars={q15:[],upperSmall:[],lowerSmall:[]};
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  const t=(x+1)%10+(x+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10;
  if(Math.floor((x+a)/10)===1&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===0&&q===15)scalars.q15.push([x,t,r,a,b,c]);
  if(x<=8&&Math.floor((x+a)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===1)scalars.upperSmall.push([x,t,r,a,b,c]);
  const lt=x%10+(x+a)%10,lr=(lt+1)%10+(lt+b)%10;
  if(x>=10&&Math.floor((lt+b)/10)===0&&Math.floor((lr+c)/10)===1)scalars.lowerSmall.push([x,lt,lr,a,b,c]);
 }
 ck("independent finite diagnostic unique Q15 inlet",JSON.stringify(scalars.q15)===JSON.stringify([[16,13,7,0,0,1]]));
 ck("upper scalar keeps base2 through5 and exact base5 wrap",scalars.upperSmall.every(([x,t,r,a,b,c])=>x>=1&&x<=4&&(x!==4||t===9&&r===9&&a===0&&b===0&&c===1))&&scalars.upperSmall.some(x=>x[0]===1)&&scalars.upperSmall.some(x=>x[0]===4));
 ck("lower scalar only U12 through14",scalars.lowerSmall.length>0&&scalars.lowerSmall.every(x=>x[0]>=12&&x[0]<=14));
 store("root217_independent_scalar_diagnostic",scalars);store("root217_full_binder_comparisons",bindings);
 return {comparisons:checks.length,all_pass:true,core_arity:18,wrapper_arity:26,private_helpers_reused:copied,scalar_rows:Object.fromEntries(Object.entries(scalars).map(([k,v])=>[k,v.length])),native:false};
}
