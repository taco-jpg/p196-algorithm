function reviewReceiptActivationDelta(input,P){
 const checks=[],findings=[];const ck=(name,ok)=>{const x={name,pass:!!ok};checks.push(x);if(!ok)findings.push(x);};
 for(const[key,a]of Object.entries(input.artifacts))ck("identity:"+key,P.equal(P.textPin(a.raw),a.identity));
 const old=input.artifacts.old,current=input.artifacts.current,inv=input.artifacts.inverse.parsed,rel=input.artifacts.relation.parsed;
 ck("inverse.parent",P.equal(inv.parent,old.identity));ck("inverse.current",P.equal(inv.current,current.identity));
 ck("inverse.complete.before",inv.parent_source===old.raw);ck("inverse.complete.after",inv.current_source===current.raw);
 ck("inverse.two_operations",inv.operations.length===2);
 let f=old.raw;for(const[o,op]of inv.operations.entries()){ck("forward.anchor:"+o,f.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
 ck("forward.whole",f===current.raw);
 let b=current.raw;for(const[o,op]of [...inv.operations].reverse().entries()){ck("reverse.anchor:"+o,b.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);b=b.slice(0,op.offset_utf16)+op.before+b.slice(op.offset_utf16+op.after.length);}
 ck("reverse.whole",b===old.raw);
 const base=raw=>JSON.parse(raw.slice(raw.indexOf("const ORIGINAL60_BASELINE=")+"const ORIGINAL60_BASELINE=".length,raw.indexOf(";\n\nfunction original60TextPlan")));
 const ob=base(old.raw),nb=base(current.raw);for(const[k,v]of Object.entries(ob)){if(k!=="fixed_inputs")ck("baseline.unchanged:"+k,P.equal(v,nb[k]));}
 ck("baseline.fixed.plus_one",Object.keys(nb.fixed_inputs).length===Object.keys(ob.fixed_inputs).length+1);
 for(const[k,v]of Object.entries(ob.fixed_inputs))ck("fixed.unchanged:"+k,P.equal(v,nb.fixed_inputs[k]));
 ck("new.fixed.root",P.equal(nb.fixed_inputs.root_recovery_activation,input.artifacts.root.identity));
 ck("root.matches.baseline",nb.recovery_activation_git_blob===input.artifacts.root.identity.git_blob);
 ck("relation.root.raw",rel.original_root_activation.raw===input.artifacts.root.raw);ck("relation.root.pin",P.equal(rel.original_root_activation.identity,input.artifacts.root.identity));
 ck("relation.recovered.raw",rel.exact_recovered_metadata.raw===input.artifacts.recovered.raw);ck("relation.recovered.pin",P.equal(rel.exact_recovered_metadata.identity,input.artifacts.recovered.identity));
 ck("two.serializations.differ",input.artifacts.root.raw!==input.artifacts.recovered.raw);
 function compare(a,b,path){ck("json:"+path,P.equal(a,b));if(a&&typeof a==="object"){ck("keys:"+path,P.equal(Object.keys(a).sort(),Object.keys(b).sort()));for(const k of Object.keys(a))compare(a[k],b[k],path+"/"+k);}}
 compare(JSON.parse(input.artifacts.root.raw),JSON.parse(input.artifacts.recovered.raw),"activation");
 const exactFragments=[
  "for(const [name,exact] of Object.entries(B.fixed_inputs))normalized[name]=verifiedJson(name,ctx[name],exact);",
  'check("input.pin:"+name,same(item.identity,exact));',
  'check("input.raw_identity:"+name,same(H.textPin(item.raw),exact));',
  'if("parsed"in item)check("input.parsed_equal_raw:"+name,same(item.parsed,parsed));',
  'check("file.index_identity:"+path,same(item.identity,exact));',
  'check("file.full_raw_pin:"+path,same(H.textPin(item.raw),exact));',
  'if(parsed!==undefined&&"parsed"in item)check("file.parsed_equal_raw:"+path,same(item.parsed,parsed));',
  'check("activation.exact_root_and_recovered_values",normalized.root_recovery_activation.identity.git_blob===B.recovery_activation_git_blob&&same(activation,normalized.root_recovery_activation.parsed));',
  'const same=(a,b)=>canon(a)===canon(b);',
  'if(findings.length)return held("HOLD_IMMUTABLE_INPUT_MISMATCH",{stage:"top_level_inputs"});',
  'if(findings.length)return held("HOLD_ORIGINAL_TEXT_IDENTITY_MISMATCH",{plan});'
 ];
 for(const[s,frag]of exactFragments.entries())ck("unchanged_or_exact_guard:"+s,current.raw.includes(frag));
 const prefix="const ORIGINAL60_BASELINE=";
 ck("original.core.literal",old.raw.slice(0,old.raw.indexOf(prefix))===current.raw.slice(0,current.raw.indexOf(prefix)));
 ck("text.plan.literal",old.raw.slice(old.raw.indexOf("function original60TextPlan"),old.raw.indexOf("function reconcileOriginal60(ctx,H)"))===current.raw.slice(current.raw.indexOf("function original60TextPlan"),current.raw.indexOf("function reconcileOriginal60(ctx,H)")));
 const result=input.artifacts.initial.parsed;
 ck("measured.single.finding",result.findings.length===1&&result.findings[0].name==="activation.exact_leaf"&&result.findings[0].pass===false);
 ck("measured.no.qualification",result.status==="HOLD_ORIGINAL_BINDING_MISMATCH"&&result.summary.unknown===72&&result.proposed_registry===null&&result.proposed_consumption===null&&result.proposed_provider_additions.length===0&&result.consumed_source_additions.length===0);
 return{schema:"P196_ORIGINAL60_RECEIPT_ACTIVATION_DELTA_PEER_CHECKS_V1",checks,count:checks.length,findings,qualification:"Own static JSON/text/hash comparison only; reviewed reconciliation functions were not evaluated."};
}
