function focusedActual010HeaderRepair436(input,U) {
  const b=Object.fromEntries(input.direct_bodies.map(x=>[x.role,x]));
  const body=k=>b[k].body;
  const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const norm=s=>s.replace(/\s+/g," ").trim();
  const groups=[];
  const group=(name,fn)=>{try{const r=fn();groups.push({name,pass:r.pass,detail:r.detail});}catch(e){groups.push({name,pass:false,error:String(e)});}};
  function sourceHeader(s,name){
    const marker="theorem "+name;const a=s.indexOf(marker);
    const z=s.indexOf(" := by",a+marker.length);if(a<0||z<0)throw Error("Missing declaration or proof delimiter");
    return s.slice(a+marker.length,z);
  }
  function auditParts(s){
    const start=s.indexOf("\nexample");const end=s.indexOf("\n#print",start);
    const block=s.slice(start+8,end<0?s.length:end).trimEnd();
    const split=block.lastIndexOf(" :=");if(start<0||split<0)throw Error("Missing audit separator");
    return{header:block.slice(0,split),term:block.slice(split+3).trim()};
  }
  function balance(s){let depth=0,min=0;for(const c of s){if(c==="(")depth++;if(c===")")depth--;min=Math.min(min,depth);}return{depth,min};}
  function binders(h){
    let depth=0,start=-1;const out=[];
    for(let i=0;i<h.length;i++){
      if(h[i]===":"&&depth===0)return{groups:out,result:h.slice(i+1)};
      if(h[i]==="("){if(depth===0)start=i+1;depth++;}
      if(h[i]===")"){depth--;if(depth===0){out.push(h.slice(start,i));start=-1;}}
    }
    throw Error("Missing top-level result colon");
  }
  function binder(h,name){
    const a=h.indexOf("("+name+" :");if(a<0)throw Error("Missing binder "+name);
    let d=0;for(let i=a;i<h.length;i++){if(h[i]==="(")d++;if(h[i]===")"){d--;if(d===0)return h.slice(a,i+1);}}
    throw Error("Unclosed binder "+name);
  }
  const source=body("source_r1"),audit=body("audit_r1"),oldSource=body("source_r0"),oldAudit=body("audit_r0");
  const name="actual196010_second_profiles";
  group("exact_two_three_byte_insertions_and_inverse",()=>{
    const c=JSON.parse(body("correction"));const details=c.stages.map(x=>{
      const k=x.insertion.utf16_offset;
      const forward=x.before_body.slice(0,k)+x.insertion.text+x.before_body.slice(k);
      const reverse=x.after_body.slice(0,k)+x.after_body.slice(k+x.insertion.text.length);
      const selected=x.file==="source"?source:audit;
      return{file:x.file,insertion:x.insertion.text,bytes_added:ident(x.after_body).bytes-ident(x.before_body).bytes,pass:forward===x.after_body&&reverse===x.before_body&&selected===x.after_body&&ident(x.before_body).computed_git_blob===x.before.computed_git_blob&&ident(x.after_body).computed_git_blob===x.after.computed_git_blob&&x.insertion.text===" L)"};
    });
    return{pass:details.length===2&&details.every(x=>x.pass&&x.bytes_added===3),detail:details};
  });
  group("repaired_public_delimiter_balance",()=>{
    const old=[sourceHeader(oldSource,name),auditParts(oldAudit).header].map(balance);
    const current=[sourceHeader(source,name),auditParts(audit).header].map(balance);
    return{pass:old.every(x=>x.depth===1&&x.min===0)&&current.every(x=>x.depth===0&&x.min===0),detail:{original:old,repaired:current,scope:"Public source/audit header only; no Lean parser invoked"}};
  });
  group("fourteen_binders_complete_audit_and_unchanged_result_proof",()=>{
    const sh=sourceHeader(source,name),ap=auditParts(audit),parts=binders(sh);
    const names=parts.groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/));
    const expected=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG"];
    const at=source.indexOf("theorem "+name),oldAt=oldSource.indexOf("theorem "+name);
    const proof=source.slice(source.indexOf(" := by",at)),oldProof=oldSource.slice(oldSource.indexOf(" := by",oldAt));
    const oldHeader=sourceHeader(oldSource,name);
    const resultSame=sh.slice(sh.indexOf("let u :="))===oldHeader.slice(oldHeader.indexOf("let u :="));
    const prefixSame=source.slice(0,at)===oldSource.slice(0,oldAt);
    const app="actual196010_second_profiles "+expected.join(" ");
    return{pass:JSON.stringify(names)===JSON.stringify(expected)&&norm(sh)===norm(ap.header)&&norm(ap.term)===app&&proof===oldProof&&resultSame&&prefixSame,detail:{ordered_binders:names,arity:names.length,complete_audit:norm(sh)===norm(ap.header),ordered_application:norm(ap.term)===app,result_unchanged:resultSame,proof_unchanged:proof===oldProof,private_adapters_unchanged:prefixSame}};
  });
  group("exact_raw_hcR_substitution_and_both_calls",()=>{
    const raw=sourceHeader(body("raw_source"),"physical010_second_profiles");
    const rawPremise=binder(raw,"hcR");
    const expected=rawPremise.replace(/\bu\b/g,"(columnSum p L)");
    const actual=binder(sourceHeader(source,name),"hcR");
    const auditPremise=binder(auditParts(audit).header,"hcR");
    const privatePremise=binder(sourceHeader(source,"iterPairs010"),"hcR");
    const calls=[
      "iterPairs010 u L hcU hcV hcR",
      "physical010_second_profiles u L hu hL hu0 hcU hcV hcR hRaw"
    ];
    return{pass:norm(actual)===norm(expected)&&norm(auditPremise)===norm(expected)&&norm(privatePremise)===norm(rawPremise)&&calls.every(x=>norm(source).includes(x)),detail:{raw_premise:rawPremise,substituted:expected,source_exact:norm(actual)===norm(expected),audit_exact:norm(auditPremise)===norm(expected),private_adapter_same:norm(privatePremise)===norm(rawPremise),hcR_passed_to_both_calls:calls.every(x=>norm(source).includes(x))}};
  });
  return{schema:"p196.actual010-header-focused-result.v1",status:groups.every(x=>x.pass)?"PASS_FOCUSED_SOURCE_REPAIR_ONLY":"FAIL_FOCUSED_SOURCE_OBSERVATION",groups,passed:groups.filter(x=>x.pass).length,failed:groups.filter(x=>!x.pass).length,invocation:1,old_seven_group_replay:0,native:0,provider_replay:0,qualification:"Focused source syntax/binder/operand observations only. Original7/7 is historical and did not detect the malformed public header."};
}