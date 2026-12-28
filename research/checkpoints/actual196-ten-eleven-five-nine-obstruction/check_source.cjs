"use strict";
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}

function declarationBody(s,n){
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];const i=ds.findIndex(d=>d[1]===n);if(i<0)throw Error(n);
 let end=i+1<ds.length?ds[i+1].index:s.length;let b=s.slice(ds[i].index,end);
 b=b.split(/^#print axioms/m)[0].split(/^end /m)[0];
 b=b.replace(/\n\/--[\s\S]*?-\/\s*$/,"");return b.trimEnd();
}
function run(inputs, api, H) {
  const checks=[];
  function ck(name,ok,detail){checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  const refs=Object.fromEntries(inputs.references.map(r=>[r.name,r]));
  ck("exact eleven complete ordinary inputs",inputs.references.length===11&&Object.keys(refs).length===11);
  for(const r of inputs.references){
    const h=H(r.content);
    ck("complete body "+r.name,r.complete===true&&typeof r.content==="string");
    ck("UTF-8 pin "+r.name,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);
    ck("immutable origin "+r.name,/^[a-f0-9]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));
  }
  const s=refs.current_source.content,a=refs.current_audit.content,ns="P196.Actual196NongrowthAdjacency.TenElevenFiveNineObstruction";
  const A=extractNative119(s,a,ns), status=JSON.parse(refs.current_status.content);
  const names=[
    "admissible_one_six_seven_fourth_le_twelve",
    "actual196_one_six_seven_fourth_le_twelve",
    "actual196_ten_eleven_five_nine_impossible",
    "actual196_ten_two_eleven_five_nine_selector"
  ].map(n=>ns+"."+n);
  ck("exact four public endpoints",eq(A.public_names,names)&&A.example_count===4);
  ck("twenty-five private declarations",A.private_names.length===25);
  ck("source imports only accepted pair",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  ck("audit imports only current module",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[ns]));
  ck("no placeholder/axiom/unsupported tactic",!(/\b(?:sorry|admit|by_contra|norm_num|native_decide)\b|^\s*axiom\s/m.test(s+a)));
  ck("source-only marker",s.includes("SOURCE_ONLY_UNCOMPILED")&&!s.includes("SOURCE_DRAFT_INCOMPLETE_NOT_BUILD_INPUT"));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
    ck("source/audit option "+opt,s.includes(opt)&&a.includes(opt));
  ck("namespace exact",s.includes("namespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  const expectedBytes=[197,211,223,247],expectedCallers=[7,8,9,11];
  for(let i=0;i<names.length;i++){
    const n=names[i],short=n.slice(ns.length+1);
    ck("source/audit whole raw type "+short,A.raw_public_types[n]===A.raw_expanded_types[n]);
    ck("source/audit whole full type "+short,A.full_public_types[n]===A.full_expanded_types[n]);
    ck("exact raw length "+short,H(A.raw_public_types[n]).bytes===expectedBytes[i]);
    ck("exact caller order "+short,A.calls[n].endpoint===n&&eq(A.calls[n].args,A.argument_order[n])&&A.explicit_argument_counts[n]===expectedCallers[i]);
    ck("source/audit axiom commands "+short,s.includes("#print axioms "+short+"\n")&&a.includes("#print axioms "+n+"\n"));
  }
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])
    ck("complete API "+k,eq(A[k],api[k]));
  ck("numeric imported count",api.explicit_imported_types===4);
  ck("actual source origin",api.source_origin===refs.current_source.commit&&api.source.commit===refs.current_source.commit&&api.source.path===refs.current_source.path);
  ck("actual audit origin",api.audit_origin===refs.current_audit.commit&&api.audit.commit===refs.current_audit.commit&&api.audit.path===refs.current_audit.path);
  for(const [key,r] of [["source",refs.current_source],["audit",refs.current_audit]])
    ck("API complete "+key+" pin",["bytes","sha256","git_blob"].every(k=>api[key][k]===r[k]));
  ck("API native pending",api.native_accepted===false&&api.independent_review==="PENDING"&&api.status==="SOURCE_ONLY_UNCOMPILED");
  const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock","high_transition"];
  const donors=Object.fromEntries(donorNames.map(n=>[n,refs.utility_donor]));
  donors.one_six_second_scalar=refs.one_six_donor;
  donors.four_seventeen_zero_five_third_scalar=refs.five_a_donor;
  donors.ng_zero_one_sixteen=refs.sixteen_donor;
  for(const [n,r] of Object.entries(donors)){
    const body=declarationBody(s,n),binding=api.copied_body_inputs.find(x=>x.name===n);
    ck("literal donor body "+n,body===declarationBody(r.content,n));
    ck("exact donor binding "+n,!!binding&&binding.ref===r.commit&&binding.path===r.path&&binding.body.git_blob===H(body).git_blob&&binding.literal===true);
  }
  const draftNames=[...refs.prior_draft.content.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)].map(m=>m[1]);
  ck("prior draft twenty-one declarations",draftNames.length===21);
  for(const n of draftNames)ck("preserve completed draft body "+n,declarationBody(s,n)===declarationBody(refs.prior_draft.content,n));
  ck("preserve original two expanded examples",a.startsWith(refs.prior_audit.content));
  const pnames=["nongrowing_ten_eleven_five_nine_profile","nongrowing_five_five_twelve_fourteen_profile","nongrowing_two_twelve_fifteen_sixteen_profile"];
  const rows=[[5,5,12,14],[2,12,15,16],[1,6,7,18]];
  const lows=["[0,0,0,1,1]","[0,0,1,1,1]","[0,0,0,0,1]"];
  const highs=["[0,0,1,1,0]","[0,1,1,1,1]","[0,0,0,1,0]"];
  for(let i=0;i<3;i++){
    const b=declarationBody(s,pnames[i]),head=b.slice(0,b.indexOf(":="));
    ck("profile exact row "+i,rows[i].every((x,j)=>head.includes("p "+j+" = "+x)));
    ck("profile exact low/high "+i,head.includes("= "+lows[i])&&head.includes(highs[i]));
    ck("profile four SAME cell calls "+i,(b.match(/ng_cell p L /g)||[]).length===4);
    ck("profile width boundary "+i,head.includes("(_hL : 4 ≤ L)")&&head.includes("(hng : carry p L = 0)"));
  }
  const physical=declarationBody(s,"admissible_one_six_seven_fourth_le_twelve");
  ck("physical forced growing head one",physical.includes("no_overflow_outer_ge_two")&&physical.includes("growing_head p L 1 ha hg h0"));
  ck("physical retained reflected bits",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)"].every(x=>physical.includes(x)));
  ck("physical exact third and fourth",physical.includes("one_six_seven_third_scalar")&&physical.includes("(p 3+carry p 3)%10+(p 2+c)%10")&&physical.includes("(2+9*b+c)%10 ≤ 3"));
  ck("physical both b alternatives retained",physical.includes("rcases hbCases with hb0 | hb1"));
  const actualBound=declarationBody(s,"actual196_one_six_seven_fourth_le_twelve");
  ck("actual bound SAME join",actualBound.includes("actual_predecessor k W d")&&actualBound.includes("rw [hjoin 3 (by omega)] at hbound"));
  const final=declarationBody(s,"actual196_ten_eleven_five_nine_impossible");
  for(const [clock,row,can] of [["k","d","hcanon"],["(k-1)","p","hcanP"],["((k-1)-1)","q","hcanQ"]])
    ck("SAME actual predecessor "+clock,final.includes("actual_predecessor "+clock+" W "+row)&&final.includes("actual_positive_clock "+clock+" W "+row+" "+can+" hW"));
  for(const [width,carry]of [["L","hngP"],["M","hngQ"],["N","hngR"]])
    ck("same-width actual join "+width,final.includes("have h"+width+"W : "+width+" = W := by")&&final.includes("[nextWidth,if_pos "+carry+"]")&&final.includes("subst "+width));
  for(const row of ["P","Q","R"])
    ck("all four actual joins "+row,[0,1,2,3].every(i=>final.includes("(hjoin"+row+" "+i+" (by omega)).trans")));
  ck("all three forced-NG lemmas",["ten_eleven_forces_nongrowing","five_five_twelve_forces_nongrowing","two_twelve_forces_nongrowing"].every(x=>final.includes(x)));
  ck("all three complete profile transports",pnames.every(x=>final.includes(x)));
  ck("terminal actual bound at exact nested clock",final.includes("(((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2"));
  const selector=declarationBody(s,"actual196_ten_two_eleven_five_nine_selector");
  ck("selector retains a-zero branch",selector.includes("by_cases ha0 : a = 0\n  · exact ha0")&&selector.includes("actual196_ten_eleven_five_nine_impossible k W d hcanon hW h0"));
  ck("status remains uncompiled",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_compiled===false&&status.independent_source_api_review==="PENDING");
  ck("no research-import inflation",eq(status.new_unaccepted_lean_imports,[]));
  const failed=checks.filter(x=>!x.ok);
  return {schema:"p196-author-source-check-results-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,native_compilation_performed:false,scalar_enumeration_performed:false};
}
module.exports={run,extractNative119,declarationBody};
