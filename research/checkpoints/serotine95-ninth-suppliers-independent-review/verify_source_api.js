function maskLean(s) {
  let out="", depth=0, line=false, str=false;
  for(let i=0;i<s.length;i++){
    const c=s[i], n=s[i+1];
    if(line){ if(c==="\n"){line=false;out+="\n";}else out+=" "; continue; }
    if(depth){ if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
    if(str){if(c==="\\"){out+="  ";i++;}else if(c==='"'){str=false;out+=" ";}else out+=c==="\n"?"\n":" ";continue;}
    if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
    if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
    if(c==='"'){str=true;out+=" ";continue;}
    out+=c;
  }
  if(depth||str)throw new Error("Unclosed comment/string");
  return out;
}
function declarations(s) {
  const m=maskLean(s);
  const commands=Array.from(m.matchAll(/^(?:(private\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)|(#print|#check|end|namespace|open|set_option|import)\b)/gm));
  return commands.filter(x=>x[2]).map(x=>{
    const i=commands.indexOf(x), end=i+1<commands.length?commands[i+1].index:s.length;
    const seg=m.slice(x.index,end),last=seg.search(/\s*$/);
    const body=s.slice(x.index,x.index+last);
    const header=x[0], delim=body.search(/:=\s*by\b/);
    const raw=delim>=0?body.slice(header.length,delim):null;
    return {name:x[3],private:!!x[1],kind:x[2],offset:x.index,body,raw_type:raw,type:raw?.trim(),proof:delim>=0?body.slice(delim):null};
  });
}
function examples(s,module) {
 const masked=maskLean(s), re=/^example\b/gm, starts=Array.from(masked.matchAll(re));
 return starts.map((x,i)=>{
   const next=i+1<starts.length?starts[i+1].index:s.length;
   let seg=s.slice(x.index,next), ms=masked.slice(x.index,next),d=ms.indexOf(":=");
   if(d<0)throw new Error("example delimiter missing");
   const raw=seg.slice("example".length,d),after=seg.slice(d+2).replace(/^\s*by\s+exact\s+|^\s*/,"");
   const name=(after.match(/^([A-Za-z0-9_'.]+)/)||[])[1];
   if(!name)throw new Error("example callee missing");
   const fqn=name.includes(".")?name:module+"."+name;
   const app=after.split(/\n\s*\n|#print|#check/)[0].replace(/\s+/g," ").trim();
   return {fqn,name,raw_type:raw,type:raw.trim(),application:app};
 });
}
function argBlock(raw) {
 let depth=0;
 for(let i=0;i<raw.length;i++){
   const c=raw[i];
   if("([{".includes(c))depth++;
   if(")]}".includes(c))depth--;
   if(c===":"&&depth===0)return raw.slice(0,i).trimEnd();
 }
 throw new Error("outer colon missing");
}
function args(raw) {
 const h=argBlock(raw), names=[]; let depth=0,start=-1;
 for(let i=0;i<h.length;i++){
   const c=h[i];
   if("([{".includes(c)){if(depth===0)start=i+1;depth++;}
   if(")]}".includes(c)){depth--;if(depth===0){const t=h.slice(start,i).split(":")[0].trim();names.push(...t.split(/\s+/));}}
 }
 return names;
}
function patchForward(s,patches,check,label) {
 let cur=s;
 patches.forEach((p,i)=>{check(label+" input "+(i+1),cur.slice(p.offset,p.offset+p.before.length)===p.before,{offset:p.offset,before_characters:p.before.length,after_characters:p.after.length});cur=cur.slice(0,p.offset)+p.after+cur.slice(p.offset+p.before.length);});
 return cur;
}
function patchInverse(s,patches,check,label) {
 let cur=s;
 [...patches].reverse().forEach((p,j)=>{check(label+" output "+(patches.length-j),cur.slice(p.offset,p.offset+p.after.length)===p.after,{offset:p.offset});cur=cur.slice(0,p.offset)+p.before+cur.slice(p.offset+p.after.length);});
 return cur;
}

function reviewNinthSuppliers(records, pin) {
  const groups={incoming:[],forward:[]};
  const out={};
  const parse=k=>JSON.parse(records[k].content);
  const body=k=>records[k].content;
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(lane,label,passed,detail={})=>groups[lane].push({id:groups[lane].length+1,label,result:passed?"PASS":"FAIL",...detail});
  const files={
    incoming:["incoming_source","incoming_audit","incoming_baseline_source","incoming_baseline_audit","incoming_baseline_review","incoming_argument","incoming_delta","incoming_api","incoming_dependencies","incoming_author_checks","incoming_readback"],
    forward:["forward_source","forward_audit","forward_provider_source","forward_provider_audit","forward_provider_review","forward_argument","forward_reuse","forward_api","forward_dependencies","forward_author_checks","forward_readback"]
  };
  for(const lane of ["incoming","forward"]){
    for(const key of files[lane]){const r=records[key],p=pin(r.content);check(lane,"Full UTF-8 identity: "+key,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob,{path:r.path,...p});check(lane,"Actual Git Contents identity: "+key,p.git_blob===(r.api_git_blob||r.git_blob),{git_blob:p.git_blob});}
  }
  const fixed={
    incoming_source:[104301,"2d9d27d76f3812af833e80fe8610bcade2fbb7705b47f230da41d90c8d65e244","5c491dc2ef6e9b1695af2b6b87d5a19a8b68dc8f"],
    incoming_audit:[8673,"73b202df3e1b1f83b2a4fb46ba0d3f8dad373873f957a799c569530cca6eeb5c","e42f648351d3f87590ea1115a2e0ec25264ff844"],
    forward_source:[19453,"10ad7ae8f3a3cb2ea92382a9d6376aac1c87220d00941582efdf9e76f80e1309","033ef0f2795029843b39eb8f6b0e890c546e1bb5"],
    forward_audit:[1459,"30352983f02db97e20c4688f3176f7b4383be1cd4d13c481f2cb03376905ba3d","cb51b6fca3d664ad3d6f9feef73d36f5571b0587"]
  };
  for(const [key,[bytes,sha,git]]of Object.entries(fixed)){const p=pin(body(key));check(key.startsWith("incoming")?"incoming":"forward","Independent task pins: "+key,p.bytes===bytes&&p.sha256===sha&&p.git_blob===git);}
  const curI=declarations(body("incoming_source")),oldI=declarations(body("incoming_baseline_source")),curF=declarations(body("forward_source")),oldF=declarations(body("forward_provider_source"));
  const apiI=parse("incoming_api"),apiF=parse("forward_api"),oldReviewI=parse("incoming_baseline_review"),providerReview=parse("forward_provider_review");
  for(const [lane,ds,api]of [["incoming",curI,apiI],["forward",curF,apiF]]){
    const source=body(lane+"_source"),audit=body(lane+"_audit"),pub=ds.filter(x=>!x.private),ex=examples(audit,api.module);
    check(lane,"Unique declaration names",new Set(ds.map(x=>x.name)).size===ds.length,{count:ds.length});
    check(lane,"Module namespace matches report",source.includes("namespace "+api.module));
    check(lane,"Actual paired source/audit origin matches API metadata",api.paired_source_audit_commit===records[lane+"_source"].commit&&records[lane+"_source"].commit===records[lane+"_audit"].commit);
    for(const role of ["source","audit"]){const actual=records[lane+"_"+role],declared=api[role];check(lane,"API "+role+" binding matches full actual body",declared.commit===actual.commit&&declared.path===actual.path&&declared.bytes===actual.bytes&&declared.sha256===actual.sha256&&(declared.git_blob_sha1||declared.git_blob)===actual.git_blob);}

    check(lane,"Exactly specified public endpoint set",eq(pub.map(x=>api.module+"."+x.name).sort(),[...api.endpoints].sort()),{public_count:pub.length});
    check(lane,"One full imported example per public endpoint",ex.length===pub.length&&new Set(ex.map(e=>e.fqn)).size===pub.length,{example_count:ex.length});
    check(lane,"Audit imports exactly reviewed module",eq(Array.from(maskLean(audit).matchAll(/^import\s+([^\n]+)/gm)).map(x=>x[1]),[api.module]));
    check(lane,"Audit opens iterPairs namespace",/^open .*OverflowCarryNormalization/m.test(maskLean(audit)));
    const types={},rawTypes={},auditTypes={},rawAuditTypes={},argsMap={},apps={};
    for(const d of pub){
      const fqn=api.module+"."+d.name,e=ex.find(x=>x.fqn===fqn),caller=args(d.raw_type);
      types[fqn]=d.type;rawTypes[fqn]=d.raw_type;auditTypes[fqn]=e?.type;rawAuditTypes[fqn]=e?.raw_type;argsMap[fqn]=caller;apps[fqn]=e?.application;
      check(lane,"Complete source type equals imported example: "+d.name,d.raw_type===e?.raw_type,{raw_type:pin(d.raw_type),canonical_type:pin(d.type)});
      check(lane,"Canonical FQN source map matches: "+d.name,api.full_public_types[fqn]===d.type);
      check(lane,"Canonical FQN expanded map matches: "+d.name,api.full_expanded_types[fqn]===d.type);
      const expectCount=lane==="forward"?11:d.name.startsWith("actual196")?8:6;
      check(lane,"Original caller cardinality: "+d.name,caller.length===expectCount,{ordered:caller});
      check(lane,"Audit applies exact callers: "+d.name,e?.application===[e?.name,...caller].join(" "));
      check(lane,"Exactly one unexecuted axiom query: "+d.name,(audit.match(new RegExp("^#print axioms "+fqn.replace(/\./g,"\\.")+"$","gm"))||[]).length===1);
    }
    const mask=maskLean(source+"\n"+audit);
    check(lane,"No proof holes or runtime proof evaluation",!/\b(sorry|admit|native_decide|run_tac|unsafe)\b|^axiom\b|^constant\b|^#eval\b/m.test(mask));
    check(lane,"No new opaque theorem substitute",!/^opaque\b/m.test(mask));
    check(lane,"Source-only status remains explicit",api.native_acceptance===false&&api.current_object===null&&api.current_trace===null&&api.current_replay_key===null);
    check(lane,"Source and audit options retain strict original values",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)&&audit.includes(x)));
    out[lane]={module:api.module,endpoints:pub.map(x=>api.module+"."+x.name),full_public_types:types,raw_full_public_types:rawTypes,full_expanded_types:auditTypes,raw_full_expanded_types:rawAuditTypes,argument_order:argsMap,audit_applications:apps};
  }
  const delta=parse("incoming_delta"),ci=(l,p,d)=>check("incoming",l,p,d);
  check("incoming","Baseline review is genuine complete source/API PASS",oldReviewI.schema==="p196-independent-source-api-review-v1"&&oldReviewI.status==="SOURCE_API_PASS_NATIVE_PENDING"&&oldReviewI.reviewed_commit===records.incoming_baseline_source.commit&&oldReviewI.checks_failed===0&&oldReviewI.blockers.length===0);
  check("incoming","Baseline review source/audit SHA pins exact",oldReviewI.source.sha256===records.incoming_baseline_source.sha256&&oldReviewI.audit.sha256===records.incoming_baseline_audit.sha256);
  const whole=patchForward(body("incoming_baseline_source"),delta.whole_source_patches,ci,"Whole source forward");
  check("incoming","Complete whole-source forward result exact",whole===body("incoming_source"));
  const inv=patchInverse(body("incoming_source"),delta.whole_source_patches,ci,"Whole source inverse");
  check("incoming","Complete whole-source inverse restores baseline",inv===body("incoming_baseline_source"));
  check("incoming","Exactly two whole-source substitutions",delta.whole_source_patches.length===2);
  const oldCore=oldI.find(x=>x.name===delta.core_name_before),newCore=curI.find(x=>x.name===delta.core_name_after),projection=curI.find(x=>x.name===delta.core_name_before);
  const coreNew=patchForward(oldCore.body+"\n",delta.core_patches,ci,"Strengthened core forward");
  check("incoming","Four core substitutions produce exact new core",delta.core_patches.length===4&&coreNew===newCore.body+"\n");
  check("incoming","Core inverse restores exact reviewed core",patchInverse(newCore.body+"\n",delta.core_patches,ci,"Strengthened core inverse")===oldCore.body+"\n");
  check("incoming","Original private API survives as exact typed projection",projection.raw_type===oldCore.raw_type&&projection.body+"\n"===delta.original_private_api_projection);
  check("incoming","Projection uses stronger result without extra premise",projection.proof.includes("four_step_head749_nine_nine_ninth_bound p L ha h0 h1 h2 h3 h4 hback")&&projection.proof.includes("exact ⟨(h.2 hupper).1, (h.2 hupper).2.1⟩"));
  const unchanged=oldI.filter(x=>x.name!==delta.core_name_before);
  check("incoming","Exactly 60 private and 12 public old declarations retained",unchanged.filter(x=>x.private).length===60&&unchanged.filter(x=>!x.private).length===12);
  for(const d of unchanged){const n=curI.find(x=>x.name===d.name);check("incoming","Complete old declaration unchanged: "+d.name,n?.body===d.body,{private:d.private,...pin(d.body+"\n")});}
  for(const d of oldI.filter(x=>!x.private)){const fqn=apiI.module+"."+d.name;check("incoming","Old public full type preserved in genuine report: "+d.name,oldReviewI.full_public_types[fqn]===out.incoming.full_public_types[fqn]);}
  check("incoming","Exact 7593-byte old audit prefix",body("incoming_audit").startsWith(body("incoming_baseline_audit"))&&records.incoming_baseline_audit.bytes===7593);
  check("incoming","Exact audit append",body("incoming_audit")===body("incoming_baseline_audit")+delta.audit_append);
  check("incoming","Imports and options unchanged",eq(body("incoming_source").match(/^(?:import|set_option)\b.*$/gm),body("incoming_baseline_source").match(/^(?:import|set_option)\b.*$/gm)));
  check("incoming","New helper source inserted exactly",body("incoming_source").includes(delta.new_helper_source));
  check("incoming","Both new public declaration bodies match documented source",declarations(delta.new_public_source).length===2&&declarations(delta.new_public_source).every(d=>curI.find(x=>x.name===d.name)?.body===d.body));
  for(const name of apiI.new_endpoints){const d=curI.find(x=>apiI.module+"."+x.name===name),kind=d.name.startsWith("actual")?"actual":"physical";check("incoming","Original caller bytes retained: "+d.name,argBlock(d.raw_type)===apiI.original_caller_blocks[kind]);}
  const phys=curI.find(x=>x.name==="six_step_head749_nine_nine_ninth_le_eleven"),act=curI.find(x=>x.name==="actual196_head749_nine_nine_ninth_le_eleven");
  check("incoming","Only existing fourth/fifth/upper-sixth conclusion guards",phys.raw_type.slice(argBlock(phys.raw_type).length).trim()===":\n    (iterPairs f L 6).2 3 = 9 → (iterPairs f L 6).2 4 = 9 →\n      carry (iterPairs f L 6).2 ((iterPairs f L 6).1 - 6) = 1 →\n        (iterPairs f L 6).2 8 ≤ 11");
  check("incoming","Actual input retains 3<=t, with no stronger time binder",argBlock(act.raw_type).includes("(ht : 3 ≤ t)")&&!argBlock(act.raw_type).includes("6 ≤ t"));
  check("incoming","Actual six-ancestor uses same canonical orbit",act.proof.includes("canonical_exists (orbit 196 (t - 6))")&&act.proof.includes("Nat.sub_add_cancel ht6")&&act.proof.includes("iterPairs_representation (orbit 196 (t - 6)) p s L 6"));
  check("incoming","Actual carries transferred only below identical width",act.proof.includes("carry_congr_upto (iterPairs s L 6).2 (columnSum q W) W hagree")&&act.proof.includes("Nat.sub_le W 6")&&act.proof.includes("hagree 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hW9)"));
  check("incoming","Physical core uses actual successor rows",newCore.proof.includes("let S : Nat × (Nat → Nat) := (nextWidth p L, nextColumns p L)")&&newCore.proof.includes("let V := iterPairs S.2 S.1 1")&&newCore.proof.includes("let R := iterPairs S.2 S.1 2")&&newCore.proof.includes("let Q := iterPairs S.2 S.1 3"));
  check("incoming","New cut uses V width minus8 and R width minus9",delta.core_patches[3].after.includes("(carry V.2 (V.1 - 8))")&&delta.core_patches[3].after.includes("(carry R.2 (R.1 - 9))"));
  check("incoming","No extra imported dependency",body("incoming_source").match(/^import /gm).length===4);

  const reuse=parse("forward_reuse");
  check("forward","Provider review genuine exact source origin",providerReview.schema==="p196-independent-source-api-review-v1"&&providerReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&providerReview.reviewed_commit===records.forward_provider_source.commit&&providerReview.checks_failed===0&&providerReview.blockers.length===0);
  check("forward","Provider review binds exact complete source/audit",providerReview.source.sha256===records.forward_provider_source.sha256&&providerReview.audit.sha256===records.forward_provider_audit.sha256);
  check("forward","Single genuine provider import",eq(body("forward_source").match(/^import .*$/gm),["import P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighthProfile"]));
  check("forward","Six structural helpers copied from exact provider",reuse.copied_helpers.length===6);
  for(const h of reuse.copied_helpers){const old=oldF.find(x=>x.name===h.name),cur=curF.find(x=>x.name===h.name);check("forward","Exact provider helper: "+h.name,old?.body===cur?.body&&cur?.body+"\n"===h.body&&pin(h.body).sha256===h.sha256,{...pin(h.body)});}
  const pubF=curF.find(x=>!x.private),pubOldF=oldF.find(x=>!x.private);
  check("forward","Original 648-byte caller block exact",argBlock(pubF.raw_type)===argBlock(pubOldF.raw_type)&&pin(argBlock(pubF.raw_type)).bytes===648);
  check("forward","Documented original eleven callers exact",argBlock(pubF.raw_type)===apiF.original_argument_block&&argBlock(pubF.raw_type)===reuse.original_eleven_callers);
  check("forward","No ninth coordinate in caller block",!/\bs\s+8\b|\(L - 9\)/.test(argBlock(pubF.raw_type)));
  const expectedGuard="s 5 = 1 → (iterPairs s L 6).2 4 = 18 → s 6 = 9 → s 7 = 9 →";
  check("forward","Four existing implication guards exact",pubF.type.includes(expectedGuard)&&pubOldF.type.includes(expectedGuard));
  check("forward","Exact five-value support and two correlations",pubF.type.endsWith("(s 8 = 9 ∨ s 8 = 14 ∨ s 8 = 16 ∨ s 8 = 17 ∨ s 8 = 18) ∧\n    (s 8 = 16 → carry s (L - 9) = 1) ∧\n    (s 8 ≤ 11 → s 8 = 9)"));
  check("forward","Full provider type retains all four inner let assignments",pubOldF.type===apiF.provider_argument_maps.eighth_profile.provider_full_type&&pubOldF.type===providerReview.full_public_types[apiF.provider_argument_maps.eighth_profile.endpoint]&&(pubOldF.type.match(/:=/g)||[]).length===4);
  check("forward","Full provider audit type retained",body("forward_provider_audit").includes("example"+pubOldF.raw_type+":="));
  check("forward","Provider applied with exact 15 same-row arguments",pubF.proof.includes("s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hs5 hq4 hs6 hs7"));
  check("forward","Accepted alignment gets exact seven arguments",pubF.proof.includes("s L ha hL hclock6 hheads hthird).1"));
  check("forward","All 16 new scalar helper declarations present",reuse.new_helper_names.length===16&&reuse.new_helper_names.every(n=>curF.some(d=>d.name===n&&d.private)));
  check("forward","New helper block exact",body("forward_source").includes(reuse.new_helper_source));
  const core=curF.find(x=>x.name==="initial_ninth_support_of_rows");
  check("forward","New abstract core exact",core.body+"\n"===reuse.abstract_core);
  check("forward","New public wrapper plus documentation exact",body("forward_source").includes(reuse.public_wrapper)&&declarations(reuse.public_wrapper)[0]?.body===pubF.body);
  check("forward","No iterPairs or omega in opaque-row core",!/\b(?:iterPairs|omega)\b/.test(maskLean(core.body)));
  check("forward","No omega in public wrapper",!/\bomega\b/.test(maskLean(pubF.proof)));
  check("forward","Actual row and cut aliases exact",["let V : Nat → Nat := fun k => R k 7","let X : Nat → Nat := fun k => R k 8","let G : Nat → Nat := fun k => carry (R k) (W k - 8)","let H : Nat → Nat := fun k => carry (R k) (W k - 9)"].every(x=>core.body.includes(x)));
  check("forward","Actual row successor supplied by rfl",pubF.proof.includes("have hnext (k : Nat) : R (k + 1) = nextColumns (R k) (W k) := rfl"));
  check("forward","Width9 derived from provider and monotone history",pubF.proof.includes("Nat.le_trans hL9 (history_width_ge s L k)"));
  check("forward","Correlated G4/G5/G6 supplied unchanged",core.body.includes("change G 4 = 1 → G 5 = 1 ∧ G 6 = 1 at hG4one")&&pubF.proof.includes("hG0 hG1 hG2 hV1 hV2 hV3 hV4 hV5 hG4one"));
  check("forward","Six actual low carries proved locally",["hl08","hl18","hl28","hl38","hl48","hl58"].every(x=>core.body.includes("have "+x)));
  check("forward","Six actual ninth emissions present",["hX1","hX2","hX3","hX4","hX5","hX6"].every(x=>core.body.includes("have "+x)));
  check("forward","Contradictions use same G5 and G6 cut facts",core.body.includes("Nat.zero_ne_one (hG50.symm.trans hG51)")&&core.body.includes("Nat.zero_ne_one (hG60.symm.trans hG61)"));
  check("forward","Complete declaration accounting",curF.length===6+16+1+1&&curF.filter(d=>d.private).length===23);
  const assembled=reuse.full_source_assembly.header+reuse.copied_helpers.map(x=>x.body).join("\n")+"\n"+reuse.new_helper_source+reuse.abstract_core+"\n"+reuse.public_wrapper+"\nend "+apiF.module+"\n";
  check("forward","Complete source assembly from retained exact blocks",assembled===body("forward_source"));
  check("forward","Provider has no circular reference to new Ninth module",!body("forward_provider_source").includes("OuterElevenNineNineNineNinthProfile"));
  check("forward","Source options unchanged from provider",eq(body("forward_source").match(/^set_option .*$/gm),body("forward_provider_source").match(/^set_option .*$/gm)));
  for(const lane of ["incoming","forward"]){out[lane].checks=groups[lane];out[lane].checks_passed=groups[lane].filter(x=>x.result==="PASS").length;out[lane].checks_failed=groups[lane].filter(x=>x.result==="FAIL").length;}
  return out;
}