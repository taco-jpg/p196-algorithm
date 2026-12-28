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
function run(inputs,api,H){
 const checks=[];function ck(n,v){checks.push({name:n,ok:!!v});}function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const R=Object.fromEntries(inputs.references.map(r=>[r.name,r]));
 ck("seven whole ordinary inputs",inputs.references.length===7&&Object.keys(R).length===7);
 for(const r of inputs.references){const h=H(r.content);ck("whole body "+r.name,r.complete===true&&["bytes","sha256","git_blob"].every(k=>h[k]===r.hash[k]));ck("immutable origin "+r.name,/^[a-f0-9]{40}$/.test(r.ref)&&r.path.startsWith("research/checkpoints/"));}
 const s=R.source.content,a=R.audit.content,ns="P196.Actual196NongrowthAdjacency.TenTwoFiveNineIncoming";
 const A=extractNative119(s,a,ns),endpoint=ns+".actual196_ten_two_five_nine_incoming";
 ck("one public/full imported type",eq(A.public_names,[endpoint])&&A.example_count===1);
 ck("seventeen private declarations",A.private_names.length===17);
 ck("exact raw1814/full1808",H(A.raw_public_types[endpoint]).bytes===1814&&H(A.full_public_types[endpoint]).bytes===1808);
 ck("whole raw public/imported equality",A.raw_public_types[endpoint]===A.raw_expanded_types[endpoint]);
 ck("all nine exact callers",eq(A.calls[endpoint].args,["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&A.calls[endpoint].endpoint===endpoint);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])ck("complete API "+k,eq(A[k],api[k]));
 ck("numeric explicit imported1",api.explicit_imported_types===1);
 ck("correct actual source origin",api.source_origin===R.source.ref&&api.source.commit===R.source.ref&&api.source.path===R.source.path);
 ck("correct actual audit origin",api.audit_origin===R.audit.ref&&api.audit.commit===R.audit.ref&&api.audit.path===R.audit.path);
 for(const[role,r]of [["source",R.source],["audit",R.audit]])ck("complete "+role+" pin",["bytes","sha256","git_blob"].every(k=>api[role][k]===r.hash[k]));
 ck("only Foundation/Prefix imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("exact current audit import",a.startsWith("import "+ns+"\n"));
 ck("no placeholder/axiom/unsupported tactic",!(/\b(?:sorry|admit|by_contra|norm_num|native_decide)\b|^\s*axiom\s/m.test(s+a)));
 ck("source pending marker",s.includes("SOURCE_ONLY_UNCOMPILED")&&api.native_acceptance===false&&api.independent_review==="PENDING");
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("exact option "+opt,s.includes(opt)&&a.includes(opt));
 ck("source/audit axiom commands",s.includes("#print axioms actual196_ten_two_five_nine_incoming")&&a.includes("#print axioms "+endpoint));
 ck("thirteen literal declarations",api.literal_copied_declarations.length===13);
 for(const b of api.literal_copied_declarations){
  const donor=b.name==="two_eleven_nine_third_scalar"?R.ng_nine_donor:R.utility_donor,body=declarationBody(s,b.name);
  ck("literal donor "+b.name,body===declarationBody(donor.content,b.name));
  ck("exact donor binding "+b.name,b.commit===donor.ref&&b.path===donor.path&&["bytes","sha256","git_blob"].every(k=>b[k]===H(body)[k])&&b.literal===true);
 }
 ck("current measured repair leaves reused NG scalar literal",declarationBody(R.current_ng_nine_copy.content,"two_eleven_nine_third_scalar")===declarationBody(s,"two_eleven_nine_third_scalar"));
 const ng=declarationBody(s,"nongrowing_ten_two_five_nine_profile"),g=declarationBody(s,"growing_ten_two_five_nine_profile"),f=declarationBody(s,"actual196_ten_two_five_nine_incoming");
 ck("NG exact row",["p 0 = 5","p 1 = 1","p 2 = 2","p 3 = 9+5*e"].every(t=>ng.includes(t)));
 ck("NG both wraps retained",ng.includes("let e := carry p 4")&&ng.includes("have heb : e ≤ 1")&&ng.includes("two_eleven_nine_third_scalar"));
 ck("NG complete low/high vectors",ng.includes("= [0,0,0,0,e]")&&ng.includes("[0,0,0,1,1]"));
 ck("NG four exact cells",(ng.match(/ng_cell p L /g)||[]).length===4);
 ck("NG width4/5/6 reflection",["hnot4","hnot5","hnot6"].every(t=>ng.includes("have "+t+" :")));
 ck("NG width7 carry conflict",ng.includes("have hnot7 : L ≠ 7")&&ng.includes("have hc3 : carry p 3 = 1")&&ng.includes("using hh4")&&ng.includes("change carry p 3 = 0 at hl3"));
 ck("NG width8 boundary",ng.includes("(L = 8 → e = 1)")&&ng.includes("simpa only [hL8,Nat.reduceSub] using hh4"));
 ck("G exact head/second",g.includes("have hp0 : p 0 = 9")&&g.includes("have hp1 : p 1 = 12"));
 ck("G exact third/fourth row",g.includes("p 2 = 2+9*a")&&g.includes("p 3 = 7+9*b"));
 ck("G all reflected bits retained",["let a := carry p (L-2)","let b := carry p (L-3)","let c := carry p (L-4)"].every(t=>g.includes(t)));
 ck("G both complete carry vectors",g.includes("= [0,0,1,a,b]")&&g.includes("[1,1,a,b,c]"));
 ck("G width7 parity and carry correlation",g.includes("ha.2.2.2.2 3")&&g.includes("have hc3 : carry p 3 = c")&&g.includes("hc3.symm.trans hl3"));
 ck("G width8 carry correlation",g.includes("(L = 8 → b = c)")&&g.includes("hl4.symm.trans hc4"));
 ck("actual SAME canonical extraction",f.includes("actual_predecessor k W d hk hcanon hW")&&f.includes("Canonical (orbit 196 (k-1)) p L"));
 ck("actual all four column joins",[0,1,2,3].every(i=>f.includes("(hjoin "+i+" (by omega)).trans h"+i)));
 ck("actual shared complete join",f.includes("∀ i : Nat, i < W")&&f.includes("nextColumns (columnSum p L) L i = columnSum d W i"));
 ck("actual both incoming branches",f.includes("Or.inl ?_")&&f.includes("Or.inr ?_")&&f.includes("if_pos hng")&&f.includes("if_neg hng"));
 ck("actual width branches retained",f.includes("L = W ∧ carry (columnSum p L) L = 0 ∧ 8 ≤ L")&&f.includes("L+1 = W ∧ carry (columnSum p L) L = 1"));
 ck("actual common W8/L7 boundary",f.includes("8 ≤ W ∧ 0 < k ∧ (k-1) < k")&&f.includes("Admissible L (columnSum p L) ∧ 7 ≤ L"));
 ck("actual both NG fourth choices present",f.includes("[5,1,2,9+5*e]")&&f.includes("∃ e : Nat, e ≤ 1"));
 ck("actual all G bit choices present",f.includes("∃ a b c : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1"));
 ck("actual exact G width guards",f.includes("(L = 7 → b = 1 ∧ c = a) ∧ (L = 8 → b = c)"));
 const failed=checks.filter(c=>!c.ok);return {schema:"p196-author-source-check-results-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,native_compilation_performed:false,scalar_enumeration_performed:false};
}
module.exports={run};
