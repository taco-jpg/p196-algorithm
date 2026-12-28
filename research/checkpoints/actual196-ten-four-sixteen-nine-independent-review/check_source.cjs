"use strict";
function decl(s,name){const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),m=new RegExp("^(?:private )?(?:theorem|def) "+escaped+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return (n?rest.slice(0,n.index):rest).trim();}

function verify(T,E,V,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),J=k=>JSON.parse(T[k]);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const e of E)ck("whole reference:"+e.key,eq(H(T[e.key]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));
 const api=J("api"),binding=J("ACTUAL_SOURCE_BINDING.json"),deps=J("DEPENDENCY_BINDINGS.json"),donors=J("DONOR_BINDINGS.json"),g=J("prior_genuine"),dg=J("donor_genuine"),receipt=J("receipt"),source=T.source,audit=T.audit;
 const module="P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier",core="677d32011766f86de2cd7d2478bacf6a4a888d57";
 ck("actual source core",V.core.sha===core&&api.reviewed_commit===core&&binding.reviewed_commit===core);
 ck("source actual tree and parent",V.core.tree.sha===binding.source_tree&&eq(V.core.parents.map(p=>p.sha),[binding.source_parent]));
 ck("actual binding parent",V.binding.sha==="a92fb4b2158aff5e2f57617e8caec880b43c6f1a"&&eq(V.binding.parents.map(p=>p.sha),[core]));
 ck("author final actual",V.author_final.sha==="7726c3e575831fa90221bb374c01dc81670ae402"&&eq(V.author_final.parents.map(p=>p.sha),["b8e4bd1fcd942acae7d6f0d5dfa96a86b21e9ef6"]));
 for(const [role,text]of [["source",source],["audit",audit]]){
  const pin=H(text),leaf=V.paths[role==="source"?"coreSource":"coreAudit"].leaf,final=V.paths[role==="source"?"finalSource":"finalAudit"].leaf;
  ck("actual source/final leaf:"+role,leaf.sha===pin.git_blob&&final.sha===pin.git_blob);
  for(const record of [api,binding]) {
   ck("origin aliases:"+role+":"+record.schema,record[role+"_origin"]===core&&record[role+"_origin_commit"]===core&&record[role].commit===core);
   ck("complete pin:"+role+":"+record.schema,["bytes","sha256","git_blob"].every(k=>record[role][k]===pin[k])&&record[role].path.endsWith(role==="source"?"/sources/TenFourSixteenNineReturnFrontier.lean.txt":"/sources/ImportedAudit.lean.txt"));
  }
 }
 const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("exact direct imports",eq(imports,deps.imports)&&eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier"]));
 ck("exact namespace/open",source.includes("namespace "+module+"\n")&&source.includes("open DecimalDigits FoldedDecimal Lychrel196"));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("explicit source option:"+option,source.split(option).length-1===1);
 ck("no proof holes or unsafe native axioms",!/\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool)\b/.test(source+"\n"+audit)&&!/^(?:axiom|constant|unsafe)\b/m.test(source));
 ck("no by_contra compatibility site",!/\bby_contra\b/.test(source));
 ck("twenty-four exact donor declarations",donors.literal.length===24&&new Set(donors.literal.map(d=>d.name)).size===24);
 for(const d of donors.literal){
  ck("literal full donor declaration:"+d.name,decl(source,d.name)===decl(T.donor_source,d.name));
  ck("literal declaration pin:"+d.name,eq(H(decl(source,d.name)),d.declaration_pin));
  ck("immutable donor origin:"+d.name,d.origin.commit===deps.literal_donor.source.commit&&eq({bytes:d.origin.bytes,sha256:d.origin.sha256,git_blob:d.origin.git_blob},H(T.donor_source)));
 }
 ck("donor genuine preserved",dg.schema==="p196-independent-source-api-review-v1"&&dg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dg.reviewed_commit===deps.literal_donor.source.commit&&dg.source.git_blob===H(T.donor_source).git_blob&&dg.native_acceptance===false);
 ck("one complete adapted donor",donors.adapted.length===1);
 for(const d of donors.adapted){
  ck("adapted exact before/after",d.old===decl(T.donor_source,d.original_name)&&d.new===decl(source,d.name));
  let made=d.old;
  for(const [before,after]of d.frames){ck("adapted nonempty frame:"+before,made.includes(before)&&before!==after);made=made.split(before).join(after);}
  ck("adapted complete forward equality",made===d.new);
  let rev=d.new;for(const [before,after]of [...d.frames].reverse())rev=rev.split(after).join(before);
  ck("adapted complete reverse equality",rev===d.old);
 }
 function types(text,kind,prefix){
  const out={},matches=[...text.matchAll(kind==="public"?/^theorem ([A-Za-z0-9_]+)\b/gm:/^example\b/gm)];
  matches.forEach((m,i)=>{const end=text.indexOf(":=",m.index+m[0].length);if(end<0)throw Error("missing proof delimiter");out[kind==="public"?prefix+"."+m[1]:i]=text.slice(m.index+m[0].length,end);});return out;
 }
 const rawPublic=types(source,"public",module),names=Object.keys(rawPublic),rawExamples=Object.values(types(audit,"examples",""));
 ck("exact two public and imported endpoints",names.length===2&&rawExamples.length===2&&api.full_endpoint_count===2&&api.explicit_imported_types===2);
 const rawExpanded=Object.fromEntries(names.map((n,i)=>[n,rawExamples[i]])),fullPublic=Object.fromEntries(names.map(n=>[n,rawPublic[n].trim()])),fullExpanded=Object.fromEntries(names.map(n=>[n,rawExpanded[n].trim()]));
 const maps={raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded};
 for(const [field,value]of Object.entries(maps)){ck("complete API map:"+field,eq(api[field],value));ck("complete binding map:"+field,eq(binding[field],value));}
 ck("all complete public/audit types identical",eq(fullPublic,fullExpanded));
 function args(raw){let s=raw.trimStart(),out=[];while(s.startsWith("(")){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i;break;}}if(end<0)throw Error("unclosed binder");out.push(...s.slice(1,end).split(":")[0].trim().split(/\s+/));s=s.slice(end+1).trimStart();}return out;}

 for(const n of names){
  const callers=args(rawPublic[n]);
  ck("nine explicit callers:"+n,eq(callers,["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&eq(api.argument_order[n],callers)&&api.explicit_argument_counts[n]===9);
  ck("binding complete caller map:"+n,eq(binding.argument_order[n],callers)&&binding.explicit_argument_counts[n]===9);
  ck("exact full imported application:"+n,audit.includes(n+" "+callers.join(" ")));
  ck("source explicit axiom print:"+n,source.split("#print axioms "+n).length-1===1);
  ck("audit explicit axiom print:"+n,audit.split("#print axioms "+n).length-1===1);
 }
 ck("raw API byte lengths",eq(names.map(n=>H(rawPublic[n]).bytes),[1168,3326]));
 ck("current import genuine exact",g.reviewed_commit===deps.research_import.source.commit&&g.source.git_blob===H(T.e707_source).git_blob&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.independent_review===true&&g.native_acceptance===false);
 const imported=types(T.e707_source,"public",deps.research_import.module)[deps.research_import.endpoint];
 ck("exact e707 imported public type",imported===deps.research_import.raw_type&&g.raw_public_types[deps.research_import.endpoint]===imported);
 ck("same exact import callers",eq(deps.research_import.callers,["k","W","d","hcanon","hW","h0","h1","h2"]));
 const incoming=decl(source,"actual196_one_five_eleven_fifteen_incoming"),frontier=decl(source,"actual196_ten_four_sixteen_nine_return_frontier"),physical=decl(source,"one_five_eleven_fifteen_physical"),growth=decl(source,"ten_four_sixteen_forces_nongrowing");
 ck("initial growing alternative explicitly excluded",growth.includes("growing_head p L 10")&&growth.includes("have hp0 : p 0 = 9")&&growth.includes("have hr : (14+carry p (L-2))%10 ≤ 5")&&growth.includes("rw [h2,hp1] at he2"));
 for(const [name,prefix,low,high]of [
 ["incoming_ten_four_sixteen_nine_profile","[5,2,8,4]","[0,0,0,0,0]","[0,0,0,0,1]"],
 ["incoming_five_two_eight_four_profile","[2,11,3,12]","[0,0,1,0,1]","[0,1,0,1,0]"],
 ["incoming_two_eleven_three_twelve_profile","[1,5,11,15]","[0,0,0,1,1]","[0,0,1,1,1]"]]){
  const d=decl(source,name);ck("complete NG profile:"+name,d.includes(prefix)&&d.includes(low)&&d.includes(high)&&d.includes("carry p L = 0 ∧ nextWidth p L = L"));
 }
 ck("physical small-width exclusions",physical.includes("L = 4 ∨ L = 5 ∨ L = 6")&&physical.includes("ha.2.2.2.1 0")&&physical.includes("ha.2.2.2.1 1")&&physical.includes("ha.2.2.2.1 2"));
 ck("central parity and overlaps retained",physical.includes("ha.2.2.2.2 3")&&physical.includes("(L = 7 → c = 0 ∧ t = b)")&&physical.includes("(L = 8 → c = t)"));
 ck("all terminal bits and carry vectors retained",physical.includes("[10,4+9*a,7+9*b,8+9*c]")&&physical.includes("[0,1,a,b,c]")&&physical.includes("[1,a,b,c,t]"));
 ck("same canonical import application",incoming.includes("(k-1) L p hcanP hL5 hcols.1 hp1 hp2")&&incoming.includes("both_bits_of_sum_gt_one a b hab hbb hgood")&&incoming.includes("hcols.2.2.2.symm.trans hbad"));
 ck("both low and high fourth cases retained",incoming.includes("eight_plus_nine_ne_nine c")&&!incoming.includes("hcb : c ="));
 const full=fullPublic[names[1]];
 for(const fragment of ["Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r W","Canonical (orbit 196 (k-4)) s L","k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3","7 ≤ L ∧ L+1 = W ∧ L = W-1","[10,4+9*a,7+9*b,8+9*c]","(L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) ∧ a+b ≤ 1"])ck("complete actual history clause:"+fragment,full.includes(fragment));
 ck("four full pointwise joins retained",(full.match(/∀ i : Nat, i < W/g)||[]).length===4);
 ck("no lost same-row return witness",frontier.includes("actual196_one_five_eleven_fifteen_incoming (k-3) W r hcanR hW")&&frontier.includes("s,L,a,b,c,t,hcanS,haS,hL7,hLW,hLsub,hnextS,hjoinS"));
 const diagnostics=[];
 for(const [name,lo,hi,y,target]of [["ng_one_zero_eight",1,0,8,[3,0,1]],["ng_zero_one_four",0,1,4,[12,1,0]],["ng_zero_one_three",0,1,3,[11,1,1]],["ng_one_one_twelve",1,1,12,[15,1,1]]]){
  const valid=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b)valid.push([x,a,b]);
  diagnostics.push({name,assignments:76,valid,expected:target});ck("new finite NgCell diagnostic:"+name,valid.length===1&&eq(valid[0],target));
 }
 const valid=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++)if(c===Math.floor((x+t)/10)&&15===(x+b)%10+(7+9*b+c)%10)valid.push({x,b,c,t,pass:x===8+9*c&&Math.floor((x+b)/10)===c});
 diagnostics.push({name:"one_five_eleven_fifteen_fourth_scalar",assignments:152,valid});ck("new bounded fourth15 scalar diagnostic",valid.length>0&&valid.every(x=>x.pass));
 ck("author source-only result separately attributed",receipt.source_commit===core&&receipt.reproduction.passed===108&&receipt.reproduction.failed===0&&receipt.native_acceptance===false);
 ck("no unprovided R134 bound assumed",!imports.some(x=>/TenThirteenSeven/.test(x)));
 ck("native boundary remains explicit",api.native_acceptance===false&&binding.native_acceptance===false&&deps.qualification.includes("require native compilation"));
 return {schema:"p196-root95-ten-four-sixteen-nine-current-review-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,maps,endpoints:names,diagnostics,reference_count:E.length,reference_bytes:E.reduce((n,e)=>n+e.bytes,0),native_acceptance:false,old_suites_reexecuted:0,author_checks_reexecuted:0};
}
module.exports={verify};
