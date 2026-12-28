"use strict";
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}


function run(input,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,audit,api,donor,donor_acceptance,literal_helpers}=input;
 const x=extract(source,audit,api.module),ds=x.declarations,dd=declarations(donor.content);
 ck("current source pin",pinEq(H(source),api.source));
 ck("current audit pin",pinEq(H(audit),api.audit));
 ck("actual current source origin",api.source_origin===input.current_core);
 ck("actual current audit origin",api.audit_origin===input.current_core);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])
  ck("complete current API "+k,same(x[k],api[k]));
 ck("all full imported types exact",same(x.full_public_types,x.full_expanded_types));
 ck("all raw imported types exact",same(x.raw_public_types,x.raw_expanded_types));
 ck("exact three expanded endpoints",x.endpoints.length===3&&api.explicit_imported_types===3);
 ck("complete raw UTF8 lengths",same(x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),[197,211,222]));
 ck("complete trimmed UTF8 lengths",same(x.endpoints.map(n=>H(x.full_public_types[n]).bytes),[191,205,216]));
 ck("exact caller counts",same(x.endpoints.map(n=>x.explicit_argument_counts[n]),[7,8,9]));
 for(const n of x.endpoints)ck("full direct imported call "+n,x.calls[n].name===n&&same(x.calls[n].args,x.argument_order[n]));
 ck("exact direct import closure",same([...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),api.imports)&&same(api.imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("unique declaration inventory",ds.length===33&&new Set(ds.map(d=>d.name)).size===33);
 ck("twenty literal donor declarations",literal_helpers.length===20);
 for(const n of literal_helpers)ck("literal accepted donor "+n,ds.find(d=>d.name===n)?.text===dd.find(d=>d.name===n)?.text);
 const accepted=JSON.parse(donor_acceptance.content);
 ck("ordinary accepted donor authority",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 ck("accepted exact donor source",accepted.source_sha256===donor.hash.sha256&&accepted.source_bytes===donor.hash.bytes&&accepted.original_source_packet_commit===donor.ref);
 const get=n=>ds.find(d=>d.name===n).text;
 ck("reflected lower bound retains both bits",get("one_five_ten_reflected_ge_five").includes("5 ≤ (6+9*b+c)%10")&&get("one_five_ten_reflected_ge_five").includes("rcases hbCases with hb0 | hb1"));
 ck("lower bound uses accepted scalar APIs",get("admissible_one_five_ten_fourth_ge_five").includes("one_five_second_scalar (p 1) a b")&&get("admissible_one_five_ten_fourth_ge_five").includes("one_five_ten_third_scalar (p 2) a b c"));
 ck("physical lower bound transports the same fourth emission",get("admissible_one_five_ten_fourth_ge_five").includes("change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3"));
 ck("actual lower bound has canonical predecessor and full join",get("actual196_one_five_ten_fourth_ge_five").includes("obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor")&&get("actual196_one_five_ten_fourth_ge_five").includes("rw [hjoin 3 (by omega)] at hbound"));
 ck("growing first alternative contradicted by third contribution",get("ten_four_three_forces_nongrowing").includes("have hright : 4 ≤ (14+b)%10")&&get("ten_four_three_forces_nongrowing").includes("rw [h2,hp1,hl2] at he2"));
 ck("fourth nine wrap retains both x values",get("ng_zero_one_nine_wrap").includes("x = 9+5*a ∧ b = 1")&&get("ng_zero_one_nine_wrap").includes("rcases haCases with ha0 | ha1"));
 ck("first wrap bit is the SAME actual carry4",get("incoming_ten_four_three_nine_profile").includes("refine ⟨carry p 4,he,hng,?_,?_,?_⟩")&&get("incoming_ten_four_three_nine_profile").includes("[5,2,1,9+5*e]"));
 ck("first complete carry vectors retained",get("incoming_ten_four_three_nine_profile").includes("[0,0,0,0,e]")&&get("incoming_ten_four_three_nine_profile").includes("[0,0,0,1,1]"));
 ck("second incoming profile retains both e values",get("incoming_five_two_one_nine_plus_five_profile").includes("[2,11,0,4+3*e]")&&get("incoming_five_two_one_nine_plus_five_profile").includes("[0,0,1,0,0]")&&get("incoming_five_two_one_nine_plus_five_profile").includes("[0,1,0,0,1-e]"));
 ck("second growing exclusion is direct donor reuse",get("incoming_five_two_one_nine_plus_five_profile").includes("five_two_forces_nongrowing p L ha hL h0 h1"));
 ck("third incoming profile retains both e values",get("incoming_two_eleven_zero_four_plus_three_profile").includes("[1,5,10,1+2*e]")&&get("incoming_two_eleven_zero_four_plus_three_profile").includes("[0,0,0,1,0]")&&get("incoming_two_eleven_zero_four_plus_three_profile").includes("[0,0,1,0,1-e]"));
 ck("third growing exclusion is direct donor reuse",get("incoming_two_eleven_zero_four_plus_three_profile").includes("two_eleven_small_third_forces_nongrowing p L 0 ha hL"));
 const final=get("actual196_ten_four_three_nine_impossible");
 ck("three actual predecessor acquisitions",(final.match(/actual_predecessor /g)||[]).length===3);
 ck("three nongrowing width identifications",(final.match(/simpa only \[nextWidth,hng[PQR],if_pos rfl\] using hnext[PQR]/g)||[]).length===3);
 ck("full same first actual join",final.includes("((hjoinP 0 (by omega)).trans h0)")&&final.includes("((hjoinP 3 (by omega)).trans h3)"));
 ck("full same second actual join",final.includes("((hjoinQ 0 (by omega)).trans hp.1)")&&final.includes("((hjoinQ 3 (by omega)).trans hp.2.2.2)"));
 ck("full same third actual join",final.includes("((hjoinR 0 (by omega)).trans hq.1)")&&final.includes("((hjoinR 3 (by omega)).trans hq.2.2.2)"));
 ck("unchanged actual clock nesting",final.includes("actual_predecessor (k-1) W p")&&final.includes("actual_predecessor ((k-1)-1) W q")&&final.includes("(((k-1)-1)-1) W r hcanR hW"));
 ck("terminal actual fourth bound uses SAME row",final.includes("hr.1 hr.2.1 hr.2.2.1")&&final.includes("simpa only [hr.2.2.2] using hbound"));
 ck("pure bounded terminal contradiction",final.includes("exact terminal_small_fourth_contradiction e he hsmall")&&get("terminal_small_fourth_contradiction").includes("(hbound : 5 ≤ 1+2*e) : False"));
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 ck("all source print axioms",same(prints(source),x.endpoints));ck("all audit print axioms",same(prints(audit),x.endpoints));
 ck("no placeholder or unavailable tactic",!/\b(sorry|admit|native_decide|by_contra|norm_num)\b|^\s*axiom\s/m.test(source));
 ck("new code remains uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&input.lean_invocations===0);
 for(const r of input.ordinary_references)ck("complete ordinary reference "+r.ref+":"+r.path,r.complete&&pinEq(H(r.content),r.hash));
 return {schema:"p196-author-source-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,lean_compilation:false,mathematical_verification:"Source-only author inspection; no new Lean execution.",prior_suite_replays:0};
}
module.exports={run,extract,declarations};
