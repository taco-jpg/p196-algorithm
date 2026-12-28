"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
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
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].split(/^end /m)[0].trim();
  const c=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}





function run(input,H){
 const checks=[];const check=(id,ok,detail="")=>checks.push({id,pass:!!ok,detail});
 const R=Object.fromEntries(input.records.map(r=>[r.name,r]));
 const C=n=>{if(!R[n])throw Error("missing complete input "+n);return R[n].content;};
 const J=n=>JSON.parse(C(n));
 for(const r of input.records)check("input:"+r.name,pinEq(H(r.content),r.pin)&&r.complete===true);
 const source=C("core:sources/TenThirteenSixteenReturnFrontier.lean.txt");
 const audit=C("core:sources/ImportedAudit.lean.txt");
 const api=J("binding:API_BINDINGS.json"),binding=J("binding:ACTUAL_SOURCE_BINDING.json");
 const mod="P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier";
 const ex=extract(source,audit,mod),by=Object.fromEntries(ex.declarations.map(d=>[d.name,d]));
 check("source.pin",pinEq(H(source),api.source));
 check("audit.pin",pinEq(H(audit),api.audit));
 check("status.source_only",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&binding.native_acceptance===false);
 check("source.origin",api.source_origin===input.source_commit&&api.source_origin_commit===input.source_commit&&api.source.commit===input.source_commit);
 check("audit.origin",api.audit_origin===input.source_commit&&api.audit_origin_commit===input.source_commit&&api.audit.commit===input.source_commit);
 check("binding.source.audit",same(binding.source,api.source)&&same(binding.audit,api.audit));
 check("binding.identity",binding.reviewed_commit===input.source_commit&&binding.source_origin===input.source_commit&&binding.audit_origin===input.source_commit);
 check("source.imports",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"]));
 check("audit.import","import "+mod===audit.split("\n")[0]);
 check("declarations.count",ex.declarations.length===32&&ex.declarations.filter(d=>d.private).length===30);
 check("public.count",ex.endpoints.length===2&&api.full_endpoint_count===2&&api.explicit_imported_types===2);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  check("api.map:"+k,same(api[k],ex[k]));
  check("binding.map:"+k,same(binding[k],ex[k]));
 }
 for(const n of ex.endpoints){
  check("import.full_raw:"+n,ex.raw_public_types[n]===ex.raw_expanded_types[n]);
  check("import.full_trimmed:"+n,ex.full_public_types[n]===ex.full_expanded_types[n]);
  check("import.call:"+n,ex.calls[n].name===n&&same(ex.calls[n].args,ex.argument_order[n])&&ex.explicit_argument_counts[n]===8);
  check("source.print:"+n,source.split("#print axioms "+n).length===2);
  check("audit.print:"+n,audit.split("#print axioms "+n).length===2);
 }
 check("raw.lengths",same(ex.endpoints.map(n=>H(ex.raw_public_types[n]).bytes),[2436,211]));
 check("no.placeholders",!/^\s*(?:axiom|sorry|admit)\b/m.test(source)&&!source.includes("by_contra")&&!source.includes("norm_num"));
 const donor=J("core:DONOR_BINDINGS.json");
 check("literal.count",donor.literal.length===19);
 for(const d of donor.literal){
  const origin=input.records.find(r=>r.ref===d.origin.commit&&r.path===d.origin.path);
  const od=origin&&declarations(origin.content).find(z=>z.name===d.name);
  check("literal:"+d.name,!!od&&by[d.name].text===od.text&&pinEq(H(od.text),d.declaration_pin));
 }
 const ad=donor.adapted[0],old=declarations(C("donor_811a")).find(d=>d.name==="five_six_sixteen_forces_nongrowing").text;
 const adapted=old.replace("five_six_sixteen_forces_nongrowing","five_six_eighteen_forces_nongrowing").replace("(h2 : nextColumns p L 2 = 16)","(h2 : nextColumns p L 2 = 18)");
 check("adapted.exact_two_frames",ad.old===old&&ad.new===adapted&&by.five_six_eighteen_forces_nongrowing.text===adapted);
 check("adapted.inverse",adapted.replace("five_six_eighteen_forces_nongrowing","five_six_sixteen_forces_nongrowing").replace("(h2 : nextColumns p L 2 = 18)","(h2 : nextColumns p L 2 = 16)")===old);
 const br=J("bound_api"),gr=J("bound_genuine"),bn=br.module+".actual196_one_six_fourteen_fourth_ge_eight",bx=extract(C("bound_source"),C("bound_audit"),br.module);
 check("bound.source.pin",pinEq(H(C("bound_source")),br.source_pin));
 check("bound.audit.pin",pinEq(H(C("bound_audit")),br.audit_pin));
 check("bound.complete_interface",bx.raw_public_types[bn]===br.raw_public_types[bn]&&bx.raw_expanded_types[bn]===br.raw_expanded_types[bn]);
 check("bound.imported_caller",same(bx.calls[bn].args,["k","W","d","hcanon","hW","h0","h1","h2"]));
 check("bound.current_genuine",gr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&gr.source_origin_commit===br.source_origin_commit&&gr.audit_origin_commit===br.audit_origin_commit);
 check("bound.genuine_full_type",gr.raw_public_types[bn]===br.raw_public_types[bn]);
 for(const [g,s] of [["genuine_b30f","donor_b30f"],["genuine_811a","donor_811a"],["genuine_full_a0","full_a0"]]){
  const j=J(g);check("reused.genuine:"+g,j.status==="SOURCE_API_PASS_NATIVE_PENDING"&&j.source.git_blob===H(C(s)).git_blob);
 }
 const main=by.actual196_ten_thirteen_sixteen_return_frontier.text,typ=ex.raw_public_types[ex.endpoints[0]],body=main.slice(main.indexOf(":="));
 const norm=s=>s.replace(/\s+/g,"");
 check("main.no_fourth_premise",typ.slice(0,typ.indexOf("columnSum d W 3 = 9")).includes("(h2 : columnSum d W 2 = 16)")&&!typ.includes("(h3 :"));
 check("main.selected_fourth",typ.includes("columnSum d W 3 = 9"));
 check("main.three_actual_predecessors",(body.match(/actual_predecessor /g)||[]).length===3);
 check("main.three_width_identities",["have hLpW : Lp = W := hpwidth.symm.trans hpnext","have hLqW : Lq = W := hqwidth.symm.trans hqnext","have hLrW : Lr = W := hrwidth.symm.trans hrnext"].every(s=>body.includes(s)));
 const rows=[
 {s:"p",clock:"k-1",prev:"d",cols:"5,6,18,9",low:"0,0,0,1,1",high:"0,0,1,0,0"},
 {s:"q",clock:"(k-1)-1",prev:"p",cols:"2,13,8,9",low:"0,0,1,0,0",high:"0,1,0,1,1"},
 {s:"r",clock:"((k-1)-1)-1",prev:"q",cols:"1,6,14,9",low:"0,0,0,1,1",high:"0,0,1,0,0"}];
 const nt=norm(typ);
 for(const r of rows){
  check("same."+r.s+".canonical",nt.includes(norm("Canonical (orbit 196 ("+r.clock+")) "+r.s+" W")));
  check("same."+r.s+".admissible",nt.includes(norm("Admissible W (columnSum "+r.s+" W)")));
  check("same."+r.s+".width",nt.includes(norm("nextWidth (columnSum "+r.s+" W) W = W")));
  check("same."+r.s+".join",nt.includes(norm("(∀ i : Nat, i < W → nextColumns (columnSum "+r.s+" W) W i = columnSum "+r.prev+" W i)")));
  check("same."+r.s+".nongrowing",nt.includes(norm("carry (columnSum "+r.s+" W) W = 0")));
  check("same."+r.s+".columns",nt.includes(norm("["+[0,1,2,3].map(i=>"columnSum "+r.s+" W "+i).join(",")+"] = ["+r.cols+"]")));
  check("same."+r.s+".low",nt.includes(norm("["+[0,1,2,3,4].map(i=>"carry (columnSum "+r.s+" W) "+i).join(",")+"] = ["+r.low+"]")));
  check("same."+r.s+".high",nt.includes(norm("["+["W","(W-1)","(W-2)","(W-3)","(W-4)"].map(i=>"carry (columnSum "+r.s+" W) "+i).join(",")+"] = ["+r.high+"]")));
 }
 check("clock.full_strict",["k-1 < k","(k-1)-1 < k-1","((k-1)-1)-1 < (k-1)-1","((k-1)-1)-1 < k"].every(v=>typ.includes(v)));
 check("clock.no_width_clock_strengthening",!typ.includes("15 ≤ k")&&!typ.includes("10 ≤ W"));
 check("clock.isolated_helper",body.includes("Nat.lt_trans hkqlt (Nat.lt_trans hkplt hklt)")&&by.preceding_clock_lt.text.includes("(hk : 0 < k) : k-1 < k"));
 check("actual.lower_same_r",body.includes("(((k-1)-1)-1) W r hrcanon hW hr0 hr1 hr2"));
 check("selection.p_to_q_bound",body.includes("ng_zero_one_bounded_input_le_fourteen _ _ _ _ hqcell hp3upper"));
 check("selection.actual_wrap",body.includes("ng_one_zero_actual_lower_selects_wrap _ _ _ _ hrcell hr3lower hq3upper"));
 check("selection.forward_cells",body.includes("simpa only [hq3] using hqcell")&&body.includes("simpa only [hp3] using hpcell"));
 check("selection.no_let_substitution",!body.includes("let ")&&!body.includes("rcases")&&["subst Lp","subst Lq","subst Lr"].every(z=>body.includes(z)));
 check("selection.scalar_projection",by.actual196_ten_thirteen_sixteen_fourth_eq_nine.text.endsWith("k W d hcanon hW h0 h1 h2).1"));
 const red=J("core:SAME_HISTORY_REDUCTION.json");
 check("documented.rows",same(red.rows.map(r=>r.columns),[[10,13,16,9],[5,6,18,9],[2,13,8,9],[1,6,14,9]]));
 check("documented.native_pending",red.status==="SOURCE_ONLY_UNCOMPILED"&&red.native_processes===0&&red.new_scalar_census_executions===0);
 check("destination.not_imported",!source.includes("import P196.Actual196NongrowthAdjacency.OneSixFourteenNineReturnFrontier"));
 const t40=J("task40_api"),t40x=extract(C("task40_source"),C("task40_audit"),t40.module);
 check("destination.full_interface_held",same(t40x.full_public_types,t40.full_public_types));
 check("destination.status_qualified",J("task40_status").source_api_genuine===false&&J("task40_status").native_acceptance===false);
 const cg=J("binding:CORE_READBACK.json");
 check("core.actual_parent",cg.actual_git.commit.parents.length===1&&cg.actual_git.commit.parents[0].sha===input.source_parent);
 check("core.actual_source",cg.actual_git.commit.sha===input.source_commit&&cg.source_tree===binding.source_tree&&cg.source_subtree===binding.source_subtree);
 for(const [p,e] of Object.entries(cg.actual_git.leaves)){const r=R["core:"+p];check("core.actual_leaf:"+p,!!r&&e.sha===H(r.content).git_blob&&e.size===H(r.content).bytes);}
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-author-source-api-checks-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,input_checks:input.records.length,source_checks:checks.length-input.records.length,checks,failures,native_acceptance:false,lean_execution:false,scalar_census:false,independent_review:false};
}
if(typeof module!=="undefined")module.exports={run};
