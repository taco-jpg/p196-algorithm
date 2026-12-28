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

function run(I,H){
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const R=Object.fromEntries(I.references.map(r=>[r.id,r])),get=id=>{if(!R[id])throw Error("Missing ordinary input "+id);return R[id].content;};
 for(const r of I.references){check("whole ordinary reference "+r.id,r.complete===true&&pinEq(H(r.content),r.hash));}
 const api=I.bound_api,bind=I.actual_binding,base=JSON.parse(get("core/API_BINDINGS.json"));
 const donors=JSON.parse(get("core/DONOR_BINDINGS.json")),ext=JSON.parse(get("core/TYPE_EXTENSION.json"));
 const status=JSON.parse(get("core/SOURCE_STATUS.json"));
 check("actual core identity",I.source_commit==="804f3cd48ef83d07ac0b2296c163cd80723438b8"&&I.actual_core_commit.sha===I.source_commit);
 check("sole actual parent",I.actual_core_commit.parents.length===1&&I.actual_core_commit.parents[0].sha===I.actual_parent_commit.sha&&I.actual_parent_commit.sha==="924db68939b793a4997aba9154529b13731b339e");
 const expectedPaths=I.references.filter(r=>r.id.startsWith("core/")).map(r=>r.path).sort();
 check("exact ten core additions",I.actual_parent_changes.length===10&&I.actual_parent_changes.every(c=>c.status==="ADD"&&c.before===null)&&same(I.actual_parent_changes.map(c=>c.path).sort(),expectedPaths));
 check("two modules six endpoints",api.modules.length===2&&api.explicit_imported_types===6&&api.new_module_count===2);
 check("bound exact source commit",api.source_commit===I.source_commit&&bind.source_commit===I.source_commit&&bind.source_tree===I.actual_core_commit.tree.sha);
 const normal=x=>{const y=JSON.parse(JSON.stringify(x));y.source_commit=null;for(const m of y.modules){m.source_origin=null;m.audit_origin=null;delete m.source.commit;delete m.audit.commit;}return y;};
 check("only actual origins added to full API",same(normal(api),base));
 check("binding complete API modules",same(bind.modules,api.modules));
 check("new packet remains uncompiled",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.source_api_review===false&&status.native_acceptance===false&&status.lean_compiler_invoked===false&&status.p196_status==="UNDECIDED"&&bind.native_acceptance===false&&bind.lean_invoked===false&&bind.current_runtime_modified===false);
 const rawLengths=[[177,194,189,180,232],[2780]],argCounts=[[7,8,7,7,11],[11]],actuals=[];
 for(let mi=0;mi<api.modules.length;mi++){
  const m=api.modules[mi],sr=I.references.find(r=>r.path===m.source.path),ar=I.references.find(r=>r.path===m.audit.path);
  check("current ordinary source origin "+m.module,!!sr&&sr.ref===I.source_commit&&m.source_origin===I.source_commit&&m.source.commit===I.source_commit&&pinEq(sr.hash,m.source));
  check("current ordinary audit origin "+m.module,!!ar&&ar.ref===I.source_commit&&m.audit_origin===I.source_commit&&m.audit.commit===I.source_commit&&pinEq(ar.hash,m.audit));
  const x=extract(sr.content,ar.content,m.module);actuals.push(x);
  const code=sr.content.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("exact imports "+m.module,same([...code.matchAll(/^import (.+)$/gm)].map(z=>z[1]),m.imports));
  check("exact namespace "+m.module,code.includes("namespace "+m.module)&&code.includes("end "+m.module));
  check("source options "+m.module,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(t=>code.includes("set_option "+t)));
  check("no admitted or unsafe proof "+m.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe|constant|implemented_by|extern)\b/.test(code));
  check("no unavailable tactic pattern "+m.module,!/\b(?:by_contra|norm_num)\b/.test(code)&&!/^\s+decide\s*$/m.test(code));
  check("numeric imported count "+m.module,m.explicit_imported_types===[5,1][mi]&&x.endpoints.length===m.explicit_imported_types);
  check("public endpoint names "+m.module,same(x.endpoints,m.endpoints));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete reconstructed "+k+" "+m.module,same(x[k],m[k]));
  check("complete raw UTF8 lengths "+m.module,same(x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),rawLengths[mi]));
  check("complete caller counts "+m.module,same(x.endpoints.map(n=>x.explicit_argument_counts[n]),argCounts[mi]));
  for(const n of x.endpoints){
   check("source/audit full type exact "+n,x.raw_public_types[n]===x.raw_expanded_types[n]);
   check("all imported caller binders "+n,x.calls[n].name===n&&same(x.calls[n].args,x.argument_order[n])&&same(x.calls[n],m.calls[n]));
   check("source axiom print "+n,sr.content.split("#print axioms "+n).length===2);
   check("audit axiom print "+n,ar.content.split("#print axioms "+n).length===2);
  }
 }
 const d=Object.fromEntries(actuals[0].declarations.map(z=>[z.name,z.text]));
 check("exact new declaration inventory",actuals[0].declarations.length===21&&actuals[0].declarations.filter(z=>z.private).length===16&&actuals[1].declarations.length===1);
 check("fifteen literal donor declarations",donors.declaration_count===15&&donors.declarations.length===15);
 for(const row of donors.declarations){
  const id=row.source_commit==="a4f09476a9f76f606b7750b5ff665245da360efa"?"donor/task26":"donor/task44",r=R[id];
  const old=declarations(r.content).find(z=>z.name===row.name);
  check("complete literal helper "+row.name,!!old&&old.private&&old.text===d[row.name]&&old.text===row.declaration&&pinEq(H(old.text),row.declaration_pin));
  check("exact helper origin "+row.name,row.source_commit===r.ref&&row.source_path===r.path&&pinEq(row.source_pin,r.hash));
 }
 check("only one new private lemma",same(actuals[0].declarations.filter(z=>z.private&&!donors.declarations.some(r=>r.name===z.name)).map(z=>z.name),["ng_one_zero_zero_impossible"]));
 check("new scalar splits existing low carry",d.ng_one_zero_zero_impossible.includes("NgCell x 1 0 0 a b")&&d.ng_one_zero_zero_impossible.includes("have haCases : a = 0 ∨ a = 1 := by omega")&&d.ng_one_zero_zero_impossible.includes("rcases haCases with rfl | rfl <;> omega"));
 check("physical cut uses same forced NG row",d.no_admissible_into_five_two_zero.includes("five_two_forces_nongrowing p L ha hL h0 h1")&&d.no_admissible_into_five_two_zero.includes("ng_cell p L 1 0 1 2")&&d.no_admissible_into_five_two_zero.includes("ng_cell p L 2 1 0 0"));
 check("physical cut transported through actual predecessor",d.actual196_five_two_zero_impossible.includes("actual_predecessor k W d hk hcanon hW")&&[0,1,2].every(i=>d.actual196_five_two_zero_impossible.includes("(hjoin "+i+" (by omega)).trans h"+i)));
 check("growing actual ten-four head nine",d.admissible_ten_four_growing_third_ge_four.includes("have hp0 : p 0 = 9 := by omega")&&d.admissible_ten_four_growing_third_ge_four.includes("have hh1 : carry p (L-1) = 1 := by omega"));
 check("growing third retains reflected actual carry",d.admissible_ten_four_growing_third_ge_four.includes("growing_ten_four_second_scalar")&&d.admissible_ten_four_growing_third_ge_four.includes("4 ≤ (14+carry p (L-2))%10")&&d.admissible_ten_four_growing_third_ge_four.includes("(p 2+carry p 2)%10+(p 1+carry p (L-2))%10"));
 check("uniform lower bound preserves both width branches",d.actual196_ten_four_third_ge_two.includes("by_cases hng : carry (columnSum p L) L = 0")&&d.actual196_ten_four_third_ge_two.includes("have hLW : L = W")&&d.actual196_ten_four_third_ge_two.includes("admissible_ten_four_growing_third_ge_four"));
 check("NG cut applies to same actual p at k-1",d.actual196_ten_four_third_ge_two.includes("actual196_five_two_zero_impossible (k-1) L p hcanP (by omega)")&&d.actual196_ten_four_third_ge_two.includes("columnSum p L 2 = 0")&&d.actual196_ten_four_third_ge_two.includes("(hjoin 2 (by omega))"));
 check("selector only forces b when a zero",d.actual196_ten_four_family_selector.includes("a = 0 → b = 1")&&d.actual196_ten_four_family_selector.includes("actual196_ten_four_third_ge_two k W d hcanon hW h0 h1'"));
 const parentModule="P196.Actual196NongrowthAdjacency.FiveOneTwoReturnFrontier";
 const p=extract(get("parent/source"),get("parent/audit"),parentModule),pn=parentModule+".actual196_five_one_two_three_step_return_frontier";
 const cn=actuals[1].endpoints[0],pt=p.raw_public_types[pn],ct=actuals[1].raw_public_types[cn];
 check("complete exact parent source and imported type",pt===p.raw_expanded_types[pn]&&H(pt).bytes===2750&&ext.complete_parent_raw===pt);
 check("complete exact child type",ext.complete_current_raw===ct&&H(ct).bytes===2780);
 check("one thirty-byte parent extension",ext.frames.length===1&&ext.frames[0].count===1&&H(ct).bytes-H(pt).bytes===30&&ext.added_utf8_bytes===30);
 const frame=ext.frames[0];check("whole forward type exact",pt.split(frame.before).length===2&&pt.replace(frame.before,frame.after)===ct);
 check("whole inverse type exact",ct.split(frame.after).length===2&&ct.replace(frame.after,frame.before)===pt&&ext.inverse_exact===true);
 check("parent and current type pins",pinEq(H(pt),ext.parent_type_pin)&&pinEq(H(ct),ext.current_type_pin));
 const cs=R["core/sources/FiveOneTwoReturnSelection.lean.txt"].content;
 const obtain=/obtain ⟨([\s\S]*?)⟩ :=\n    FiveOneTwoReturnFrontier/.exec(cs),ret=/  exact ⟨([\s\S]*?)⟩\n\nend /.exec(cs);
 const names=s=>s.replace(/\s/g,"").split(",");
 check("every obtained parent component returned",!!obtain&&!!ret&&same(names(ret[1]),[...names(obtain[1]),"hselect"]));
 check("complete parent invoked once",cs.split("FiveOneTwoReturnFrontier.actual196_five_one_two_three_step_return_frontier").length===2);
 check("same terminal actual clock and witness",cs.includes("(((k-1)-1)-1) L a b r hcanR (by omega) hbb hr0 hr1 hr2")&&cs.includes("have hr := hrowR"));
 check("all e c t and width guards preserved",["(L = 7 → c = e ∧ t = b)","(L = 8 → c = t)","[10,4+9*a,1+9*b,6+e+9*c]","[0,1,a,b,c]","[1,a,b,c,t]"].every(t=>ct.includes(t)));
 const accepted=JSON.parse(get("acceptance/task26")),dg=JSON.parse(get("donor/task44_genuine"));
 const mod="P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier";
 check("Task26 authority has actual verified accepted module",accepted.verified_accepted_modules.some(r=>(typeof r==="string"?r:r.module)===mod)&&accepted.partial_acceptance_verified===true&&accepted.checks_failed===0);
 check("Task26 source authority exact",R["donor/task26"].ref==="a4f09476a9f76f606b7750b5ff665245da360efa"&&R["donor/task26"].hash.git_blob==="0d4a712325963daa8b489ac2d2d966bdf666bc76");
 check("Task44 source/API authority exact and native pending",dg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dg.native_acceptance===false&&dg.source_origin===R["donor/task44"].ref&&pinEq(dg.source,R["donor/task44"].hash));
 const union=JSON.parse(get("accepted_union")),fm=union.providers.find(r=>r.module==="P196.Foundations.LychrelDigitSums"),pm=union.providers.find(r=>r.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
 check("Foundation ordinary source matches accepted row",pinEq(fm.source,R.foundation.hash));
 check("Prefix ordinary source matches accepted row",pinEq(pm.source.original_source_authority,R.prefix.hash));
 check("no donor credit or parent approval transfer",donors.new_donor_credit===0&&status.parent_source.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196-ten-four-third-lower-bound-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,source_api_only:true,native_acceptance:false,lean_invocations:0,old_suites_replayed:0,scalar_census_runs:0};
}
module.exports={run,extract,declarations};
