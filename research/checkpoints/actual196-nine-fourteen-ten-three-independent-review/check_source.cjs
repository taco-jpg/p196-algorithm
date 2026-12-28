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
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const R=Object.fromEntries(I.references.map(r=>[r.id,r])),get=id=>{if(!R[id])throw Error("Missing reference "+id);return R[id].content;};
 for(const r of I.references){check("whole ordinary reference "+r.id,r.complete===true&&pinEq(H(r.content),r.hash));}
 const s=get("source"),a=get("audit"),api=JSON.parse(get("api_bindings")),donors=JSON.parse(get("donor_bindings")),frames=JSON.parse(get("construction_frames"));
 const ns="P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier",x=extract(s,a,ns),d=Object.fromEntries(x.declarations.map(b=>[b.name,b]));
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("exact source origin",R.source.ref===I.source_commit&&I.source_commit==="560d2b10061f868df7367d03ceeea8bf17c5032e");
 check("exact audit origin",R.audit.ref===I.source_commit);
 check("only Foundation imported",same([...code.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 check("exact namespace",code.includes("namespace "+ns)&&code.includes("end "+ns));
 check("explicit options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(t=>code.includes("set_option "+t)));
 check("no admitted proof or unsafe extension",!/\b(sorry|admit|native_decide|unsafe|axiom|constant|implemented_by|extern)\b/.test(code));
 check("no unavailable tactic patterns",!/\b(by_contra|norm_num)\b/.test(code)&&!/^\s+decide\s*$/m.test(code));
 check("47 declarations 45 private 2 public",x.declarations.length===47&&x.declarations.filter(v=>v.private).length===45&&x.endpoints.length===2);
 check("unique declarations",new Set(x.declarations.map(v=>v.name)).size===47);
 check("public endpoints",same(x.endpoints,api.endpoints));
 check("source pin",pinEq(R.source.hash,api.source));
 check("audit pin",pinEq(R.audit.hash,api.audit));
 check("source and audit exact API paths",R.source.path===api.source.path&&R.audit.path===api.audit.path);
 check("API count flags",api.module===ns&&api.explicit_imported_types===2&&api.full_type_count===2&&api.native_acceptance===false);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  check("complete independently extracted "+key,same(x[key],api[key]));
 }
 for(const name of x.endpoints){
  check("full source audit literal "+name,x.raw_public_types[name]===x.raw_expanded_types[name]);
  check("all nine caller binders "+name,same(x.argument_order[name],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&x.explicit_argument_counts[name]===9);
  check("exact imported endpoint invocation "+name,x.calls[name].name===name&&same(x.calls[name].args,x.argument_order[name]));
  check("source print command "+name,s.split("#print axioms "+name).length===2);
  check("audit print command "+name,a.split("#print axioms "+name).length===2);
 }
 check("two complete raw UTF8 sizes",same(x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),[1023,4010]));
 check("two trimmed UTF8 sizes",same(x.endpoints.map(n=>H(x.full_public_types[n]).bytes),[1017,4004]));
 check("only two axiom print commands",[...s.matchAll(/^#print axioms /gm)].length===2&&[...a.matchAll(/^#print axioms /gm)].length===2);
 check("37 claimed literal donors",donors.literal_declarations.length===37);
 const literal=[];
 for(const row of donors.literal_declarations){
  const donor=declarations(get(row.donor)).find(v=>v.name===row.name),current=d[row.name];
  check("literal complete donor "+row.name,!!donor&&!!current&&donor.private&&current.private&&donor.text===current.text&&pinEq(H(current.text),row.pin));
  literal.push({name:row.name,donor:row.donor,donor_ref:R[row.donor].ref,donor_path:R[row.donor].path,pin:H(current.text)});
 }
 const newPrivate=x.declarations.filter(z=>z.private&&!literal.some(v=>v.name===z.name)).map(z=>z.name);
 check("exact eight new or adapted private declarations",same(newPrivate,["growing_fourth_below_four_impossible","growing_nine_fourteen_ten_three_impossible","ng_0_1_3","nongrowing_nine_fourteen_ten_three","nine_last_column_width_nine","growing_one_four_six_third","two_after_affine_three_scalar","growing_one_four_six_two_profile"]));
 check("all four adapted templates",same(Object.keys(frames.frames),["scalar1","scalar2","profile","actual"]));
 const port=get("current_port");
 for(const [name,frame]of Object.entries(frames.frames)){
  const old=declarations(port).find(v=>v.text===frame.before.trimEnd()),now=x.declarations.find(v=>v.text===frame.after.trimEnd());
  check("whole adapted template before and after "+name,!!old&&!!now);
 }
 const f=get("foundation");
 check("Foundation accepted source pin",pinEq(R.foundation.hash,donors.ordinary_foundation_read));
 check("actual Admissible positivity and symmetry/parity",f.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 check("Canonical binds real numeral",f.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
 check("actual196 numeric width supplier",f.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 check("canonical width uniqueness API",f.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L"));
 check("carry width definition",f.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
 const union=JSON.parse(get("provider_union"));
 for(const [id,module]of [["foundation","P196.Foundations.LychrelDigitSums"],["accepted_two","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"],["accepted_returned","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile"]]){
  const row=union.providers.find(v=>v.module===module);
  check("retained accepted source metadata "+id,!!row&&pinEq(row.source,R[id].hash)&&!!row.acceptance);
 }
 for(const [role,id]of [["current_cut","current_cut_genuine"],["current_port","current_port_genuine"]]){
  const r=JSON.parse(get(id));check("separate genuine scope "+role,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&r.reviewed_commit===R[role].ref&&pinEq(r.source,R[role].hash)&&r.source.path===R[role].path);
 }
 const body=n=>d[n].text;
 function has(name,tokens){check("retained complete proof obligations "+name,tokens.every(t=>body(name).includes(t)));}
 has("actual_predecessor",["canonical_exists (orbit 196 k)","representation_next (orbit 196 k)","same_canonical_columns (step (orbit 196 k)) d f","exact (hcols i hi).symm.trans heq.symm"]);
 has("growing_fourth_below_four_impossible",["(hb : b ≤ 1)","(hc : c ≤ 1)","(hy : y ≤ 3)","(x+b)%10+(5+9*b+c)%10 = y","rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl"]);
 has("growing_nine_fourteen_ten_three_impossible",["growing_fourteen_second","growing_ten_third","five_nine_low_carry","growing_fourth_below_four_impossible","3 hc hd (by decide) he3.symm"]);
 has("ng_0_1_3",["NgCell x 0 1 3 a b","x = 11 ∧ a = 1 ∧ b = 1"]);
 has("nongrowing_nine_fourteen_ten_three",["carry p (L-4) = 1","ng_returned_third","ng_0_1_3","ng_cell p L 3 0 1 3"]);
 has("nongrowing_four_seventeen_four_eleven",["p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 12 ∧ p 3 = 5","carry p (L-4) = 0","ng_1_0_11"]);
 has("nongrowing_two_eight_twelve_five",["p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 6 ∧ p 3 = 2","carry p (L-4) = 1","ng_0_0_5"]);
 has("growing_two_eight_twelve_five",["p 0 = 11 ∧ p 1 = 6+9*carry p (L-1) ∧ p 2 = 15 ∧ p 3 = 9","carry p 4 = 1","carry p (L-4) = 0","growing_five_after_affine_six"]);
 has("nine_last_column_width_nine",["(h0 : p 0 ≠ 9)","(h1 : p 1 ≠ 9)","(h2 : p 2 ≠ 9)","(h3 : p 3 = 9)","L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","ha.2.2.2.2 3","change carry p 4 = 0 at hh4"]);
 has("growing_one_four_six_third",["(x+b)%10+(3+9*b+c)%10 = 6","x = 3+9*c","rcases hdCases with rfl | rfl"]);
 has("two_after_affine_three_scalar",["(x+c)%10+(3+9*c+d)%10 = 2","c = 1 ∧ d = 0 ∧ x = 9 ∧ e = 0","rcases heCases with rfl | rfl"]);
 has("growing_one_four_six_two_profile",["[10,3+9*b,12,9]","[0,1,b,1,1]","[1,b,1,0,0]","nine_last_column_width_nine","simpa only [hp3,hl3one,Nat.reduceAdd,Nat.reduceDiv] using ht"]);
 has("actual196_one_four_six_two_incoming",["actual_predecessor k W d hk hcanon hW","have hpositive := ha.2.1","have hg : carry (columnSum p L) L = 1","[nextWidth,if_neg hnot]","hnext,hjoin,b,hb,hpre,hlow,hhigh"]);
 has("actual196_nine_fourteen_ten_three_return_frontier",["actual_predecessor k W d hk0 hcanon hW","actual_predecessor (k-1) W p hk1 hcanP hW","actual_predecessor (k-2) W q hk2 hcanQ hW","canonical_clock_width_upper (k-3) N r hcanR","actual196_one_four_six_two_incoming (k-3) N r hcanR","have htime4 : k-3-1 = k-4","Or.inl ?_","Or.inr ?_","hjoinP,hjoinQ,hjoinR","hnextS,hjoinS,b,hb,hSpref,hSlow,hShigh"]);
 const main=x.raw_public_types[x.endpoints[1]];
 for(const [label,tokens]of Object.entries({
  actual_clocks:["Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r N","Canonical (orbit 196 (k-4)) s M"],
  common_history:["14 ≤ k ∧ 10 ≤ W","Admissible W (columnSum p W)","Admissible W (columnSum q W)","Admissible N (columnSum r N) ∧ 9 ≤ N","[0,1,0,1,1]","[2,8,12,5]"],
  nongrowing_branch:["carry (columnSum r N) N = 0 ∧ N = W ∧ 16 ≤ k","[1,4,6,2]","[0,0,0,0,1]","9 ≤ M ∧ M+1 = N","[10,3+9*b,12,9]","[1,b,1,0,0]"],
  growing_branch:["carry (columnSum r N) N = 1 ∧ N+1 = W","z = carry (columnSum r N) (N-1)","[11,6+9*z,15,9]","[0,1,z,1,1]","[1,z,1,0,0]"]
 }))check("complete public "+label,tokens.every(t=>main.includes(t)));
 const publicProof=body("actual196_nine_fourteen_ten_three_return_frontier").split(":= by")[1];
 check("no fourth2 public theorem or old growing cutoff",!/\bactual196_nine_fourteen_ten_two\w*\b|\bgrowing_fourth_small_impossible\b/.test(code)&&!publicProof.includes("NineFourteenTenTwoIncomingProfile."));
 check("no imported uncompiled module",[...code.matchAll(/^import (.+)$/gm)].length===1);
 const obligations=JSON.parse(get("research_obligations"));
 check("both residual alternatives explicit",obligations.branches.length===2&&obligations.branches.every(r=>r.status==="RETAINED_NECESSARY_ALTERNATIVE"));
 const status=JSON.parse(get("status"));check("source-only candidate status",status.native_verified===false&&status.independent_source_review===false&&status.status==="SOURCE_ONLY_UNCOMPILED");
 const metadata=I.actual_metadata;
 check("actual source parent",metadata.source.sha===I.source_commit&&same(metadata.source.parents.map(p=>p.sha),["7d9509ef513979a08cecf078f2308b9cc550cd53"]));
 check("actual author parent",metadata.author.sha==="a30d09a5e31697007b903b09ec136ac21d03da2a"&&same(metadata.author.parents.map(p=>p.sha),[I.source_commit]));
 check("actual final parent",metadata.final.sha===I.author_final&&same(metadata.final.parents.map(p=>p.sha),[metadata.author.sha]));
 check("actual source Git leaf",metadata.source_leaf.sha===R.source.hash.git_blob&&metadata.source_leaf.size===R.source.hash.bytes);
 check("actual audit Git leaf",metadata.audit_leaf.sha===R.audit.hash.git_blob&&metadata.audit_leaf.size===R.audit.hash.bytes);
 check("author evidence attributed separately",I.execution_boundary.author_checker_executions===0&&I.author_checks_attributed.source===340&&I.author_checks_attributed.binding===27);
 check("zero native/original/arithmetic replay",Object.values(I.execution_boundary).every(v=>v===0));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-nine-fourteen-ten-three-independent-checks-v1",passed:checks.length-failures.length,failed:failures.length,checks,failures,api:x,literal_bindings:literal,new_private_declarations:newPrivate,proof_body_pins:Object.fromEntries(x.declarations.map(v=>[v.name,H(v.text)]))};
}
module.exports={run,extract,declarations};
