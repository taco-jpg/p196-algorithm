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
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}





function tuple(s){return s.replace(/[⟨⟩]/g,"").split(",").map(x=>x.trim()).filter(Boolean);}
function topIndex(s,ch){let depth=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]===ch&&depth===0)return i;if(depth<0)throw Error("Unbalanced expression");}if(depth!==0)throw Error("Unbalanced expression");return -1;}
function resultType(raw){let s=raw.trimStart();while(s[0]==="("){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){end=i+1;break;}}if(end<0)throw Error("Unbalanced binder");s=s.slice(end).trimStart();}if(s[0]!==":")throw Error("Expected result colon");return s.slice(1).trim();}
function outerTuple(raw){let s=resultType(raw),r=[];for(let n=0;n<256;n++){s=s.trim();if(s.startsWith("∃")){const comma=topIndex(s,","),binder=s.slice(1,comma).trim(),colon=topIndex(binder,":");if(comma<0||colon<0)throw Error("Malformed outer existential");const names=binder.slice(0,colon).trim().split(/\s+/),type=binder.slice(colon+1).trim();for(const name of names)r.push({kind:"witness",name,type});s=s.slice(comma+1);continue;}const and=topIndex(s,"∧");if(and<0){r.push({kind:"field",type:s});return r;}r.push({kind:"field",type:s.slice(0,and).trim()});s=s.slice(and+1);}throw Error("Outer tuple exceeded bound");}

function run(I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),get=k=>R[k].content,J=k=>JSON.parse(get(k));
 for(const r of I.references)ck("whole immutable reference "+r.key,r.complete===true&&pinEq(H(r.content),r.hash));
 const S=get("source"),A=get("audit"),E=extract(S,A,I.module),api=J("API_BINDINGS.json"),B=J("ACTUAL_SOURCE_BINDING.json"),X=J("RAW_PUBLIC_TYPES.json"),DS=J("DEPENDENCIES.json"),D=Object.fromEntries(E.declarations.map(d=>[d.name,d]));
 ck("whole source/audit pins",pinEq(H(S),I.source_pin)&&pinEq(H(A),I.audit_pin));
 ck("four complete theorem declarations, two private and two public",E.declarations.length===4&&E.declarations.every(d=>d.kind==="theorem")&&E.declarations.filter(d=>d.private).length===2&&E.endpoints.length===2);
 ck("current source/audit/API module",api.module===I.module&&S.includes("namespace "+I.module)&&A.includes("import "+I.module));
 ck("API endpoint order",same(api.endpoints,E.endpoints));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete extracted API map "+f,same(api[f],E[f]));
 for(const f of ["raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("separate raw-types map "+f,same(X[f],E[f]));
 ck("complete exact imported callers",same(api.calls,E.calls));
 ck("numeric two imported types",api.explicit_imported_types===2);
 for(let i=0;i<2;i++){const ep=E.endpoints[i];
  ck("literal source/audit raw type "+i,E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  ck("raw/trimmed UTF8 lengths "+i,H(E.raw_public_types[ep]).bytes===I.expected_raw_bytes[i]&&H(E.full_public_types[ep]).bytes===I.expected_trimmed_bytes[i]);
  ck("complete nine explicit arguments "+i,same(E.argument_order[ep],I.expected_argument_orders[i])&&same(E.calls[ep],{name:ep,args:I.expected_argument_orders[i]}));
 }
 ck("API exact string origins",api.source_origin===I.source_commit&&api.audit_origin===I.audit_commit);
 for(const k of ["source","audit"]){
  ck("complete API "+k+" path/pins",api[k].path===R[k].path&&pinEq(api[k],R[k].hash));
  ck("actual bound "+k+" path/pins",B[k].path===R[k].path&&pinEq(B[k],R[k].hash));
 }
 ck("bound actual core/tree/parent",B.reviewed_commit===I.source_commit&&B.reviewed_tree===I.actual_git.source.commit.tree.sha&&B.reviewed_parent===I.actual_git.source.commit.parents[0].sha);
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("bound complete map "+f,same(B[f],E[f]));
 ck("source and API native pending",B.native_acceptance===false&&api.native_acceptance===false&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("exact three direct imports",same(imports,I.dependencies.map(d=>d.module))&&same(imports,api.imports));
 ck("audit imports only candidate",same([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
 for(const [label,text]of[["source",S],["audit",A]]){
  ck(label+" strict standard options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>text.includes("set_option "+x)));
  ck(label+" full qualified axiom requests",same([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.endpoints));
 }
 const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no proof hole or new axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(lean));
 ck("no unsupported tactics or source evaluation",!/\b(by_contra|norm_num)\b|#eval|#reduce/.test(lean));
 for(const [key,g]of Object.entries(I.actual_git)){
  const k=key.startsWith("final_")?key.slice(6):key,r=R[k];
  ck("actual immutable Git leaf "+key,!!r&&g.leaf.sha===r.hash.git_blob&&g.leaf.size===r.hash.bytes&&g.leaf.mode==="100644"&&g.leaf.type==="blob");
  ck("actual commit/tree/path "+key,g.commit.sha===(key.startsWith("final_")?I.author_final:r.ref)&&g.chain.map(x=>x.path).join("/")===r.path&&g.chain[0].parent_tree===g.commit.tree.sha&&g.chain.every((x,i)=>i===0||x.parent_tree===g.chain[i-1].sha));
 }
 const DE={};
 for(let i=0;i<I.dependencies.length;i++){const d=I.dependencies[i],key=d.key,rs=R[key+"_source"],ra=R[key+"_audit"],G=J(key+"_genuine"),e=extract(rs.content,ra.content,d.module);DE[key]=e;
  ck("dependency source/audit exact origin "+key,rs.ref===d.source_commit&&ra.ref===d.source_commit);
  ck("dependency current genuine exact source "+key,G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.reviewed_commit===d.source_commit&&G.source_origin===d.source_commit&&G.audit_origin===d.source_commit&&G.checks_failed===0&&G.native_acceptance===false);
  ck("dependency genuine complete source/audit pins "+key,G.source.path===rs.path&&G.audit.path===ra.path&&pinEq(G.source,rs.hash)&&pinEq(G.audit,ra.hash));
  for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("dependency genuine complete "+f+" "+key,same(G[f],e[f]));
  ck("embedded full dependency interface "+key,DS.imports[i].module===d.module&&DS.imports[i].source_commit===d.source_commit&&DS.imports[i].consumed_endpoint===d.consumed_endpoint&&same(DS.imports[i].api.raw_public_types,e.raw_public_types)&&same(DS.imports[i].api.raw_expanded_types,e.raw_expanded_types));
  ck("consumed full nine-caller contract "+key,same(e.argument_order[d.consumed_endpoint],I.expected_argument_orders[0])&&same(e.calls[d.consumed_endpoint],{name:d.consumed_endpoint,args:I.expected_argument_orders[0]})&&e.raw_public_types[d.consumed_endpoint]===e.raw_expanded_types[d.consumed_endpoint]);
 }
 const parent=DE.fae.raw_public_types[I.dependencies[0].consumed_endpoint],current=E.raw_public_types[E.endpoints[0]],P=outerTuple(parent),C=outerTuple(current),A0=outerTuple(DE.a0.raw_public_types[I.dependencies[1].consumed_endpoint]),AB=outerTuple(DE.a1b1.raw_public_types[I.dependencies[2].consumed_endpoint]);
 ck("whole2098 parent and2307 current",H(parent).bytes===2098&&H(current).bytes===2307&&X.parent_literal===parent);
 ck("exact209-byte append and complete inverse",H(X.exact_append).bytes===209&&parent+X.exact_append===current&&current.slice(0,-X.exact_append.length)===parent);
 ck("outer45 to52 tuple independently derived",P.length===45&&C.length===52);
 for(let i=0;i<P.length;i++)ck("unchanged complete parent tuple item "+i,same(P[i],C[i]));
 const appended=["(a = 0 → 15 ≤ k)","(a = 1 → b = 1 → 10 ≤ L ∧ 17 ≤ k)","9 ≤ L","10 ≤ W","15 ≤ k","(W = 10 → a = 0 ∧ b = 1)","(W ≤ 11 → b = 1)"];
 ck("all seven new fields exact",same(C.slice(45),appended.map(type=>({kind:"field",type}))));
 const h0=D.ten_four_twelve_eighteen_clock.text,h1=D.ten_thirteen_twelve_eighteen_bounds.text,main=D.actual196_two_ten_fifteen_four_width_clock_selection.text,min=D.actual196_two_ten_fifteen_four_width_clock_bound.text;
 const p0=tuple(/obtain (⟨[\s\S]*?⟩) :=/.exec(h0)[1]),p1=tuple(/obtain (⟨[\s\S]*?⟩) :=/.exec(h1)[1]),pm=tuple(/obtain (⟨[\s\S]*?⟩) :=/.exec(main)[1]),ret=tuple([...main.matchAll(/\n  exact (⟨[\s\S]*?⟩)/g)].at(-1)[1]),pmin=tuple(/obtain (⟨[\s\S]*?⟩) :=/.exec(min)[1]);
 ck("a0 projection outer43 with exact clock position41",A0.length===43&&A0[41].type==="13 ≤ k"&&p0.length===43&&p0[41]==="hk13"&&p0.filter(x=>x!=="_").join(",")==="hk13");
 ck("a0 disjunct remains one outer proposition",A0[42].type.startsWith("((e = 0 ∧ ∃ a b c t : Nat,")&&A0[42].type.includes("∨")&&A0[42].type.includes("(e = 1 ∧ 9 ≤ L"));
 ck("a0 helper complete application and projection",h0.includes(I.dependencies[1].consumed_endpoint.replace("P196.Actual196NongrowthAdjacency.","")+"\n      k W d hcanon hW h0 h1 h2 h3")&&h0.endsWith("exact hk13"));
 ck("sibling projection outer60 with final width/clock",AB.length===60&&AB[58].type==="10 ≤ W"&&AB[59].type==="15 ≤ k"&&p1.length===60&&p1[58]==="hW10"&&p1[59]==="hk15"&&p1.filter(x=>x!=="_").join(",")==="hW10,hk15");
 ck("sibling helper complete application and projection",h1.includes(I.dependencies[2].consumed_endpoint.replace("P196.Actual196NongrowthAdjacency.","")+"\n      k W d hcanon hW h0 h1 h2 h3")&&h1.endsWith("exact ⟨hW10,hk15⟩"));
 ck("documented projection patterns match independent recovery",same(X.projection_tuple_counts,{a0:43,sibling:60,parent:45,current:52})&&same(tuple(X.projection_patterns.a0),p0)&&same(tuple(X.projection_patterns.sibling),p1));
 ck("complete old45 unpack retained in current52 return",pm.length===45&&ret.length===52&&same(ret.slice(0,45),pm)&&same(ret.slice(45),["hAclock","hC","hL9","hW10","hk15","hW10case","hSmall"]));
 ck("minimal full52 projection matches main return",same(pmin,ret)&&min.endsWith("exact ⟨hW10,hk15⟩"));
 ck("both author patterns agree with actual code",same(tuple(X.full_parent_unpack),pm)&&same(tuple(X.full_current_unpack),ret));
 ck("literal full parent application",main.includes(I.dependencies[0].consumed_endpoint.replace("P196.Actual196NongrowthAdjacency.","")+"\n      k W d hcanon hW h0 h1 h2 h3"));
 ck("retained SAME p and q actual canonical clocks",P[9].type==="Canonical (orbit 196 (k-1)) p W"&&P[18].type==="Canonical (orbit 196 ((k-1)-1)) q L"&&P[22].type==="L+1 = W");
 ck("retained bit guards and c1",P[25].type==="a ≤ 1"&&P[26].type==="b ≤ 1"&&P[38].type==="(a = 0 → b = 1)"&&P[39].type==="c = 1");
 ck("both new calls use exact SAME q and canonical witness",main.includes("ten_four_twelve_eighteen_clock ((k-1)-1) L q hcanQ")&&main.includes("ten_thirteen_twelve_eighteen_bounds ((k-1)-1) L q hcanQ"));
 ck("both complete width-five guards supplied from retained L7",(main.match(/\(Nat.le_trans \(by decide : 5 ≤ 7\) hL7\) hq\.1 hq\.2\.1 hq\.2\.2\.1 hq\.2\.2\.2/g)||[]).length===2);
 ck("a0 uses retained b1 and c1 on same list",main.includes("have hb1 : b = 1 := hselectb ha0")&&main.includes("simp only [ha0,hb1,hc1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,"));
 ck("a1b1 uses retained c1 on same list",main.includes("intro ha1 hb1")&&main.includes("simp only [ha1,hb1,hc1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,"));
 ck("global partition retains b0 clock19 bound",main.includes("by_cases ha0 : a = 0")&&main.includes("by_cases hb0 : b = 0")&&main.includes("obtain ⟨hL11,hk19⟩ := hB hb0")&&main.includes("obtain ⟨hL10,hk17⟩ := hC ha1 hb1"));
 ck("width10 restriction uses both stronger branch widths",main.includes("have hL11 := (hB hb0).1")&&main.includes("have hL10 := (hC ha1 hb1).1")&&main.includes("have hW10case : W = 10 → a = 0 ∧ b = 1"));
 ck("small width restriction uses b0 width11",main.includes("have hSmall : W ≤ 11 → b = 1")&&main.slice(main.indexOf("have hSmall")).includes("have hL11 := (hB hb0).1"));
 ck("minimal result and original nine premises",resultType(E.raw_public_types[E.endpoints[1]])==="10 ≤ W ∧ 15 ≤ k"&&same(E.argument_order[E.endpoints[1]],E.argument_order[E.endpoints[0]]));
 const AR=J("author_report"),AC=J("author_checks"),receipt=J("author_receipt");
 ck("author52 attributed separately",AR.checks_passed===52&&AR.checks_failed===0&&AC.checks_passed===52&&AC.checks_failed===0&&AR.independent_review===false&&AR.native_acceptance===false);
 ck("author unpublished tuple observer correction retained",AR.author_only_observer_correction.includes("inside the a0 parent disjunction")&&AR.author_only_observer_correction.includes("no published source was revised"));
 ck("complete author receipt exact core and returned52",receipt.source_core===I.source_commit&&receipt.source_binding===I.binding_commit&&receipt.returned_source_checks===52&&receipt.returned_failures===0&&receipt.native_acceptance===false);
 const passed=checks.filter(x=>x.pass).length;
 return {schema:"p196-width-clock-source-api-checks-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks,reference_count:I.references.length,reference_bytes:I.references.reduce((n,r)=>n+r.hash.bytes,0),declarations:E.declarations.map(d=>({name:d.name,private:d.private,line:d.line,pin:H(d.text)})),parent_tuple:P,current_tuple:C,a0_outer_tuple:A0,sibling_outer_tuple:AB,source_only:true,Lean_compiler_invoked:false,old_checker_executions:0,scalar_enumerations:0};
}

function checkReport(report,I,H,current){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),E=extract(R.source.content,R.audit.content,I.module);
 ck("standard source/API schema and current pending status",report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 for(const f of ["reviewed_commit","source_origin","source_origin_commit","source_commit","audit_origin","audit_origin_commit","audit_commit"])ck("exact SHA-string alias "+f,report[f]===I.source_commit);
 for(const k of ["source","audit"]){ck("nested "+k+" whole binding",report[k].commit===I.source_commit&&report[k].path===R[k].path&&pinEq(report[k],R[k].hash));ck("top "+k+" path/pins",report[k+"_path"]===R[k].path&&report[k+"_origin_path"]===R[k].path&&report[k+"_sha256"]===R[k].hash.sha256&&report[k+"_git_blob"]===R[k].hash.git_blob);}
 ck("actual source tree/binding/author",report.source_core_tree===I.actual_git.source.commit.tree.sha&&report.source_binding_commit===I.binding_commit&&report.author_final===I.author_final);
 ck("module and all endpoints",report.module===I.module&&same(report.endpoints,E.endpoints));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete standard map "+f,same(report[f],E[f]));
 ck("all imported caller objects",same(report.audit_callers,E.calls));
 ck("numeric imported/types/endpoints2",report.explicit_imported_types===2&&report.full_type_count===2&&report.full_endpoint_count===2);
 for(let i=0;i<2;i++){const ep=E.endpoints[i];ck("raw/trim byte counts "+i,report.complete_raw_type_bytes[ep]===I.expected_raw_bytes[i]&&report.complete_trimmed_type_bytes[ep]===I.expected_trimmed_bytes[i]);ck("source/audit full types literal "+i,report.raw_public_types[ep]===report.raw_expanded_types[ep]&&report.full_public_types[ep]===report.full_expanded_types[ep]);}
 ck("complete audit equality flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("both qualified axiom command sets",same(report.source_axiom_commands,E.endpoints)&&same(report.audit_axiom_commands,E.endpoints));
 ck("exact three direct imports",same(report.lean_imports,I.dependencies.map(d=>d.module)));
 ck("all four current declarations inspected",report.declaration_scope.whole_declarations===4&&report.declaration_scope.private===2&&report.declaration_scope.public===2&&report.declaration_scope.all_current_bodies_inspected===true&&same(report.declaration_scope.details,current.declarations));
 ck("fresh current source checks only",report.checks_passed===current.checks_passed&&report.checks_failed===0&&current.checks_failed===0);
 ck("complete current input counts",report.complete_input_reference_count===I.references.length&&report.complete_input_reference_bytes===I.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("no candidate blockers/corrections",report.blockers.length===0&&report.candidate_source_corrections.length===0);
 ck("current independent author/reviewer",report.independent_review===true&&report.source_author==="Root95 /root"&&report.reviewer_agent==="v1_minimal_review / Serotine425");
 ck("historical parent/helper authorship disclosed",report.reviewer_participation.includes("authored historical upstream")&&report.reviewer_participation.includes("did not author this Root95 outer consumer"));
 ck("all three completed genuine authorities exact",report.reused_genuine.length===3&&report.reused_genuine.every((g,i)=>{const d=I.dependencies[i],r=R[d.key+"_genuine"];return g.commit===r.ref&&g.path===r.path&&pinEq(g,r.hash)&&g.source_commit===d.source_commit&&g.final_commit===d.genuine_final&&g.prior_suite_executions===0&&g.native_acceptance===false;}));
 ck("author52 separate and not rerun",report.author_checks_separately_attributed.source_checks===52&&report.author_checks_separately_attributed.failures===0&&report.author_checks_separately_attributed.current_review_reexecutions===0);
 ck("all fourteen substantive findings complete",report.findings.length===14&&report.findings.every(f=>f.status==="PASS"&&f.evidence&&f.conclusion));
 ck("all native/original/archive/replay counters zero",Object.values(report.operations).every(n=>n===0));
 ck("native/parse/kernel acceptance pending",report.native_acceptance===false&&report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null&&report.p196_resolved===false);
 ck("complete parent extension recorded",report.preserved_parent.raw_bytes===2098&&report.preserved_parent.append_bytes===209&&report.preserved_parent.current_raw_bytes===2307&&report.preserved_parent.old_tuple_items===45&&report.preserved_parent.returned_tuple_items===52&&report.preserved_parent.complete_type_inverse===true);
 ck("precise outer43 and60 projection positions",report.consumed_projections.a0.outer_tuple_items===43&&same(report.consumed_projections.a0.selected_zero_based_indices,[41])&&report.consumed_projections.a0.nested_disjunct_preserved_as_one_outer_item===true&&report.consumed_projections.a1b1.outer_tuple_items===60&&same(report.consumed_projections.a1b1.selected_zero_based_indices,[58,59]));
 const passed=checks.filter(x=>x.pass).length;return{schema:"p196-width-clock-report-contract-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks};
}
module.exports={run,checkReport,extract,declarations,same,pinEq,tuple,outerTuple,resultType};
