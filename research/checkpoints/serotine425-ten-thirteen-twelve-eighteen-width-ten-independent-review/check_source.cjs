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
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}





function tuple(s){return s.replace(/[⟨⟩]/g,"").split(",").map(x=>x.trim()).filter(Boolean);}
function fields(s){let depth=0,start=0,r=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;if(")]}".includes(s[i]))depth--;if(s[i]==="∧"&&depth===0){r.push(s.slice(start,i).trim());start=i+1;}}r.push(s.slice(start).trim());return r;}
function run(I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),get=k=>R[k].content,J=k=>JSON.parse(get(k));
 for(const r of I.references)ck("whole immutable reference "+r.key,r.complete===true&&pinEq(H(r.content),r.hash));
 const S=get("source"),A=get("audit"),api=J("API_BINDINGS.json"),B=J("ACTUAL_SOURCE_BINDING.json"),P=J("PROVENANCE.json"),X=J("TYPE_EXTENSION.json"),CI=J("author_checks/CONSUMER_INTERFACE.json"),E=extract(S,A,I.module),PE=extract(get("parent_source"),get("parent_audit"),I.parent_module),D=Object.fromEntries(E.declarations.map(d=>[d.name,d]));
 ck("8 whole declarations /6 private /2 public",E.declarations.length===8&&E.declarations.filter(x=>x.private).length===6&&E.endpoints.length===2);
 ck("whole current source pin",pinEq(H(S),I.source_pin));ck("whole current audit pin",pinEq(H(A),I.audit_pin));
 ck("endpoint sequence",same(E.endpoints,api.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete independently extracted map "+k,same(api[k],E[k]));
 ck("complete imported callers",same(api.audit_callers,E.calls));
 for(let i=0;i<2;i++){const ep=E.endpoints[i];
  ck("raw source/audit literal "+i,E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  ck("raw length "+i,H(E.raw_public_types[ep]).bytes===I.expected_raw_bytes[i]);
  ck("trimmed length "+i,H(E.full_public_types[ep]).bytes===I.expected_trimmed_bytes[i]);
  ck("all explicit caller arguments "+i,same(E.argument_order[ep],I.expected_argument_orders[i])&&same(E.calls[ep],{name:ep,args:I.expected_argument_orders[i]}));
 }
 ck("numeric imported count2",api.explicit_imported_types===2&&api.full_type_count===2&&api.full_endpoint_count===2);
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("minimal direct Lean closure",same(imports,["P196.Foundations.LychrelDigitSums",I.parent_module]));
 ck("audit imports candidate",same([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
 for(const [label,text] of [["source",S],["audit",A]]){
  ck(label+" strict options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>text.includes("set_option "+x)));
  ck(label+" qualified print axioms",same([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.endpoints));
 }
 const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no sorry/admit/axiom/native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(lean));
 ck("no unsupported by_contra/norm_num",!/\b(by_contra|norm_num)\b/.test(lean));
 for(const k of ["reviewed_commit","source_origin","source_origin_commit","source_commit","audit_origin","audit_origin_commit","audit_commit"])ck("API exact string origin "+k,api[k]===I.source_commit);
 for(const k of ["source","audit"]){ck("complete API "+k+" origin",api[k].commit===I.source_commit&&api[k].path===R[k].path&&pinEq(api[k],R[k].hash));ck("actual binding "+k,same(B[k],api[k]));}
 ck("actual core parent/tree",B.source_commit===I.source_commit&&B.tree===I.actual_git.source.commit.tree.sha&&B.sole_parent===I.actual_git.source.commit.parents[0].sha);
 ck("source/audit/parent untouched",B.source_and_audit_changed===false&&B.parent_frontier_changed===false&&B.all_four_complete_type_maps_unchanged===true&&B.native_acceptance===false);
 for(const [k,g] of Object.entries(I.actual_git)){const r=R[k.startsWith("final_")?k.slice(6):k];
  ck("actual Git leaf "+k,!!r&&g.leaf.sha===r.hash.git_blob&&g.leaf.size===r.hash.bytes&&g.leaf.mode==="100644"&&g.leaf.type==="blob");
  ck("actual commit/path "+k,g.commit.sha===(k.startsWith("final_")?I.author_final:r.ref)&&g.chain.map(x=>x.path).join("/")===r.path&&g.chain[0].parent_tree===g.commit.tree.sha&&g.chain.every((x,i)=>i===0||x.parent_tree===g.chain[i-1].sha));
 }
 const pg=J("parent_genuine");
 ck("current parent genuine exact811a",pg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pg.reviewed_commit===R.parent_source.ref&&pinEq(pg.source,R.parent_source.hash)&&pg.native_acceptance===false&&pg.checks_failed===0);
 ck("parent complete maps reused without proof replay",same(pg.raw_public_types,PE.raw_public_types)&&same(pg.raw_expanded_types,PE.raw_expanded_types));
 const parent=PE.raw_public_types[X.parent_endpoint],current=E.raw_public_types[X.current_endpoint];
 ck("whole3339 parent and3365 current literal",parent===X.parent_raw_type&&current===X.current_raw_type&&H(parent).bytes===3339&&H(current).bytes===3365);
 ck("exact26-byte extension and inverse",X.appended_text==="∧ 10 ≤ W ∧ 15 ≤ k "&&H(X.appended_text).bytes===26&&parent+X.appended_text===current&&current.slice(0,-X.appended_text.length)===parent);
 ck("extension all3 whole pins",pinEq(H(parent),X.parent_pin)&&pinEq(H(X.appended_text),X.append_pin)&&pinEq(H(current),X.current_pin));
 const start="∃ L a b c t : Nat,",oldFields=fields(parent.slice(parent.indexOf(start)+start.length)),newFields=fields(current.slice(current.indexOf(start)+start.length));
 ck("independently recovered44 old fields",oldFields.length===44&&same(oldFields,X.preserved_existential_fields)&&X.preserved_field_count===44);
 ck("44 old fields plus two actual bounds",same(newFields,[...oldFields,"10 ≤ W","15 ≤ k"]));
 for(let i=0;i<oldFields.length;i++)ck("SAME full parent payload field "+i,oldFields[i]===newFields[i]);
 const body=D.actual196_ten_thirteen_twelve_eighteen_width_ten_frontier.text,unpack=/obtain (⟨[\s\S]*?⟩) :=/.exec(body),returns=[...body.matchAll(/exact (⟨[\s\S]*?⟩)/g)].at(-1);
 ck("full58 inherited tuple /60 returned",!!unpack&&!!returns&&tuple(unpack[1]).length===58&&tuple(returns[1]).length===60&&same(tuple(returns[1]),[...tuple(unpack[1]),"hW10","hk15actual"]));
 ck("consumer future unpack exactly returned60",same(tuple(CI.complete_result_unpack_pattern),tuple(returns[1]))&&same(CI.new_bound_names,["hW10","hk15actual"]));
 ck("consumer complete current/parent types",CI.full_raw_type===current&&CI.full_trimmed_type===current.trim()&&CI.parent_full_raw_type===parent&&CI.exact_append===X.appended_text);
 ck("consumer callers and origin",same(CI.explicit_argument_order,E.argument_order[E.endpoints[1]])&&same(CI.source,api.source)&&same(CI.audit,api.audit));
 ck("parent application complete9 callers",body.includes(X.parent_endpoint+"\n      k W d hcanon hW h0 h1 h2 h3"));
 ck("SAME target clock and width exclusion",body.includes("actual196_clock_nine_width_ne_seven k W d hcanon hk9")&&body.includes("width_ten_of_three_exclusions W hW7 hne7 hW8 hW9")&&body.includes("have hk15actual := hk15 hW10"));
 ck("four donor declarations",P.donors.length===4);
 for(const d of P.donors){const key=d.origin_url.includes("/EightFamilies.lean")?"eight":"w11",original=declarations(get(key)).find(x=>x.name===d.name);
  ck("whole donor file "+d.name,pinEq(R[key].hash,d.file_pin));
  ck("literal or visibility-only donor "+d.name,original&&original.text===d.original_declaration&&D[d.name].text===d.current_declaration&&pinEq(H(original.text),d.original_pin)&&pinEq(H(D[d.name].text),d.current_pin)&&(d.change==="LITERAL"?original.text===D[d.name].text:"private "+original.text===D[d.name].text));
 }
 const union=J("providers"),fw=union.providers.find(p=>p.module==="P196.Foundations.LychrelDigitSums"),ww=union.providers.find(p=>p.module==="P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile");
 ck("accepted Foundation source bound in retained126",union.provider_count===126&&pinEq(fw.source,R.foundation.hash)&&fw.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY");
 ck("accepted W11 source bound in retained126",pinEq(ww.source,R.w11.hash)&&ww.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&ww.acceptance.record.status==="STANDALONE_ACCEPTED_MODULE");
 ck("accepted donor not extra import",!imports.includes(ww.module)&&!imports.includes("P196.Agent119EightFamilies.EightFamilies"));
 const fd=Object.fromEntries(declarations(get("foundation")).map(d=>[d.name,d.text]));
 ck("accepted step and orbit exact recursion",fd.step.includes("n + reverse10 n")&&fd.orbit.includes("| k + 1 => step (orbit n k)"));
 ck("accepted clock3 projection correct",fd.first_steps.includes("orbit 196 1 = 887 ∧ orbit 196 2 = 1675 ∧ orbit 196 3 = 7436"));
 ck("orbit composition exact direction",fd.orbit_add.includes("orbit n (a + b) = orbit (orbit n a) b"));
 ck("canonical digits/value projections",fd.Canonical.includes("(∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
 ck("digit-value recurrence exact",fd.value.includes("value d L + d L * 10 ^ L"));
 ck("closed suffix certificate is six steps only",D.orbit_nine.text==="private theorem orbit_nine :\n    orbit 196 9 = 10755470 :=\n  (orbit_from_three 6).trans (by decide)");
 const saved=J("numeric_result");
 ck("saved numeric evidence matches certificate without reevaluation",saved.initial_clock===3&&saved.initial_value==="7436"&&saved.final_clock===9&&saved.final_value==="10755470"&&saved.rows.length===6&&saved.accepted_initial_interface==="Lychrel196.first_steps.2.2");
 ck("saved suffix record pin",pinEq(R.numeric_result.hash,P.numeric_suffix.saved_result_pin));
 const has=(n,label,terms)=>ck(label,terms.every(t=>D[n].text.includes(t)));
 has("orbit_mono","natural monotonicity proof direction",["b = a + (b - a)","rw [hb, LychrelCertificates.orbit_add]","generalize b - a = k","Nat.le_trans ih (step_ge _)"]);
 has("value_lt_ten_pow","digit magnitude induction retains top-digit bound",["have hprev := ih","have htop := hd L","Nat.mul_le_mul_right (10^L) htop","rw [Nat.pow_succ]"]);
 has("actual196_clock_nine_width_ne_seven","actual-only width7 contradiction",["(hk : 9 ≤ k)",":\n    W ≠ 7","orbit_mono 196 9 k hk","rw [orbit_nine] at hm","value_lt_ten_pow d 7 hcanon.2.1","rw [hcanon.2.2.2] at hu"]);
 has("width_ten_of_three_exclusions","Nat-only width lower bound",["_h7 : 7 ≤ W","_hne7 : W ≠ 7","_hne8 : W ≠ 8","_hne9 : W ≠ 9",": 10 ≤ W"]);
 const correction=J("DOCUMENTARY_NAMESPACE_CORRECTION.json"),before=J("core_provenance"),after=JSON.parse(JSON.stringify(before));
 for(const [i,f] of correction.changes.entries()){const parent=f.path.slice(0,-1).reduce((a,k)=>a[k],after),k=f.path.at(-1);ck("namespace correction old/new "+i,parent[k]===f.before);parent[k]=f.after;}
 ck("three exact documentary namespace updates",correction.changes.length===3&&same(after,P)&&pinEq(R.core_provenance.hash,correction.before_pin)&&pinEq(R["PROVENANCE.json"].hash,correction.after_pin));
 ck("namespace correction no source/API mutation",correction.source_changed===false&&correction.audit_changed===false&&correction.full_types_changed===false);
 ck("no arbitrary physical width7 claim",!E.full_public_types[E.endpoints[0]].includes("Admissible")&&E.full_public_types[E.endpoints[0]].includes("Canonical (orbit 196 k)"));
 const passed=checks.filter(c=>c.pass).length;return {schema:"p196-width-ten-source-review-checks-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks,coverage:{whole_declarations:8,private:6,public:2,literal_donors:2,visibility_only_donors:2,new_private:2,preserved_parent_fields:44},operations:I.limitations};
}
module.exports={run,extract,declarations,same,pinEq,tuple,fields};

function checkReport(report,I,H,current){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),E=extract(R.source.content,R.audit.content,I.module);
 ck("standard source/API schema and status",report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING");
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
 ck("only actual direct imports",same(report.lean_imports,["P196.Foundations.LychrelDigitSums",I.parent_module]));
 ck("8 whole declarations and donor counts",report.declaration_scope.whole_declarations===8&&report.declaration_scope.private===6&&report.declaration_scope.public===2&&report.declaration_scope.literal_donors===2&&report.declaration_scope.visibility_only_donors===2&&report.declaration_scope.new_private===2);
 ck("current source checks only",report.checks_passed===current.checks_passed&&report.checks_failed===0&&current.checks_failed===0);
 ck("complete input counts",report.complete_input_reference_count===I.references.length&&report.complete_input_reference_bytes===I.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("no candidate blockers/corrections",report.blockers.length===0&&report.candidate_source_corrections.length===0);
 ck("independent current author/reviewer",report.independent_review===true&&report.source_author==="verification_access / R134"&&report.reviewer_agent==="v1_minimal_review / Serotine425");
 ck("prior parent-review role disclosed",report.reviewer_participation.includes("811a")&&report.reviewer_participation.includes("not author"));
 ck("whole parent genuine exact f507",report.reused_genuine.length===1&&report.reused_genuine[0].commit===R.parent_genuine.ref&&report.reused_genuine[0].source_commit===R.parent_source.ref&&report.reused_genuine[0].prior_suite_executions===0);
 ck("all substantive findings pass",report.findings.length>=12&&report.findings.every(x=>x.status==="PASS"&&x.evidence&&x.conclusion));
 ck("no numeric suffix or old proof execution",["native_processes","lean_executions","numeric_suffix_evaluations","scalar_enumerations","original_requests","author_checker_executions","prior_checker_executions"].every(k=>report.operations[k]===0));
 ck("all native/parse/kernel statuses pending",report.native_acceptance===false&&report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null&&report.p196_resolved===false);
 ck("exact parent extension interface",report.preserved_parent.raw_bytes===3339&&report.preserved_parent.append_bytes===26&&report.preserved_parent.current_raw_bytes===3365&&report.preserved_parent.fields===44&&report.preserved_parent.old_tuple_items===58&&report.preserved_parent.returned_tuple_items===60);
 const passed=checks.filter(x=>x.pass).length;return {schema:"p196-width-ten-report-contract-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks};
}
module.exports={run,checkReport,extract,declarations,same,pinEq,tuple,fields};
