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




function run(input,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),T=k=>R[k].content,J=k=>JSON.parse(T(k)),G=input.actual_git;
 for(const [key,r]of Object.entries(R))ck("complete ordinary input "+key,r.complete===true&&pinEq(H(r.content),r.hash));
 const source=T("current:source"),audit=T("current:audit"),api=J("current:api"),binding=J("current:binding"),extension=J("current:TYPE_EXTENSION.json"),dp=J("current:DEPENDENCY_SOURCE_PINS.json"),adoption=J("current:DEPENDENCY_REVIEW_ADOPTION.json"),status=J("current:SOURCE_STATUS.json"),author=J("current:authorReport");
 const current=extract(source,audit,input.module),ep=current.endpoints[0],parentApi=J("upper:api"),parent=extract(T("upper:source"),T("upper:audit"),parentApi.module),parentEp=parent.endpoints[2],obApi=J("obstruction:api"),ob=extract(T("obstruction:source"),T("obstruction:audit"),obApi.module),obEp=ob.endpoints[4],upperReview=J("upper:genuine"),obReview=J("current:b30_genuine");
 ck("one public theorem, no added private/definition",current.declarations.length===1&&current.declarations[0].kind==="theorem"&&!current.declarations[0].private);
 ck("current exact module and endpoint",api.module===input.module&&same(current.endpoints,api.endpoints)&&api.endpoints.length===1&&ep.endsWith(".actual196_two_ten_fifteen_four_fourth_selection"));
 ck("exacttwo actual imports",same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[parentApi.module,obApi.module])&&same(api.imports,[parentApi.module,obApi.module]));
 ck("exact audit import",[...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]).join("\n")===input.module);
 ck("source and audit full raw equality",same(current.raw_public_types,current.raw_expanded_types));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete current API "+key,same(current[key],api[key]));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete actual binding "+key,same(current[key],binding[key]));
 ck("raw1956 trimmed1950",H(current.raw_public_types[ep]).bytes===1956&&H(current.full_public_types[ep]).bytes===1950);
 ck("whole parent1946 retained as literal prefix",H(parent.raw_public_types[parentEp]).bytes===1946&&current.raw_public_types[ep]===parent.raw_public_types[parentEp]+"∧ c = 1 ");
 ck("full parent inverse",current.raw_public_types[ep].slice(0,-"∧ c = 1 ".length)===parent.raw_public_types[parentEp]);
 ck("exactten-byte conclusion append",H(current.raw_public_types[ep]).bytes-H(parent.raw_public_types[parentEp]).bytes===10&&H("∧ c = 1 ").bytes===10);
 ck("author extension full source types exact",extension.raw_parent_type===parent.raw_public_types[parentEp]&&extension.raw_type===current.raw_public_types[ep]&&extension.raw_parent_bytes===1946&&extension.raw_type_bytes===1956);
 ck("same nine complete original callers",same(current.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&same(current.argument_order[ep],parent.argument_order[parentEp])&&current.explicit_argument_counts[ep]===9);
 ck("full imported exact caller",current.calls[ep].name===ep&&same(current.calls[ep].args,current.argument_order[ep])&&api.explicit_imported_types===1);
 ck("one exact source axiom print",same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[ep]));
 ck("one exact imported axiom print",same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[ep]));
 ck("standard options retained",source.includes("set_option autoImplicit false\n")&&source.includes("set_option Elab.async false\n")&&source.includes("set_option maxRecDepth 100000\n")&&source.includes("set_option maxHeartbeats 4000000\n"));
 ck("no proof holes or unverified axiom declarations",!/(^|\s)(sorry|admit|axiom|native_decide)\b/m.test(source)&&!/^#(?:eval|check_failure)/m.test(source));
 ck("no unavailable by_contra or norm_num",!/(^|\s)(by_contra|norm_num)\b/m.test(source));
 const om=/obtain ⟨([\s\S]*?)⟩ :=/.exec(source),rm=/  exact ⟨([\s\S]*?)⟩\s*\n\nend /.exec(source);
 const obtained=om[1].split(",").map(s=>s.trim()),returned=rm[1].split(",").map(s=>s.trim());
 ck("same39 tuple entries then only hc1",obtained.length===39&&returned.length===40&&same(returned.slice(0,-1),obtained)&&returned.at(-1)==="hc1");
 ck("exact parent application with all9 arguments",source.includes("TenFourThreeUpperBoundSelection.actual196_two_ten_fifteen_four_low_second_full_selection\n      k W d hcanon hW h0 h1 h2 h3"));
 ck("explicit c zero split and retained b correlation",source.includes("by_cases hc0 : c = 0")&&source.includes("have hb0 : b = 0 := by omega")&&obtained.includes("hbc")&&parent.raw_public_types[parentEp].includes("b ≤ c"));
 ck("a is bounded and named cases preserved",obtained.includes("hab")&&source.includes("have haCases : a = 0 ∨ a = 1 := by omega")&&source.includes("rcases haCases with ha0 | ha1"));
 ck("a zero contradiction uses same retained implication",source.includes("have hcontra := hselectc ha0")&&obtained.includes("hselectc")&&parent.raw_public_types[parentEp].includes("(a = 0 → c = 1)"));
 ck("q profile is copied then normalized",source.includes("have hq := hpreQ")&&source.includes("simp only [ha1,hb0,hc0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,\n        Nat.reduceAdd,List.cons.injEq,and_true] at hq"));
 ck("actual obstruction uses exact same q and clock",source.includes("TenThirteenThreeNineObstruction.actual196_ten_thirteen_three_nine_impossible\n          ((k-1)-1) L q hcanQ"));
 ck("explicit L7 supplies requiredL5",source.includes("(Nat.le_trans (by decide : 5 ≤ 7) hL7)")&&parent.raw_public_types[parentEp].includes("7 ≤ L")&&ob.raw_public_types[obEp].includes("(hW : 5 ≤ W)"));
 ck("all four normalized q columns supplied",source.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2"));
 ck("obstruction exact actual prefix and False",ob.raw_public_types[obEp].includes("(hcanon : Canonical (orbit 196 k) d W)")&&ob.raw_public_types[obEp].includes("(h0 : columnSum d W 0 = 10)")&&ob.raw_public_types[obEp].includes("(h1 : columnSum d W 1 = 13)")&&ob.raw_public_types[obEp].includes("(h2 : columnSum d W 2 = 3)")&&ob.raw_public_types[obEp].includes("(h3 : columnSum d W 3 = 9) : False "));
 ck("remaining nonzero c case uses retained bit bound",source.includes("    · omega\n  exact")&&obtained.includes("hcb")&&parent.raw_public_types[parentEp].includes("c ≤ 1"));
 ck("all clock-width joins and boundary clauses literal",current.raw_public_types[ep].includes("Canonical (orbit 196 ((k-1)-1)) q L")&&current.raw_public_types[ep].includes("L+1 = W")&&current.raw_public_types[ep].includes("(L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t)"));
 ck("no new actual occurrence or global conclusion",current.raw_public_types[ep].startsWith(parent.raw_public_types[parentEp])&&status.original196_status==="UNDECIDED");
 for(const [tag,dep,review,origin,refs]of[["upper",parent,upperReview,"867bec28be7311526e5e9fccbe0543244bdecf54",["upper:source","upper:audit"]],["obstruction",ob,obReview,"b30f67d84b8745f0c375d73d4712bcfabd19094e",["obstruction:source","obstruction:audit"]]]){
  ck("reused distinct genuine status "+tag,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&same(review.blockers,[]));
  ck("reused distinct genuine origins "+tag,review.reviewed_commit===origin&&review.source_origin===origin&&review.audit_origin===origin);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("reused complete dependency map "+tag+":"+key,same(dep[key],review[key]));
  for(let i=0;i<2;i++){const role=i?"audit":"source",r=R[refs[i]];ck("reused complete dependency pin "+tag+":"+role,pinEq(review[role],r.hash)&&review[role].path===r.path);}
 }
 ck("both complete consumed type interfaces literal",dp.dependencies[0].raw_type===parent.raw_public_types[parentEp]&&dp.dependencies[1].raw_type===ob.raw_public_types[obEp]);
 ck("current obstruction genuine adoption exact",adoption.source===obReview.reviewed_commit&&adoption.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pinEq(adoption.report,R["current:b30_genuine"].hash)&&adoption.native_acceptance===false);
 ck("actual adopted genuine whole subtree exact",G.adopted.leaf.sha===G.original_genuine.leaf.sha&&G.adopted.leaf.sha===adoption.genuine_subtree);
 ck("core pending fields explicitly historical",status.obstruction_genuine==="PENDING_NATIVE117"&&author.proof_dependencies.obstruction_genuine==="f64be19c55d4806d1ba53180e30380245a524983");
 ck("author40 separate, no current native claim",author.checks_passed===40&&author.checks_failed===0&&author.native_acceptance===false&&author.independent_approval===false);
 for(const role of ["source","audit"]){
  const r=R["current:"+role],path=G[role];
  ck("whole current file authority "+role,r.ref===input.source_commit&&path.commit.sha===input.source_commit&&path.leaf.sha===r.hash.git_blob&&path.leaf.size===r.hash.bytes&&path.leaf.mode==="100644");
  ck("current API string origin and path "+role,api[role+"_origin"]===input.source_commit&&api[role].path===r.path&&pinEq(api[role],r.hash));
 }
 ck("actual binding source/tree identity",binding.reviewed_commit===input.source_commit&&binding.reviewed_tree===G.source.commit.tree.sha&&G.source.commit.sha===G.audit.commit.sha);
 ck("actual author final parent chain",G.final.commit.sha===input.author_final&&same(G.final.commit.parents.map(p=>p.sha),[G.author_commit.sha])&&same(G.author_commit.parents.map(p=>p.sha),[input.binding_commit]));
 ck("current source/audit immutable through author",G.finalTree.tree.find(e=>e.path==="sources").sha===G.bindingTree.tree.find(e=>e.path==="sources").sha);
 ck("author own7 source documentation additions",G.author_diff.filter(d=>d.path.startsWith(R["current:source"].path.split("/sources/")[0]+"/")).length===7&&G.author_diff.every(d=>d.status==="ADD"));
 ck("final subject receipt-only; unrelated corrective receipt disclosed",G.final_own_diff.length===1&&G.final_own_diff[0].status==="ADD"&&G.final_own_diff[0].path.endsWith("/PUBLICATION_READBACK.json")&&G.final_external_diff.length===1&&G.final_external_diff[0].status==="ADD");
 return {schema:"p196-fourth-selection-independent-source-api-checks-v1",status:checks.every(c=>c.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,source_commit:input.source_commit,audit_commit:input.audit_commit,complete_reference_count:input.references.length,complete_reference_bytes:input.references.reduce((n,r)=>n+r.hash.bytes,0),current_source_native_acceptance:false,prior_review_suites_replayed:0,old_scalar_suites_replayed:0,native_processes:0,original_requests:0,parser_invocations:0,ref_mutations:0};
}

function checkReport(report,input,H,result){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),x=extract(R["current:source"].content,R["current:audit"].content,input.module),ep=x.endpoints[0];
 ck("exact standard source schema",report.schema==="p196-independent-source-api-review-v1");
 ck("exact native-pending source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&same(report.blockers,[]));
 ck("actual current reviewed snapshot",report.reviewed_commit===input.source_commit&&report.source_core_tree===input.actual_git.source.commit.tree.sha);
 ck("exact module and endpoint",report.module===input.module&&same(report.endpoints,x.endpoints));
 for(const role of ["source","audit"]){
  const ref=R["current:"+role],origin=role==="source"?input.source_commit:input.audit_commit;
  for(const alias of role==="source"?["source_origin_commit","source_origin","source_commit"]:["audit_origin_commit","audit_origin","audit_commit"])ck("strict SHA-string alias "+alias,report[alias]===origin&&typeof report[alias]==="string");
  ck("nested origin "+role,report[role].commit===origin);
  ck("nested complete file identity "+role,report[role].path===ref.path&&pinEq(report[role],ref.hash));
  ck("flat complete file aliases "+role,report[role+"_origin_path"]===ref.path&&report[role+"_path"]===ref.path&&report[role+"_sha256"]===ref.hash.sha256&&report[role+"_git_blob"]===ref.hash.git_blob);
 }
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete standard map "+k,same(report[k],x[k]));
 ck("source-audit equality flag true and checked",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(x.raw_public_types,x.raw_expanded_types));
 ck("numeric imported count1",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===1);
 ck("full count aliases1",report.full_type_count===1&&report.full_endpoint_count===1);
 ck("representation exact",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.explicit_imported_types_representation==="exact-count");
 ck("raw and trimmed1956/1950",same(report.complete_raw_type_bytes,[1956])&&same(report.complete_trimmed_type_bytes,[1950]));
 ck("full imported caller exact",same(report.audit_callers,x.calls)&&report.explicit_argument_counts[ep]===9);
 ck("axiom source/audit commands exact",same(report.source_axiom_commands,x.endpoints)&&same(report.audit_axiom_commands,x.endpoints));
 ck("same original39 fields plus one",report.retained_tuple_entries===39&&report.returned_tuple_entries===40&&report.type_extension_utf8_bytes===10&&report.complete_parent_raw_bytes===1946&&report.complete_current_raw_bytes===1956);
 ck("current whole source check count exact",report.checks_passed===result.checks_passed&&result.checks_failed===0);
 ck("complete ordinary reference counts",report.complete_input_reference_count===input.references.length&&report.complete_input_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("actual author final and binding",report.author_final===input.author_final&&report.source_binding_commit===input.binding_commit);
 ck("author40 only separately attributed",report.author_checks_separately_attributed.checks_passed===40&&report.author_checks_separately_attributed.replayed===false);
 ck("review independence current source not authored",report.independent_review===true&&report.source_author==="Root95"&&report.reviewer_participation.current_consumer_author===false);
 ck("historical participation explicitly disclosed",report.reviewer_participation.prior_upstream_parent_helper_author===true&&report.reviewer_participation.current7182_repair_author===true);
 ck("no new compiler or axiom observations",report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null);
 ck("original196 not resolved",report.p196_resolved===false);
 ck("no candidate correction claimed",same(report.candidate_source_corrections,[])&&same(report.reviewer_only_corrections,[]));
 ck("whole current mathematical findings",report.findings.length===14);
 ck("prior genuine scopes reused without replay",report.dependencies.length===2&&report.dependencies.every(d=>d.genuine_replayed===false&&d.native_acceptance===false));
 for(const[k,v]of Object.entries(report.operations))ck("zero prohibited/replayed operation "+k,v===0);
 return {schema:"p196-fourth-selection-independent-report-contract-checks-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}
module.exports={run,checkReport,extract,same,pinEq};
