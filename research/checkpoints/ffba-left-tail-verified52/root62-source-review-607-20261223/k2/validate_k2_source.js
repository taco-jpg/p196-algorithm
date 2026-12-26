function validateK2(input, hashing) {
 const checks=[]; const check=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const s=input.source, core=input.core, deps=input.dependencies.support_sources, apis=input.apis;
 check("candidate_exact_sha",hashing.sha256(s)==="37a08100f4c558a62fc98ea9e8820ab852485af44a7fc193bbef9f60884fe47b");
 check("candidate_exact_bytes",hashing.utf8(s).length===23628);
 check("accepted607_authority",core.accepted_count===607 && core.pairs.length===607);
 check("independent_author_tail",input.dependencies.source_author==="Tail");
 check("no_proof_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
 check("fixed_heartbeats",s.includes("set_option maxHeartbeats 4000000"));
 check("async_disabled",s.includes("set_option Elab.async false"));
 check("autoimplicit_disabled",s.includes("set_option autoImplicit false"));
 const imports=[...s.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
 check("two_exact_imports",JSON.stringify(imports)===JSON.stringify(input.dependencies.direct_imports));
 const map=new Map(core.pairs.map(p=>[p.module,p])), reachable=new Set();
 function visit(m){if(!m.startsWith("P196.")||reachable.has(m))return;const p=map.get(m);check(m+":closure_present",!!p);reachable.add(m);p.imports.forEach(visit);}
 imports.forEach(visit);
 check("nineteen_suppliers",deps.length===19);
 const adopted=[];
 for(const d of deps) {
  const t=input.support[d.module], p=map.get(d.module);
  check(d.module+":reachable",reachable.has(d.module));
  check(d.module+":source_sha",hashing.sha256(t)===d.sha256 && p.source_sha256===d.sha256);
  check(d.module+":source_bytes",hashing.utf8(t).length===d.bytes);
  check(d.module+":object_exact",p.object_sha256===d.accepted_tuple.object_sha256);
  check(d.module+":imports_exact",JSON.stringify(p.imports)===JSON.stringify(d.accepted_tuple.imports));
  adopted.push({module:d.module,git_blob:d.git_blob,bytes:d.bytes,accepted607_tuple:p,historical_authority:d.authority});
 }
 check("thirtythree_complete_apis",apis.length===33);
 for(const a of apis) {
  const t=input.support[a.module], p=map.get(a.module), i=t.indexOf(a.text);
  check(a.name+":full_contract_exact",i>=0 && t.indexOf(a.text,i+1)===-1);
  check(a.name+":contract_sha",hashing.sha256(a.text)===a.sha256);
  check(a.name+":accepted_source_exact",p.source_sha256===a.source_sha256);
  check(a.name+":declaration_name",new RegExp("^(?:private )?(?:def|abbrev|theorem) "+a.name+"(?:\\s|:)").test(a.text));
 }
 check("three_private_macro_bindings",input.private_apis.length===3);
 for(const a of input.private_apis){
  const st=input.support[a.module], tt=input.support[a.target.module];
  check(a.name+":exact_macro",st.includes(a.text) && hashing.sha256(a.text)===a.sha256);
  check(a.name+":same_target",a.text.includes(String.fromCharCode(96)+a.target.module) && a.text.includes("."+a.target.name+")"));
  check(a.name+":exact_private_target",tt.includes(a.target.text) && hashing.sha256(a.target.text)===a.target.sha256);
  check(a.name+":candidate_uses_macro",s.includes(a.name));
 }
 const decls=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[2],private:!!m[1]}));
 check("nine_new_bodies",decls.length===9 && input.headers.length===9);
 check("six_private_three_public",decls.filter(d=>d.private).length===6 && decls.filter(d=>!d.private).length===3);
 for(const e of input.headers)check(e.name+":full_header",s.includes(e.header) && hashing.sha256(e.header)===e.sha256);
 check("seven_full_definitions",input.definitions.length===7);
 for(const d of input.definitions)check(d.name+":full_definition",s.includes(d.text) && hashing.sha256(d.text)===d.sha256);
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("three_endpoint_audits",audits.length===3 && input.registry.endpoints.length===3);
 for(const e of input.registry.endpoints){check(e.name+":registry_exact",s.includes(e.complete_header));check(e.name+":audit",audits.includes(e.name.split(".").pop()));}
 check("prior_five_predicates_literal",s.includes("Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧\n      FiveSixSecondRows ((Q 39).tail.headD 0)\n        (exitCarry (Q 39).tail.tail.reverse 1)\n        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)\n        ((Q 43).tail.headD 0) ∧\n      FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ TwoActualTrace Q"));
 check("variable_low_inlet_retained",s.includes("aligned P (a/10) 1"));
 check("phase44_low_zero_retained",s.includes("(digits M 0++[8+exitCarry M 0])"));
 check("terminal10_map",s.includes("phase40AfterEleven B=C++[10]"));
 check("terminal4_map",s.includes("phase42AfterTen N=L++[4]"));
 check("terminal16_map",s.includes("twoFollowingResidual M=W++[16]"));
 return {summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,adopted_suppliers:adopted,reachable_modules:[...reachable].sort(),declarations:decls,audits};
}
