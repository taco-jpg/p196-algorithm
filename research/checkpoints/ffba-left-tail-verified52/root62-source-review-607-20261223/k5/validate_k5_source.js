function validateK5(input, hashing) {
 const checks=[]; const check=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const s=input.source, core=input.core, deps=input.dependencies.sources, apis=input.apis;
 check("candidate_exact_sha",hashing.sha256(s)==="dcbde2dbe80bce141e23b443790c9352736cd91170b60d338721abdb1e863737");
 check("candidate_exact_bytes",hashing.utf8(s).length===8887);
 check("accepted_catalog_count",core.accepted_count===607 && core.pairs.length===607);
 check("independent_author_root",input.author!=="Root");
 check("no_proof_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
 check("heartbeat_guard",s.includes("set_option maxHeartbeats 4000000"));
 check("async_disabled",s.includes("set_option Elab.async false"));
 check("autoimplicit_disabled",s.includes("set_option autoImplicit false"));
 const imports=[...s.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
 check("two_exact_imports",JSON.stringify(imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour","P196.UniformCapLeftTailDynamics.ShiftedNinePrefix"]));
 const declarations=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[2],private:!!m[1]}));
 check("seven_complete_bodies",declarations.length===7);
 check("three_private_four_public",declarations.filter(d=>d.private).length===3 && declarations.filter(d=>!d.private).length===4);
 check("nineteen_complete_apis",apis.length===19);
 check("ten_full_supplier_sources",deps.length===10);
 const adopted=[];
 for(const d of deps) {
  const t=input.support[d.module]; const p=core.pairs.filter(p=>p.module===d.module);
  check(d.module+":unique_accepted",p.length===1);
  check(d.module+":source_sha",hashing.sha256(t)===d.sha256 && p[0].source_sha256===d.sha256);
  check(d.module+":source_bytes",hashing.utf8(t).length===d.bytes);
  check(d.module+":object_unchanged",p[0].object_sha256===d.accepted605_tuple.object_sha256);
  check(d.module+":imports_unchanged",JSON.stringify(p[0].imports)===JSON.stringify(d.accepted605_tuple.imports));
  adopted.push({...d,accepted607_tuple:p[0]});
 }
 for(const a of apis) {
  const t=input.support[a.module], p=core.pairs.find(p=>p.module===a.module);
  check(a.name+":accepted_source",p.source_sha256===a.source_sha256);
  const i=t.indexOf(a.text);
  check(a.name+":exact_full_contract",i>=0 && t.indexOf(a.text,i+1)===-1);
  check(a.name+":declaration_name",new RegExp("^(?:def|abbrev|theorem) "+a.name+"(?:\\s|:)").test(a.text));
  if(a.kind==="header")check(a.name+":complete_header",a.text.endsWith(":="));
 }
 for(const e of input.registry.endpoints) {
  check(e.name+":exact_header",s.includes(e.header));
  check(e.name+":audit_present",s.includes("#print axioms "+e.name.split(".").pop()+"\n"));
 }
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("all_four_audits",audits.length===4 && input.registry.endpoints.length===4);
 check("prior_trace_preserved_literal",s.includes("FiveZeroHeadFourTrace Q ∧\n    ((Q 43).tail.headD 0=5 →"));
 check("full_terminal16_retained",s.includes("(hmap : fiveResidual N=W++[16])"));
 check("same_W_identification",s.includes("have hsame : W0=W := (List.cons.inj (hU0.symm.trans hUword)).2"));
 check("full_word_reversal",s.includes("(congrArg List.reverse hF)"));
 check("actual_phase45_double_tail",s.includes("have hWactual : (Q 45).tail.tail=W"));
 check("original_phase12_terminal2",s.includes("(hrow12 : Q 12=P++[2])"));
 check("original_phase33_second9",s.includes("(h9 : (Q 33).tail.headD 0=9)"));
 return {checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},adopted_suppliers:adopted,declarations,audits};
}
