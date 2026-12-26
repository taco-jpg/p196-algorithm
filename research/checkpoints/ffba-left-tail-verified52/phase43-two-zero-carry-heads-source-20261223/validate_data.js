function validateZeroCarryHeads(i,h,D){
 const r=[],c=(id,v)=>r.push({id,pass:!!v}),J=JSON.stringify,imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const s=i.source,sub=i.subject,core=JSON.parse(i.support["authority/core607.json"]),cm=new Map(core.pairs.map(x=>[x.module,x])),sm=new Map(i.dependencies.suppliers.map(x=>[x.module,x]));
 c("subject",h.sha256(s)===sub.source_sha256&&h.utf8(s).length===sub.source_bytes&&sub.bodies===8&&sub.endpoints===5);
 c("actual_readback",i.source_readback===s);
 c("core607",core.accepted_count===607&&core.pairs.length===607&&h.sha256(i.support["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 c("imports",J(imports(s))===J(i.dependencies.direct_imports));
 c("no_proof_escapes",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
 c("options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 c("counts",[...s.matchAll(/^(?:private )?theorem /gm)].length===8&&[...s.matchAll(/^theorem /gm)].length===5&&i.headers.length===8&&i.definitions.length===3);
 for(const a of i.headers){c("header."+a.name,D(s,a.name)===a.header&&h.sha256(a.header)===a.header_sha256);c("body."+a.name,D(s,a.name,"body")===a.body&&h.sha256(a.body)===a.body_sha256);c("audit."+a.name,a.private||s.includes("#print axioms "+a.name));}
 for(const a of i.definitions)c("definition."+a.name,D(s,a.name,"definition")===a.definition&&h.sha256(a.definition)===a.sha256);
 let accepted=0,pending=0;
 for(const d of i.dependencies.suppliers){const text=i.support[d.path];c("supplier."+d.module,h.sha256(text)===d.sha256&&h.utf8(text).length===d.bytes&&J(imports(text))===J(d.imports));if(d.accepted_tuple){accepted++;const a=d.accepted_tuple,b=cm.get(d.module);c("accepted."+d.module,!!b&&b.source_sha256===d.sha256&&b.source_sha256===a.source_sha256&&b.object_sha256===a.object_sha256&&J(b.imports)===J(a.imports));}else{pending++;const p=d.independent_peer,text=i.support[p.path];c("reviewed_pending."+d.module,h.sha256(text)===p.sha256&&h.utf8(text).length===p.bytes&&text.includes(d.sha256));}}
 c("supplier_counts",i.dependencies.suppliers.length===45&&accepted===27&&pending===18);
 for(const a of [...i.apis.project,...i.apis.standard]){const text=i.support[a.source_path],n=a.name.split(".").at(-1);let match;if(a.name.startsWith("List.")){match=a.kind==="header"?a.contract.endsWith(":=")&&text.includes(a.contract):text.includes(a.contract+"\n");}else match=D(text,n,a.kind==="header"?"header":"body")===a.contract;c("api."+a.name,h.sha256(text)===a.source_sha256&&h.sha256(a.contract)===a.contract_sha256&&match);}
 for(const a of i.apis.inherited_macros)c("macro."+a.name,h.sha256(i.support[a.source_path])===a.source_sha256&&i.support[a.source_path].includes(a.full_macro));
 c("api_counts",i.apis.project.length===56&&i.apis.standard.length===6&&i.apis.inherited_macros.length===1&&i.apis.new_source_private_api_invocations.length===0);
 const seen=new Set(),aa=[],pp=[],ee=[];function walk(m){if(seen.has(m))return;seen.add(m);if(!m.startsWith("P196.")){ee.push(m);return;}if(m===sub.module){pp.push(m);imports(s).forEach(walk);return;}if(cm.has(m)){aa.push(m);cm.get(m).imports.forEach(walk);}else if(sm.has(m)){pp.push(m);sm.get(m).imports.forEach(walk);}else c("missing_import."+m,false);}walk(sub.module);aa.sort();pp.sort();ee.sort();c("graph",aa.length===279&&pp.length===19);
 for(const [n,o]of [["returning_phase43_two_zero_carry_heads","returning_phase43_two_sixty"],["returning_phase12_two_second9_two_zero_carry_heads","returning_phase12_two_second9_two_sixty"]]){const inv=D(s,n).replace(n,o).replace("TwoSixtyWords Q ∧\n      TwoZeroCarryHeadsTrace Q :=","TwoSixtyWords Q :=");c("physical_header_inverse."+n,inv===i.apis.project.find(a=>a.name===o).contract);}
 const w=D(s,"ZeroCarryFirstWords","definition");c("whole_maps",["X=N152CarrySeparation.NeutralRunInverse.aligned R 0 0","Y=N152CarrySeparation.NeutralRunInverse.aligned J 1 1","exitCarry R.reverse 0=0","exitCarry J.reverse 1=0","twoFiftyResidual X=J++[16]","twoFiftyTwoResidual Y 0=S++[10]"].every(t=>w.includes(t)));
 c("actual_carries",w.includes("ZeroCarryHeadRows r (exitCarry A.reverse 0) x (exitCarry B.reverse 0)\n      j (exitCarry C.reverse 1) y (exitCarry D.reverse 1)\n      s (exitCarry E.reverse 1) (exitCarry S.reverse 1)"));
 c("raw_no_suffix_nonempty",!D(s,"phase50_zero_carry_first_sources").includes("A≠[]")&&!w.includes("A≠[]"));
 c("same_witness_transport",s.includes("have hp0 : p=0 := hpdef.trans hJzero")&&s.includes("simpa only [h51,List.tail_cons] using hpzero")&&s.includes("hkeep,R,X,J,Y,S,h49,h50,h51,h52zero,h53zero,hnew"));
 c("prior_predicates_preserved",s.includes("hprior.2.2.2.2.2.2,hnew.2.2")&&s.includes("hprior.2.2.2.2.2.2.2,hnew.2.2"));
 return{schema:"p196-zero-carry-heads-author-data-validation/v1",status:r.every(x=>x.pass)?"PASS":"FAIL",checks:r.length,results:r,graph:{accepted:aa,pending:pp,external:ee},scope:"Source binding, exact API and statement preservation only; not Lean compilation.",execution:{compiler:0,kernel:0,source:0,accepted_replay:0,scalar_enumeration:0,object:0,archive:0,ref:0}};
}
