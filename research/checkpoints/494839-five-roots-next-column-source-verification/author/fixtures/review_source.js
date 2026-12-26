function fixtureReviewA(H,P,base,cur,controller,changes){
 const checks=[],ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const a=P(base.text,4),b=P(cur.text,4),names=Object.keys(b).filter(n=>n.startsWith("test_"));
 ck(names.length===37,"37_cases");
 ck(JSON.stringify(names.map(n=>+n.slice(5,7)))===JSON.stringify(Array.from({length:37},(_,i)=>i+1)),"ordered_1_to_37");
 ck(cur.text.includes("EXPECTED_TESTS = 37"),"mandatory37");
 let f=base.text;for(const x of changes){ck(f.split(x.before).length===2,"forward_unique_"+x.label);f=f.replace(x.before,x.after);}
 ck(f===cur.text,"whole_forward");
 let r=cur.text;for(const x of [...changes].reverse()){ck(r.split(x.after).length===2,"inverse_unique_"+x.label);r=r.replace(x.after,x.before);}
 ck(r===base.text,"whole_inverse");
 const records=[],changed=[10,18,21,22,32,34,35,36];
 for(const [n,x]of Object.entries(a)){
  const number=n.startsWith("test_")?+n.slice(5,7):null,name=number===32?"test_32_only_195_new_outputs_in_shared_404_module_root":n;
  ck(!!b[name],"preserved_"+n);const y=b[name],same=x.text===y.text;
  ck(same===(number===null||!changed.includes(number)),"whole_body_"+n);
  records.push({before_name:n,after_name:name,unchanged:same,before_full:x.text,after_full:y.text,before:H.pin(x.text),after:H.pin(y.text)});
 }
 ck(P(base.text,0).main.text===P(cur.text,0).main.text,"main_exact");
 ck(Object.keys(a).filter(n=>!n.startsWith("test_")).length===7,"seven_helpers");
 const fns=P(controller.text,0),calls=[...new Set([...cur.text.matchAll(/\bC\.([A-Za-z_][A-Za-z0-9_]*)\(/g)].map(m=>m[1]))].sort();
 for(const name of calls)ck(!!fns[name],"called_API_"+name);
 const main=fns.main.text,start=main.indexOf("                    audit = audit_axioms("),end=main.indexOf('                atomic_json(directory / "ORIGINAL_OBJECT.json"',start);
 ck(start>=0&&end>start,"actual_audit_block_located");
 const block=main.slice(main.lastIndexOf("                try:\n",start),end);
 ck(block.indexOf("object_path.chmod(0o444)")<block.indexOf("passed.add(module)"),"chmod_before_passed");
 ck(block.includes("passed.discard(module)"),"reject_discards");
 ck(block.includes("(KeyboardInterrupt, SystemExit)")&&block.includes('str(error).startswith("controller interrupted by signal ")'),"interrupt_propagation");
 const m18=b.test_18_process_nonzero_is_preserved.text;
 ck(m18.startsWith(a.test_18_process_nonzero_is_preserved.text),"old_nonzero_case_retained");
 ck(m18.includes('node.body[0].value.func.id == "audit_axioms"')&&m18.includes("exec(exact_block, environment)"),"exact_block_extraction");
 for(const n of ["success","audit","chmod","keyboard","system","signal"])ck(m18.includes('("'+n+'",'),"regression_"+n);
 const m37=b.test_37_recent_originals_preserve_full_costs_and_raw_pending_contract.text;
 const negatives=m37.match(/            changes = \(([\s\S]*?)\)\n/)[1].match(/"[a-z_]+"/g).map(x=>x.slice(1,-1));
 ck(negatives.length===61&&new Set(negatives).size===61,"61_negative_variants");
 for(const n of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","run_process"])ck(m37.includes('mock.patch.object(C, "'+n+'"'),"mock_"+n);
 return{checks,passed:checks.length,failed:0,full_methods:records,new_case37:{full:m37,pin:H.pin(m37)},negative_variants:negatives,
 exact_audit_block:{full:block,pin:H.pin(block)},main:{full:P(cur.text,0).main.text,exact:true},
 called_APIs:calls.map(name=>({name,full:fns[name].text,pin:H.pin(fns[name].text)})),
 counts:{cases:37,unchanged_prior_cases:28,unchanged_helpers:7,changed_prior_cases:8,regions:11,new_negative_variants:61}};
}