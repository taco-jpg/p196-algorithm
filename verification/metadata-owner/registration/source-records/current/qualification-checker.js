return function(H,S){
 const a=JSON.parse(S.predecessor.complete_utf8),F=Object.fromEntries(a.records.map(r=>[r.role,r.complete_utf8]));
 const q=[],same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),need=(v,l)=>{q.push({label:l,passed:!!v});if(!v)throw Error(l);};
 need(same(H.pin(S.predecessor.complete_utf8),S.predecessor.identity),"whole-predecessor");
 for(const p of S.pairs){need(same(H.pin(p.before.complete_utf8),p.before.identity)&&same(H.pin(p.after.complete_utf8),p.after.identity),"whole-pair:"+p.role);need(F[p.role]===p.before.complete_utf8,"exact-before:"+p.role);F[p.role]=p.after.complete_utf8;}
 const old=new Function(F["function-regions.js"])()(S.pairs[0].before.complete_utf8),neo=new Function(F["function-regions.js"])()(F["register_exact_metadata.py"]);
 for(const n of Object.keys(old))if(!["insert_row","register"].includes(n))need(old[n].body===neo[n].body,"literal-function:"+n);
 need(neo.insert_row.body===old.insert_row.body.replace('    derived["original_owner_established"]=False\n','    derived["original_owner_established"]=False\n    derived["source"]=None\n    derived["source_binding_qualification"]="The enclosing registration binds the current A-only source tuple."\n'),"exact-derived-source-qualification");
 need(neo.register.body===old.register.body.replace('    account.update(original_input_ledger=CONTRACT["input_ledger"]','    owner["source"]=copy.deepcopy(selection["append_source_target"])\n    account.update(original_input_ledger=CONTRACT["input_ledger"]'),"exact-current-source-tuple");
 const before=JSON.parse(S.pairs[1].before.complete_utf8),after=JSON.parse(F["admission-contract.json"]);
 before.required_fields.registration_constructor=H.pin(F["register_exact_metadata.py"]);need(same(before,after),"only-dependent-constructor-pin");
 const result=new Function(F["source-checks.js"])()(H,F);
 need(same(H.pin(JSON.stringify(result,null,2)+"\n"),S.unchanged_replay),"exact-current446-plus8");
 return {schema:"p196.registration-derived-source-correction.result.v1",status:"PASS_SOURCE_ONLY",conditions:q,condition_count:q.length,retained_source_conditions:result.condition_count,qualified_JS_models:result.model_count,current_Python:null};
};