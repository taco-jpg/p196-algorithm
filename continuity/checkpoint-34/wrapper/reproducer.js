return function reproduce(H, sourceRaw, external, mode="check"){
 const s=JSON.parse(sourceRaw),files={},conditions=[];
 function need(v,id){conditions.push({id,pass:!!v});if(!v)throw Error("PACKAGE:"+id);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 need(s.schema==="p196.fixed-ledger-continuation.SOURCE.v1"&&s.status==="SOURCE_ONLY_FOUR_FIXED_STAGES_UNBOUND","source-schema");
 need(s.author==="/root/intake_actual_review"&&s.repository==="taco-jpg/p196-algorithm","source-author-and-repository");
 need(Array.isArray(s.records)&&s.records.length===s.record_count,"complete-record-count");
 need(new Set(s.records.map(r=>r.role)).size===s.records.length,"unique-record-role-domain");
 const wanted=s.records.filter(r=>r.delivery==="ordinary-Git-whole").map(r=>r.role).sort();
 need(JSON.stringify(Object.keys(external||{}).sort())===JSON.stringify(wanted),"exact-external-role-domain");
 for(const row of s.records){
  need(row.delivery==="inline-UTF8"||row.delivery==="ordinary-Git-whole","finite-record-delivery:"+row.role);
  const raw=row.delivery==="inline-UTF8"?row.complete_utf8:external[row.role];
  need(typeof raw==="string","complete-record-string:"+row.role);
  need(same(H.pin(raw),row.identity),"whole-record-identity:"+row.role);files[row.role]=raw;
 }
 for(const k of ["current_Python","production_INPUT","production_DATA","current_ownership","execution_authority","actual_candidate","native_acceptance","main_acceptance"])need(s[k]===null,"unbound:"+k);
 need(s.original_endpoint_requests===0&&Array.isArray(s.ref_updates)&&s.ref_updates.length===0,"no-endpoint-or-ref-actions");
 const pkg={schema:"p196.fixed-ledger-continuation.package-check.v1",status:"PASS_COMPLETE_WHOLE_RECORD_PACKAGE",conditions:conditions.length,checks:[...conditions],record_count:s.records.length,external_records:wanted.length,current_Python:null,production_DATA:null,authority:null};
 if(mode==="package")return pkg;
 if(mode.startsWith("record:")){const role=mode.slice(7);need(typeof files[role]==="string","selected-exact-role");return files[role];}
 const sourceCheck=new Function(files["continuation:source-checker.js"])();
 if(mode==="generate")return sourceCheck(H,files,"generate");
 if(mode==="source")return sourceCheck(H,files,"check");
 if(mode==="binding")return new Function(files["continuation:binding-checker.js"])()(H,files);
 if(mode==="pairs")return new Function(files["continuation:pair-checker.js"])()(H,files["continuation:correspondence.json"]);
 need(mode==="check","finite-reproduction-mode");
 const source=sourceCheck(H,files,"check"),binding=new Function(files["continuation:binding-checker.js"])()(H,files),pairs=new Function(files["continuation:pair-checker.js"])()(H,files["continuation:correspondence.json"]);
 const encode=v=>JSON.stringify(v,null,2)+"\n";
 need(encode(source)===files["expected/source.json"],"exact-current-source-result");
 need(encode(binding)===files["expected/binding.json"],"exact-current-binding-result");
 need(encode(pairs)===files["expected/pairs.json"],"exact-current-pairs-result");
 return{schema:"p196.fixed-ledger-continuation.complete-reproduction.v1",status:"PASS_COMPLETE_SOURCE_ONLY",package:pkg,source,binding,pairs,expected_results_exact:true,current_Python:null,production_DATA:null,current_ownership:null,execution_authority:null,native_acceptance:null};
};