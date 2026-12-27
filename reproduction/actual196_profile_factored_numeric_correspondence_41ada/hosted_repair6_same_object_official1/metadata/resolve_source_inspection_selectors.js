
function resolvePreparationSelectors(fs,donor,original){
 const checks=[],check=(id,pass)=>checks.push({id,pass});
 const co=fs["run_first_official.py"].raw,wr=fs["official/run_same_object.py"].raw,inventory=JSON.parse(fs["compile_source/harness/import_inventory.json"].raw),parent=JSON.parse(fs["history/parent_source_inventory.json"].raw);
 for(const key of ["commit","prefix","files"]){check("resolved-parent-inventory-selector/"+key,co.includes("parent_inventory['"+key+"']")&&!new RegExp("\\binventory\\['"+key+"'\\]").test(co)&&Object.hasOwn(parent,key));}
 const d=donor["owned_decoder/decode_owned_original.js"].raw,n=fs["owned_decoder/decode_owned_original.js"].raw;
 const oldProtocol=JSON.parse(donor["owned_decoder/binding_contract.json"].raw).protocol,newProtocol=JSON.parse(fs["owned_decoder/binding_contract.json"].raw).protocol;
 const tail=x=>x.slice(x.indexOf("  const absentStatuses"));
 const oldResult=d.match(/return \{schema:'([^']+)'/)[1],newResult=n.match(/return \{schema:'([^']+)'/)[1];
 check("resolved-decoder-tail-two-schema-literals",tail(d).split(oldProtocol).join(newProtocol).split(oldResult).join(newResult)===tail(n));
 check("decoder-result-schema-bound",newResult==="p196-factored-numeric-correspondence-repair6-same-object-official-only-stdout-decoding-v1");
 return {schema:"p196-official-preparation-selector-corrections-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,source_changes:0,prior_passes_replayed:0,original_failed_comparisons_preserved:true};
}