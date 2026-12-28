function verifyPositiveNextSelectorCorrections(files,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=f=>JSON.parse(files[f]),source=files["source/NormalSixteenMatchedReturnPositiveNext.lean"],audit=files["source/NormalSixteenMatchedReturnPositiveNextAudit.lean"],physical=j("PHYSICAL_INPUT_READBACK.json"),input=j("INPUT_BINDINGS.json"),compat=j("PARENT_INTERFACE_COMPATIBILITY.json"),records=[];
 records.push({name:"runtime physical readback map",pass:eq(H.fingerprint(JSON.stringify(input.runtime_and_standard,null,2)+"\n"),physical.runtime_map_binding)});
 for(const x of j("reference/CURRENT_PUBLIC_INTERFACES.json").interfaces)records.push({name:"exact source and audit axiom queries "+x.name,pass:source.includes("namespace P196.Research.NormalSixteenMatchedReturnPositiveNext\n")&&audit.includes("namespace P196.Research.NormalSixteenMatchedReturnPositiveNextAudit\n")&&source.includes("#print axioms "+x.name+"\n")&&audit.includes("#print axioms literal_"+x.name+"\n")});
 const headers=s=>[...s.matchAll(/^(?:private )?theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],text:s.slice(m.index,s.indexOf(":=",m.index)).trimEnd()}));
 const a=headers(files["reference/PARENT_SOURCE_HISTORICAL.lean.txt"]),b=headers(files["reference/PARENT_SOURCE_CURRENT.lean.txt"]);
 records.push({name:"all eighteen parent headers identical",pass:a.length===18&&eq(a,b)&&compat.all18_headers_exact===true});
 return {schema:1,records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,native_executions:0,unchanged_322_records_reexecuted:false};
}
