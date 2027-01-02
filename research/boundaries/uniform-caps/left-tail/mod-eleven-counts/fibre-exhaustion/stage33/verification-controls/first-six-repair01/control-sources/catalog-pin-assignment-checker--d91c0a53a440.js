function firstSixCatalogPinAssignments(controller,providers) {
 const expected={ORIGINAL17_CATALOG_PIN:providers.authorities.original17_catalog,ORIGINAL_GENERIC_TWO_CATALOG_PIN:providers.authorities.generic_two_catalog};
 const names=[...new Set(controller.match(/\bORIGINAL[A-Z0-9_]*_CATALOG_PIN\b/g)||[])].sort();
 if(JSON.stringify(names)!==JSON.stringify(Object.keys(expected).sort()))throw Error("Unexpected ORIGINAL*_CATALOG_PIN reference set");
 const equal=(a,b)=>JSON.stringify(Object.keys(a).sort().map(k=>[k,a[k]]))===JSON.stringify(Object.keys(b).sort().map(k=>[k,b[k]]));
 const rows=names.map(name=>{
   const assignments=Array.from(controller.matchAll(new RegExp("^"+name+"\\s*=\\s*(\\{[^\\n]*\\})$","gm")));
   const assignmentCount=(controller.match(new RegExp("^"+name+"\\s*=","gm"))||[]).length;
   if(assignments.length!==1||assignmentCount!==1)throw Error("Expected exactly one assignment: "+name);
   const value=JSON.parse(assignments[0][1]);if(!equal(value,expected[name]))throw Error("Wrong original provider catalog: "+name);
   const line=controller.slice(0,assignments[0].index).split("\n").length;
   const uses=controller.split("\n").map((text,i)=>({text,line:i+1})).filter(x=>new RegExp("\\b"+name+"\\b").test(x.text));
   return{name,assignment_count:assignmentCount,assignment_line:line,exact_pin:value,reference_lines:uses.map(x=>x.line),all_references_have_exact_assignment:true};
 });
 return{schema:"P196_FIRST_SIX_REPAIR01_ALL_ORIGINAL_CATALOG_ASSIGNMENTS_V1",status:"PASS",rows,python_executed:false};
}
