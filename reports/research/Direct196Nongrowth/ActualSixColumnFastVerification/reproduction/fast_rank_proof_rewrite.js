return function(source,keepInitial){
 const atHelper=source.indexOf("private theorem exact_table_row"),atDefs=source.indexOf("\ndef excluded",atHelper),atRows=source.indexOf("\nprivate theorem row_0",atDefs),atChecked=source.indexOf("\ntheorem checked_rows",atRows),atTail=source.indexOf("\ntheorem checked_initials",atChecked);
 if([atHelper,atDefs,atRows,atChecked,atTail].some(x=>x<0))throw Error("Rank source anchors");
 let prefix=source.slice(0,atHelper)+source.slice(atDefs+1,atRows)+"\n\n";
 prefix=prefix.replace("import P196.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors\n","");
 if(!keepInitial)prefix=prefix.replace("import P196.Direct196Nongrowth.FirstJSixColumnPredecessors\n","");
 prefix="import P196.Agent104P620Witness.FastInverse\n"+prefix;
 const rows=[...source.slice(atRows,atChecked).matchAll(/private theorem row_(\d+)\s*:\s*checkRow rankTree SevenColumn\.prefixPredecessors (\[[0-9, ]+\]) (\d+) = true := by/g)];
 if(!rows.length)throw Error("No row signatures");
 const proofs=rows.map(m=>"private theorem row_"+m[1]+" :\n    checkRow rankTree SevenColumn.fastPrefixPredecessors "+m[2]+" "+m[3]+" = true := by\n  decide\n").join("\n");
 let checked=source.slice(atChecked+1,atTail).replace("theorem checked_rows :","private theorem fast_checked_rows :").replaceAll("SevenColumn.prefixPredecessors","SevenColumn.fastPrefixPredecessors");
 const bridge="\ntheorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by\n  exact checkedRows_of_complete_enumeration fast_checked_rows\n    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)\n";
 const out=prefix+proofs+"\n"+checked+"\n"+bridge+source.slice(atTail);
 const publicNames=s=>(s.match(/^theorem [^\n]+/gm)||[]);if(JSON.stringify(publicNames(out))!==JSON.stringify(publicNames(source)))throw Error("Public headings changed");
 const before=source.slice(atDefs,atRows).trim(),after=out.slice(out.indexOf("\ndef excluded"),out.indexOf("\nprivate theorem row_0")).trim();if(after!==before)throw Error("Data definition bytes changed");
 return {source:out,rows:rows.length,statementPreservation:"Public theorem headings and entire post-checked_rows tail unchanged; excluded words and rankTree literal unchanged.",removedProviderImport:true};
};